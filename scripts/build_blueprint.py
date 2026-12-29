#!/usr/bin/env python3
"""Build a deterministic Lean Blueprint source and offline dependency portal."""
from __future__ import annotations

import argparse
import html
import json
import re
import sys
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
DEPTH_LABELS = {
    "L0_mathematical_foundation": "L0", "L1_constitutive": "L1",
    "L2_reduced_derivation": "L2", "L3_first_principles": "L3",
}
CORE_CLASSES = {
    "ChemicalMixture": "Chemlib.Foundations.ChemicalSystemClass",
    "ThermodynamicPhase": "Chemlib.Thermodynamics.PhaseClass",
    "ReactionNetworkSystem": "Chemlib.Kinetics.ReactionNetworkClass",
    "QuantumHamiltonianSystem": "Chemlib.QuantumChemistry.Operators.HamiltonianClass",
    "EquationOfState": "Chemlib.Thermodynamics.EquationOfStateInterface",
    "CanonicalEnsemble": "Chemlib.StatisticalMechanics.CanonicalInterface",
    "ActivatedRateLaw": "Chemlib.Kinetics.ActivatedRateInterface",
    "StoichiometricSystem": "Chemlib.Bridges.StoichiometricSystemInterface",
    "LinearTransportLaw / LinearFluxLaw": "Chemlib.Bridges.LinearTransportInterface",
    "ReversibleInterface": "Chemlib.Kinetics.ReversibleInterface",
    "AdsorptionIsotherm": "Chemlib.SurfaceAndCatalysis.IsothermInterface",
}
IMPORT_RE = re.compile(r"(?m)^\s*(?:(?:public|meta|private)\s+)*import\s+([\w.']+)")


def load_data():
    formal = yaml.safe_load((ROOT / "formalization.yaml").read_text(encoding="utf-8"))
    semantic = yaml.safe_load((ROOT / "catalog/semantic_metadata.yaml").read_text(encoding="utf-8"))
    ai = json.loads((ROOT / "catalog/ai_index.json").read_text(encoding="utf-8"))
    premises = json.loads((ROOT / "catalog/premise_metadata.json").read_text(encoding="utf-8"))
    fentries = {x["id"]: x for x in formal["entries"]}
    sentries = semantic["entries"]
    if not isinstance(sentries, dict):
        sentries = {x["id"]: x for x in sentries}
    aentries = {x["id"]: x for x in ai["entries"]}
    rows = []
    for ident in sorted(fentries):
        f, a = fentries[ident], aentries.get(ident, {})
        s = sentries.get(ident, {})
        verified = f.get("verified_declarations") or [{}]
        # The formalization ledger is the authoritative source of current module
        # and declaration names. The AI index can lag namespace consolidations.
        module = verified[0].get("module") or a.get("import_module")
        if not module:
            continue
        rel = f.get("path", "Chemlib/" + module.removeprefix("Chemlib.").replace(".", "/") + ".lean")
        verdict = a.get("verdict")
        if verdict is None and f.get("status") == "proved":
            raise RuntimeError(f"missing audit verdict for proved entry: {ident}")
        rows.append({
            "id": ident, "title": f.get("title", ident), "domain": f.get("domain", "Foundations"),
            "path": rel, "module": module, "status": f.get("status", "proved"),
            "depth": s["derivation_depth"],
            "verdict": verdict or "unknown", "theorem": s["primary_theorem"],
            "reference": s["reference"], "premises": a.get("premise_structures", []),
            "declarations": [d for entry in verified for d in entry.get("declarations", [])],
            "caveats": a.get("caveats", []),
        })
    sources = {}
    for path in sorted((ROOT / "Chemlib").rglob("*.lean")):
        if path.name == "All.lean":
            continue
        mod = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        text = path.read_text(encoding="utf-8")
        sources[mod] = {"path": path.relative_to(ROOT).as_posix(), "imports": sorted(x for x in IMPORT_RE.findall(text) if x.startswith("Chemlib."))}
    if len(rows) != len(formal["entries"]):
        raise ValueError(f"catalog entry mismatch: expected {len(formal['entries'])}; rendered {len(rows)}")
    expected_sources = sum(1 for path in (ROOT / "Chemlib").rglob("*.lean") if path.name != "All.lean")
    if len(sources) != expected_sources:
        raise ValueError(f"source count mismatch: expected {expected_sources} non-barrel modules; found {len(sources)}")
    for row in rows:
        if row["module"] not in sources:
            raise ValueError(f"catalog module missing from Lean sources: {row['module']}")
        row["imports"] = sources[row["module"]]["imports"]
        row["source"] = sources[row["module"]]["path"]
    return formal, rows, sources, premises


def latex_escape(value):
    return (str(value).replace("\\", r"\textbackslash{}").replace("&", r"\&").replace("%", r"\%").replace("_", r"\_").replace("#", r"\#").replace("$", r"\$").replace("{", r"\{").replace("}", r"\}"))


def render_tex(domain, rows, sources):
    lines = [f"% Generated from chemlib metadata; domain: {domain}", f"\\chapter{{{latex_escape(domain)}}}", ""]
    domain_rows = [r for r in rows if r["domain"] == domain]
    for row in domain_rows:
        module = row["module"]
        imports = [x for x in row["imports"] if x in sources and x != module]
        lines += [f"\\section{{{latex_escape(row['title'])}}}", f"\\label{{{module}}}", f"\\lean{{{module}}}", r"\leanok"]
        if imports:
            lines.append("\\uses{" + ",".join(imports) + "}")
        if row["theorem"]:
            lines.append("\\proves{" + row["theorem"] + "}")
        if row["reference"]:
            lines.append("\\noindent\\textit{Primary literature:} " + latex_escape(row["reference"]) + r"\par")
        lines.append("")
    represented = {r["module"] for r in domain_rows}
    for module in sorted(set(sources) - {r["module"] for r in rows}):
        if module.split(".")[1] != domain:
            continue
        imports = [x for x in sources[module]["imports"] if x in sources and x != module]
        lines += [f"\\section{{{latex_escape(module.rsplit('.', 1)[-1])}}}", f"\\label{{{module}}}", f"\\lean{{{module}}}", r"\leanok"]
        if imports:
            lines.append("\\uses{" + ",".join(imports) + "}")
        lines.append("")
    return "\n".join(lines).rstrip() + "\n"


def render_content(domains):
    return "\\chapter{Overview}\n\\input{chapters/overview.tex}\n\n" + "".join(f"\\input{{chapters/{d}.tex}}\n" for d in domains)


def render_overview(rows, sources):
    return ("\\section{Scope}\n" + f"The catalog contains {len(rows)} proved entries across {len({r['domain'] for r in rows})} domains. "
            f"The source tree contains {len(sources)} non-barrel modules.\\par\n"
            "\\section{Core interfaces}\n" + ", ".join(f"\\lean{{{m}}}" for m in CORE_CLASSES.values()) + ".\\par\n")


def write_or_check(path, content, check):
    data = content.encode("utf-8")
    if check:
        if not path.is_file() or path.read_bytes() != data:
            raise ValueError(f"generated artifact is stale: {path.relative_to(ROOT)}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def build_tex(formal, rows, sources, check):
    out = ROOT / "blueprint"
    domains = list(formal["domains"])
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    match = re.fullmatch(r"leanprover/lean4:v(.+)", toolchain)
    if not match:
        raise ValueError(f"invalid lean-toolchain: {toolchain!r}")
    manifest = {"title": "Chemlib Blueprint", "authors": ["FormalChem contributors"],
                "github": "https://github.com/FormalChem/chemlib", "lean_version": formal.get("lean_version") or match[1],
                "domains": domains, "entries": len(rows), "modules": len(sources)}
    write_or_check(out / "blueprint.json", json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=True) + "\n", check)
    write_or_check(out / "src/content.tex", render_content(domains), check)
    write_or_check(out / "src/chapters/overview.tex", render_overview(rows, sources), check)
    for domain in domains:
        write_or_check(out / f"src/chapters/{domain}.tex", render_tex(domain, rows, sources), check)
    readme = "# Chemlib Blueprint\n\nLean Blueprint-compatible source chapters are in `src/`; the standalone dependency portal is generated on demand.\n\nBuild the portal with `python3 -B scripts/build_blueprint.py --web-out blueprint/web`. Check committed LaTeX and metadata with `python3 -B scripts/build_blueprint.py --check`.\n"
    write_or_check(out / "README.md", readme, check)
    return len(domains) + 2


def web_html(rows, sources, premises, graph=False):
    data = json.dumps({"rows": rows, "sources": sources, "premises": premises.get("structures", []), "classes": CORE_CLASSES}, ensure_ascii=False, separators=(",", ":"))
    title = "Dependency graph" if graph else "Chemlib Blueprint"
    css = """*{box-sizing:border-box}body{margin:0;background:#f4f7f7;color:#173238;font:15px/1.5 system-ui,-apple-system,Segoe UI,sans-serif}header{background:#0d3941;color:#f5f8f7;padding:2.1rem max(5vw,1rem)}header h1{margin:0;font:600 clamp(2rem,4vw,3.6rem)/1.1 Georgia,serif}header p{color:#c6d9d8;max-width:70rem}.wrap{max-width:1280px;margin:auto;padding:1.5rem}.stats,.cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(210px,1fr));gap:1rem}.stat,.card,.panel{background:white;border:1px solid #d5e0e0;border-radius:10px;padding:1rem}.stat strong{display:block;font:600 2rem Georgia;color:#146474}.toolbar{display:flex;flex-wrap:wrap;gap:.6rem;margin:1rem 0}.toolbar input,.toolbar select{padding:.65rem;border:1px solid #9fb7b8;border-radius:6px;background:white;color:#173238}.badge{display:inline-block;border-radius:99px;padding:.15rem .55rem;font-size:.75rem;background:#e4eeee;color:#24515a}.badge.caveat{background:#fff0d9;color:#805316}.card h3{margin:.3rem 0;font:600 1.05rem Georgia}.card a,.panel a{color:#116879}.muted{color:#5d7276}.grid{display:grid;grid-template-columns:minmax(0,1fr) 320px;gap:1rem}.graph{height:72vh;min-height:520px;background:#fff;border:1px solid #d5e0e0;border-radius:10px;overflow:hidden}.graph svg{width:100%;height:100%;touch-action:none}.node{cursor:pointer}.node rect{stroke:#fff;stroke-width:2}.node text{font-size:11px;fill:#173238}.edge{stroke:#9bb3b5;stroke-width:1.1;opacity:.7}.drawer{position:sticky;top:1rem;max-height:80vh;overflow:auto}.legend{display:flex;gap:.6rem;flex-wrap:wrap}.legend i{display:inline-block;width:.7rem;height:.7rem;border-radius:50%;margin-right:.25rem}@media(max-width:850px){.grid{grid-template-columns:1fr}.drawer{position:static;max-height:none}.graph{height:65vh;min-height:400px}}"""
    if graph:
        body = """<header><h1>Dependency graph</h1><p>Explore direct Lean imports across the library. Drag to pan; use the wheel to zoom. Select a module to inspect its audit and source links.</p></header><main class="wrap"><div class="toolbar"><input id="q" placeholder="Search modules…"><select id="domain"><option value="">All domains</option></select><select id="verdict"><option value="">All audit verdicts</option><option>verified_faithful</option><option>verified_with_caveats</option></select><select id="depth"><option value="">All depths</option><option>L0</option><option>L1</option><option>L2</option><option>L3</option></select><label><input id="hideMeta" type="checkbox"> Hide Foundations / Meta</label></div><div class="grid"><div class="graph"><svg id="svg" role="img" aria-label="Module dependency graph"><g id="scene"></g></svg></div><aside class="panel drawer" id="drawer"><h2>Module detail</h2><p class="muted">Select a node to show its audit record and links.</p></aside></div></main>"""
        js = r"""const DATA=__DATA__;const rows=DATA.rows,sources=DATA.sources,byMod=new Map(rows.map(r=>[r.module,r]));const svg=document.querySelector('#svg'),scene=document.querySelector('#scene'),drawer=document.querySelector('#drawer');const domains=[...new Set(rows.map(r=>r.domain))].sort();for(const d of domains){let o=document.createElement('option');o.value=d;o.textContent=d;document.querySelector('#domain').append(o)}const mods=Object.keys(sources).sort();const W=1500,H=Math.max(900,mods.length*26),x={Foundations:130,Structure:360,QuantumChemistry:590,Thermodynamics:820,StatisticalMechanics:1050,Kinetics:1280};function dom(m){return m.split('.')[1]||'Foundations'}const nodes=mods.map((m,i)=>({m,i,x:x[dom(m)]||((i%6)*220+100),y:45+i*22}));const pos=new Map(nodes.map(n=>[n.m,n]));scene.setAttribute('transform','translate(0,0) scale(1)');for(const m of mods){for(const dep of sources[m].imports||[]){if(pos.has(dep)){let a=pos.get(dep),b=pos.get(m),line=document.createElementNS('http://www.w3.org/2000/svg','line');line.setAttribute('x1',a.x+75);line.setAttribute('y1',a.y+10);line.setAttribute('x2',b.x);line.setAttribute('y2',b.y+10);line.setAttribute('class','edge');scene.append(line)}}}const auditColor=v=>v==='verified_faithful'?'#198b78':v==='verified_with_caveats'?'#d58a31':'#647c82';for(const n of nodes){const r=byMod.get(n.m),g=document.createElementNS('http://www.w3.org/2000/svg','g');g.setAttribute('class','node');g.dataset.module=n.m;let rect=document.createElementNS('http://www.w3.org/2000/svg','rect');rect.setAttribute('x',n.x);rect.setAttribute('y',n.y);rect.setAttribute('width',155);rect.setAttribute('height',20);rect.setAttribute('rx',5);rect.setAttribute('fill',auditColor(r?.verdict));let text=document.createElementNS('http://www.w3.org/2000/svg','text');text.setAttribute('x',n.x+6);text.setAttribute('y',n.y+14);text.textContent=n.m.split('.').slice(-2).join('.').slice(0,25);g.append(rect,text);g.onclick=()=>select(n.m);scene.append(g)}function select(m){const r=byMod.get(m),src=sources[m]?.path||'';drawer.innerHTML='<h2>'+esc(m)+'</h2>'+(r?'<p><span class="badge">'+esc(r.domain)+'</span> <span class="badge">'+esc(r.depth)+'</span> <span class="badge '+(r.verdict==='verified_with_caveats'?'caveat':'')+'">'+esc(r.verdict)+'</span></p><h3>'+esc(r.title)+'</h3><p>'+esc(r.reference||'')+'</p><p><b>Primary theorem</b><br>'+esc(r.theorem||'—')+'</p>':'<p>Infrastructure module</p>')+'<p><a target="_blank" rel="noopener" href="https://github.com/FormalChem/chemlib/blob/main/'+src+'">GitHub source</a> · <a target="_blank" rel="noopener" href="../'+m.replaceAll('.','/')+'.html">doc-gen4</a></p>'}function esc(s){let e=document.createElement('span');e.textContent=s||'';return e.innerHTML}let scale=1,tx=0,ty=0,drag=null;function transform(){scene.setAttribute('transform',`translate(${tx},${ty}) scale(${scale})`)}svg.onwheel=e=>{e.preventDefault();scale=Math.max(.2,Math.min(4,scale*(e.deltaY<0?1.1:.9)));transform()};svg.onpointerdown=e=>{drag=[e.clientX-tx,e.clientY-ty];svg.setPointerCapture(e.pointerId)};svg.onpointermove=e=>{if(drag){tx=e.clientX-drag[0];ty=e.clientY-drag[1];transform()}};svg.onpointerup=()=>drag=null;function filter(){const q=document.querySelector('#q').value.toLowerCase(),d=document.querySelector('#domain').value,v=document.querySelector('#verdict').value,l=document.querySelector('#depth').value,h=document.querySelector('#hideMeta').checked;document.querySelectorAll('.node').forEach(el=>{const r=byMod.get(el.dataset.module),m=el.dataset.module,ok=(!q||m.toLowerCase().includes(q)||r?.title.toLowerCase().includes(q))&&(!d||r?.domain===d)&&(!v||r?.verdict===v)&&(!l||r?.depth.startsWith(l))&&(!h||!/^Chemlib\.(Foundations|Meta)\./.test(m));el.style.display=ok?'':'none'})}for(const id of ['q','domain','verdict','depth','hideMeta'])document.getElementById(id).addEventListener('input',filter);"""
    else:
        body = f"""<header><h1>Chemlib Blueprint</h1><p>A verified, source-linked map of chemical mathematics in Lean 4: {len({r['domain'] for r in rows})} domains, {len(rows)} catalog entries, and their direct import structure.</p></header><main class="wrap"><section class="stats" id="stats"></section><h2>Core interfaces</h2><div class="cards" id="classes"></div><h2>Browse chapters</h2><div class="toolbar"><input id="q" placeholder="Search entries, theorem, or literature…"><select id="domain"><option value="">All domains</option></select><select id="verdict"><option value="">All audit verdicts</option><option>verified_faithful</option><option>verified_with_caveats</option></select></div><section class="cards" id="entries"></section><p><a href="dep_graph.html">Open the interactive dependency graph →</a></p></main>"""
        js = """const DATA=__DATA__,rows=DATA.rows;const counts=Object.fromEntries(['L0','L1','L2','L3'].map(k=>[k,rows.filter(r=>r.depth.startsWith(k)).length]));const faith=rows.filter(r=>r.verdict==='verified_faithful').length,caveat=rows.filter(r=>r.verdict==='verified_with_caveats').length;document.querySelector('#stats').innerHTML=[['Domains',new Set(rows.map(r=>r.domain)).size],['Catalog entries',rows.length],['Non-barrel modules',Object.keys(DATA.sources).length],['Derivation depth',Object.entries(counts).map(([k,v])=>k+' '+v).join(' · ')],['Semantic audit',faith+' faithful · '+caveat+' with caveats']].map(x=>'<article class="stat"><strong>'+x[1]+'</strong>'+x[0]+'</article>').join('');for(const [name,module] of Object.entries(DATA.classes)){document.querySelector('#classes').insertAdjacentHTML('beforeend','<article class="card"><h3>'+name+'</h3><p><a href="../'+module.replaceAll('.','/')+'.html">Interface API documentation</a></p></article>')}const domains=[...new Set(rows.map(r=>r.domain))].sort();for(const d of domains){let o=document.createElement('option');o.value=d;o.textContent=d;document.querySelector('#domain').append(o)}function esc(s){let e=document.createElement('span');e.textContent=s||'';return e.innerHTML}function render(){let q=document.querySelector('#q').value.toLowerCase(),d=document.querySelector('#domain').value,v=document.querySelector('#verdict').value;let list=rows.filter(r=>(!q||[r.title,r.module,r.theorem,r.reference].join(' ').toLowerCase().includes(q))&&(!d||r.domain===d)&&(!v||r.verdict===v));document.querySelector('#entries').innerHTML=list.map(r=>{let p=DATA.premises.find(x=>x.fqn===((r.premises||[])[0]||''));let src='https://github.com/FormalChem/chemlib/blob/main/'+r.source;return '<article class="card"><span class="badge">'+esc(r.domain)+'</span> <span class="badge">'+esc(r.depth.slice(0,2))+'</span> <span class="badge '+(r.verdict==='verified_with_caveats'?'caveat':'')+'">'+esc(r.verdict)+'</span><h3>'+esc(r.title)+'</h3><p class="muted">'+esc(r.module)+'</p><p><b>Primary theorem</b>: '+esc(r.theorem)+'</p><p><b>Literature</b>: '+esc(r.reference)+'</p>'+(p?'<p><b>ModelAssumptions witness</b>: <a href="../'+p.file.replace(/\\.lean$/,'')+'.html#L'+p.witness_line+'">'+esc(p.witness_display)+'</a></p>':'')+'<p><a target="_blank" rel="noopener" href="'+src+'">Lean source</a> · <a href="../'+r.module.replaceAll('.','/')+'.html">doc-gen4 API</a></p></article>'}).join('')}for(const id of ['q','domain','verdict'])document.getElementById(id).addEventListener('input',render);render();"""
    js = js.replace("__DATA__", data)
    return f"<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"><title>{title} · chemlib</title><style>{css}</style></head><body>{body}<script>{js}</script></body></html>"


def build_web(rows, sources, premises, out):
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(web_html(rows, sources, premises), encoding="utf-8")
    (out / "dep_graph.html").write_text(web_html(rows, sources, premises, True), encoding="utf-8")
    return 2


def validate_web(rows, sources, premises):
    unknown = [row["id"] for row in rows if row["verdict"] == "unknown"]
    if unknown:
        raise ValueError(f"unknown audit verdicts in Blueprint catalog: {unknown}")
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        build_web(rows, sources, premises, out)
        for page in (out / "index.html", out / "dep_graph.html"):
            content = page.read_text(encoding="utf-8")
            if re.search(r"\.lean#L[0-9]+", content):
                raise ValueError(f"broken doc-gen4 witness link in {page.name}")
            if shutil.which("node"):
                script = re.search(r"<script>(.*?)</script>", content, re.DOTALL)
                if not script:
                    raise ValueError(f"missing JavaScript in {page.name}")
                result = subprocess.run(["node", "--check"], input=script.group(1), text=True, capture_output=True)
                if result.returncode:
                    raise ValueError(f"invalid JavaScript in {page.name}: {result.stderr.strip()}")
    return 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--out-dir", type=Path, default=ROOT / "blueprint/web")
    parser.add_argument("--web-out", type=Path)
    args = parser.parse_args()
    try:
        formal, rows, sources, premises = load_data()
        tex_count = build_tex(formal, rows, sources, args.check)
        if args.check:
            validate_web(rows, sources, premises)
            web_count = 2
        else:
            web_count = build_web(rows, sources, premises, args.web_out or args.out_dir)
        print(f"Blueprint: entries={len(rows)} modules={len(sources)} tex_files={tex_count} web_files={web_count}")
        return 0
    except (OSError, ValueError, KeyError, RuntimeError, yaml.YAMLError) as exc:
        print(f"Blueprint error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
