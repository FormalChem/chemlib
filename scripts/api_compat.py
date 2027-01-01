#!/usr/bin/env python3
"""Report and enforce the public declaration API baseline."""
import argparse, gzip, hashlib, json, re, tomllib
from pathlib import Path
from audit import lean_tokens
ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / "catalog/api_baseline.json.gz"

def current_version():
    """Read the package version used by the current checkout."""
    data = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    return "v" + str(data["version"]).lstrip("v")

def rows():
    data = json.loads(gzip.open(ROOT / "catalog/type_index.json.gz", "rt", encoding="utf-8").read())
    generated = {"ctor", "recursor"}
    suffixes = (".mk", ".inj", ".injEq", ".sizeOf_spec", ".casesOn", ".rec", ".recOn",
                ".noConfusion", ".noConfusionType", ".below", ".brecOn", ".eq_1")
    out = {}
    for row in data["declarations"]:
        name = row["name"]
        if row.get("kind") in generated or name.endswith(suffixes) or "._proof_" in name:
            continue
        out[name] = {k: row.get(k) for k in ("module", "kind", "hyps", "concl_head", "concl_consts")}
    return out

def read_baseline():
    if not BASELINE.exists(): return {"version": current_version(), "declarations": {}}
    return json.loads(gzip.open(BASELINE, "rt", encoding="utf-8").read())

def write_baseline(data):
    BASELINE.parent.mkdir(exist_ok=True)
    with gzip.open(BASELINE, "wt", encoding="utf-8", compresslevel=9) as f:
        json.dump(data, f, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def global_simp_declarations():
    """Return global ``@[simp]`` attribute sites, with comments and strings removed."""
    sites = []
    for path in sorted((ROOT / "Chemlib").rglob("*.lean")):
        tokens = list(lean_tokens(path.read_text(encoding="utf-8")))
        i = 0
        while i < len(tokens):
            if tokens[i][0] != "@[":
                i += 1
                continue
            heads = []
            current = []
            depth = 0
            j = i + 1
            while j < len(tokens):
                token = tokens[j][0]
                if depth == 0 and token == "]":
                    if current:
                        heads.append(current)
                    break
                if depth == 0 and token == ",":
                    heads.append(current)
                    current = []
                elif token in {"(", "[", "{", "⟨"}:
                    depth += 1
                    current.append(token)
                elif token in {")", "]", "}", "⟩"} and depth:
                    depth -= 1
                    current.append(token)
                else:
                    current.append(token)
                j += 1
            if j < len(tokens) and any(
                    "simp" in head and "local" not in head and "scoped" not in head
                    for head in heads):
                line = path.relative_to(ROOT).as_posix(), path.read_text(encoding="utf-8").count(
                    "\n", 0, tokens[i][1]) + 1
                sites.append(f"{line[0]}:{line[1]}")
            i = j + 1 if j < len(tokens) else len(tokens)
    return sites

def main(argv=None):
    p=argparse.ArgumentParser()
    p.add_argument("--mode", choices=("report","semver-minor"), default="report")
    p.add_argument("--version", default=current_version(), help="version to report or write")
    p.add_argument("--update-baseline", action="store_true")
    p.add_argument("--simp-list", action="store_true", help="include global @[simp] declaration sites")
    a=p.parse_args(argv)
    current=rows()
    simp_sites = global_simp_declarations()
    if a.update_baseline:
        write_baseline({"version":a.version,"declarations":current,
                        "global_simp_declarations":simp_sites})
        print(f"baseline updated: {len(current)}")
        return 0
    baseline = read_baseline()
    old=baseline.get("declarations", {})
    old_simp = baseline.get("global_simp_declarations")
    removed=sorted(set(old)-set(current)); changed=sorted(k for k in set(old)&set(current) if old[k]!=current[k]); added=sorted(set(current)-set(old))
    simp_removed = sorted(set(old_simp) - set(simp_sites)) if old_simp is not None else []
    simp_added = sorted(set(simp_sites) - set(old_simp)) if old_simp is not None else []
    report = {"baseline":len(old),"current":len(current),"removed":removed,"changed":changed,"added":added,
              "global_simp_count": len(simp_sites), "simp_removed": simp_removed,
              "simp_added": simp_added, "version": a.version}
    if a.simp_list:
        report["global_simp_declarations"] = simp_sites
    print(json.dumps(report, indent=2))
    if a.mode == "semver-minor" and (removed or changed or simp_removed): return 1
    return 0
if __name__ == "__main__": raise SystemExit(main())
