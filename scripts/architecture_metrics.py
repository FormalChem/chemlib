#!/usr/bin/env python3
"""Report inter-module kernel dependencies and check the v0.32 architecture."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
from typing import NamedTuple

import kernel

ROOT = Path(__file__).resolve().parents[1]
CLASSES = (
    "Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState",
    "Chemlib.StatisticalMechanics.CanonicalSystem.CanonicalEnsemble",
    "Chemlib.Kinetics.ActivatedRateClass.ActivatedRateLaw",
    "Chemlib.SurfaceAndCatalysis.IsothermClass.AdsorptionIsotherm",
    "Chemlib.Foundations.StoichiometricSystem",
    "Chemlib.Foundations.LinearTransportLaw",
    "Chemlib.Kinetics.ReversibleInterface",
    "Chemlib.Foundations.ChemicalMixture",
    "Chemlib.Thermodynamics.ThermodynamicPhase",
    "Chemlib.Kinetics.ReactionNetworkSystem",
    "Chemlib.QuantumChemistry.Operators.QuantumHamiltonianSystem",
)
# Frozen after the consolidation and the namespace-preserving DimensionalLaws move.
OVERLAYS = frozenset({
    "Chemlib.AnalyticalChemistry.DimensionalAnalytical",
    "Chemlib.Biochemistry.DimensionalBiochemistry",
    "Chemlib.Bridges.DimensionalLaws",
    "Chemlib.ChemicalEngineering.DimensionalTransport",
    "Chemlib.Composition.SignalFlowGraphsCore",
    "Chemlib.Composition.SymmetricMonoidalNetworksCore",
    "Chemlib.Electrochemistry.DimensionalElectrochemistry",
    "Chemlib.EnvironmentalAndGeochemistry.DimensionalEnvironmental",
    "Chemlib.Foundations.DimensionalChemistry",
    "Chemlib.Kinetics.AutocatalysisQuantity",
    "Chemlib.Kinetics.DimensionalKinetics",
    "Chemlib.Kinetics.StoichCore",
    "Chemlib.MaterialsAndSolidState.DimensionalMaterials",
    "Chemlib.MaterialsAndSolidState.DulongPetitCore",
    "Chemlib.MaterialsAndSolidState.SommerfeldGasCore",
    "Chemlib.MaterialsAndSolidState.SommerfeldGasQuantity",
    "Chemlib.Meta.ChemTacticsCore",
    "Chemlib.NuclearAndRadiochemistry.DimensionalNuclear",
    "Chemlib.PolymerAndSoftMatter.DimensionalPolymer",
    "Chemlib.QuantumChemistry.AdditionTheoremQuantity",
    "Chemlib.QuantumChemistry.ClebschGordanQuantity",
    "Chemlib.QuantumChemistry.ElectronicStructureCore",
    "Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy",
    "Chemlib.StatisticalMechanics.EnsembleCore",
    "Chemlib.StatisticalMechanics.MeanFieldMagnetizationQuantity",
    "Chemlib.Structure.MatchingPolynomialQuantity",
    "Chemlib.Structure.MolecularCore",
    "Chemlib.Structure.SachsTheoremCore",
    "Chemlib.SurfaceAndCatalysis.DimensionalCatalysis",
    "Chemlib.SurfaceAndCatalysis.ThermalDesorptionQuantity",
    "Chemlib.Thermodynamics.CaratheodoryIntegrabilityCore",
    "Chemlib.Thermodynamics.ChemicalEquilibriumCore",
    "Chemlib.Thermodynamics.DimensionalThermodynamics",
    "Chemlib.Thermodynamics.EquationOfStateQuantity",
})

# Source signatures for the offline search UI only. No dependency edge uses this lexer.
FAMILY = [c.rsplit(".", 1)[1] for c in CLASSES]
# Scan delimiters separately inside nested comments so quotes and -- in
# documentation cannot swallow a closing delimiter.
LEX = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
BLOCK = re.compile(r'/-|-/')
COMMAND = re.compile(
    r"(?m)^[ \t]*(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
    r"(?P<mods>(?:(?:noncomputable|private|protected|public|meta|local|scoped|unsafe|partial)\s+)*)"
    r"(?P<kind>section|namespace|end|variables?|instance|class|structure|"
    r"theorem|lemma|def|abbrev|example|opaque|axiom|inductive|open|export|"
    r"include|omit|alias|notation|attribute|macro_rules|syntax|elab|macro|initialize|set_option|module|import|#\w+)\b"
)
BINDER = re.compile(r"[(\{]\s*([\w'\s]+?)\s*:\s*([^(){}]+)[)}]")
CLASS_BINDER = re.compile(
    r"(?<!\!)\[\s*(?:(\w+'*)\s*:\s*)?(?:[\w']+\.)*("
    + "|".join(FAMILY) + r")\b([^\]]*)\]"
)
WORDS = re.compile(r"[\w']+")


def code_only(source):
    pieces = []
    pos = 0
    while match := LEX.search(source, pos):
        pieces.append(source[pos:match.start()])
        pos = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                token = BLOCK.search(source, pos)
                if not token:
                    raise ValueError("unclosed Lean block comment")
                depth += 1 if token[0] == "/-" else -1
                pos = token.end()
        pieces.append(" " + "\n" * source.count("\n", match.start(), pos))
    return "".join(pieces) + source[pos:]


def signature(text, result_type=False):
    """Ignore named arguments and defaults inside balanced binders."""
    depth = 0
    for token in re.finditer(r"[(){}\[\]⟨⟩]|:=|:|\bwhere\b|^\s*\|", text, re.M):
        if token[0] in "({[⟨":
            depth += 1
        elif token[0] in ")}]⟩":
            depth -= 1
        elif token[0] == ":":
            if result_type and depth == 0:
                return text[token.end():].lstrip()
        elif depth == 0:
            return "" if result_type else text[:token.start()]
    return "" if result_type else text


def declarations(code):
    """Yield commands with the section variables used by their signatures."""
    scopes = [[]]
    commands = list(COMMAND.finditer(code))
    for i, command in enumerate(commands):
        kind = command["kind"]
        stop = commands[i + 1].start() if i + 1 < len(commands) else len(code)
        text = code[command.end():stop].strip()
        if kind in ("namespace", "section"):
            scopes.append([])
        elif kind == "end":
            if len(scopes) > 1:
                scopes.pop()
        elif kind in ("variable", "variables"):
            scopes[-1].append(text)
        elif kind in ("class", "structure", "instance", "theorem", "lemma", "def",
                      "abbrev", "example", "opaque", "axiom", "inductive"):
            sig = signature(text)
            used = set(WORDS.findall(sig))
            active = []
            for scope in reversed(scopes):
                for variables in reversed(scope):
                    for binder in reversed(list(BINDER.finditer(variables))):
                        if used.intersection(binder[1].split()):
                            active.append(binder[0])
                            used.update(WORDS.findall(binder[2]))
            for scope in scopes:
                for variables in scope:
                    for binder in CLASS_BINDER.finditer(variables):
                        # The first argument is the model. Sharing a species or
                        # reaction index alone does not use its class instance.
                        model = WORDS.search(binder[3])
                        if binder[1] in used or (model and model[0] in used):
                            active.append(binder[0])
            yield command, text, sig + " " + " ".join(active)


class Decl(NamedTuple):
    name: str
    module: str
    kind: str
    span: list | None
    binders: list
    head: str
    carrier: str | None
    canonical: str | None
    fields: list
    instance: bool
    types: list
    values: list | None
    private: bool
    internal: bool
    projection: bool


def probe(modules, env, root=ROOT):
    """Import every body (including private helpers) and the entire module DAG."""
    source = ("module\n" + "".join(f"import all {m}\n" for m in sorted(modules))
              + (ROOT / "scripts/ArchitectureProbe.lean").read_text())
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "graph.jsonl"
        result = subprocess.run(["lean", "-j1", "--stdin"], input=source, text=True, cwd=root,
                                env=dict(env, GRAPH=str(path)), stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        kernel.require(result.returncode == 0, result.stdout or "Lean graph extraction failed")
        with path.open() as rows:
            return read_graph(rows, modules)


def read_graph(rows, modules):
    imports, starts, decls = {}, defaultdict(list), {}
    for line in rows:
        row = json.loads(line)
        if len(row) == 2:
            imports[row[0]] = set(row[1])
        elif len(row) == 3:
            starts[row[0]].append(row[1:])
        else:
            d = Decl(*row)
            kernel.require(d.module in modules, f"unexpected owner {d.module}: {d.name}")
            kernel.require(d.kind != "axiom" and (d.kind not in {"thm", "def", "abbrev", "opaque"}
                           or d.values is not None), f"missing kernel body: {d.name}")
            decls[d.name] = d
    kernel.require(modules.keys() <= imports.keys() and decls, "incomplete kernel graph")
    return imports, starts, decls


def source_declarations(sources, starts, decls):
    """Join source names to Lean selection ranges, and declVal syntax to kernel end positions."""
    from audit import lean_tokens

    expected, definitions, offsets = set(), set(), {}
    for m, text in sources.items():
        offsets[m] = [0] + [i + 1 for i, c in enumerate(text) if c == "\n"]
        prev = None
        for token, pos in lean_tokens(text):
            if prev in {"theorem", "lemma"} and re.match(r"[\w«]", token):
                expected.add((m, pos))
            elif prev in {"def", "abbrev", "opaque"}:
                definitions.add((m, pos))
            prev = token

    named, lengths, missing = set(), {}, []
    for d in decls.values():
        if not d.span or d.internal or d.projection:
            continue
        m = d.module
        line, col, last, end = d.span
        lines = offsets[m]
        start = lines[line - 1] + col
        if d.kind != "thm":
            if d.kind in {"def", "abbrev", "opaque"} and (
                    d.instance or (m, start) in definitions):
                named.add(d.name)
            continue
        if (m, start) not in expected:  # aliases, ext, equations, generated helpers
            continue
        expected.remove((m, start))
        named.add(d.name)
        positions = [p for p in starts[m] if d.span[:2] <= p < d.span[2:]]
        if not positions:
            missing.append(d.name)
            continue
        row, column = min(positions)
        begin = lines[row - 1] + column
        rhs = sources[m][begin:lines[last - 1] + end].removeprefix(":=")
        counted = set()
        for token, pos in lean_tokens(rhs, literals=True):
            first = rhs.count("\n", 0, pos)
            counted.update(range(first, first + 1 + token.count("\n")))
        if counted:
            lengths[d.name] = len(counted)
        else:
            missing.append(d.name)
    kernel.require(not expected, f"unresolved theorem locations: {sorted(expected)[:12]}")
    return named, lengths, missing


def structural_checks(sources, imports):
    from audit import direct_imports, lean_tokens

    problems = defaultdict(list)
    checked = defaultdict(int)
    # Include source headers as well as the olean DAG, even for indirect local imports.
    graph = dict(imports)
    for m, src in sources.items():
        graph[m] = imports[m] | set(direct_imports(src))
    for m, src in sorted(sources.items()):
        domain, leaf = m.split(".")[1], m.split(".")[-1]
        if (leaf.endswith(("Core", "Quantity")) or "Dimensional" in leaf) and m not in OVERLAYS:
            problems["newOverlays"].append(m)
        if not (leaf == "All" and m.count(".") == 2):
            # Imports, comments, namespace shells and examples do not establish an API.
            tokens = {word for word, _ in lean_tokens(src)}
            if not any(t in tokens for t in ("theorem", "lemma", "def", "instance", "structure",
                       "class", "inductive", "opaque", "abbrev", "macro", "syntax", "elab",
                       "attribute", "register_simp_attr", "initialize", "macro_rules", "notation")):
                problems["forwardingStubs"].append(m)
        if domain == "Foundations":
            for target in sorted(graph[m]):
                if target.startswith("Chemlib.") and not target.startswith(
                        ("Chemlib.Foundations.", "Chemlib.Meta.")):
                    problems["reverseImports"].append([m, target])
        if domain not in {"Composition", "Structure", "Foundations"} or m in {
                "Chemlib.Structure.All", "Chemlib.Structure.CoulsonFormula"}:
            continue
        checked[domain] += 1
        seen, pending = set(), list(graph[m])
        while pending:
            target = pending.pop()
            if target in seen:
                continue
            seen.add(target)
            for family in ("MeasureTheory", "Analysis.Fourier"):
                if target == "Mathlib." + family or target.startswith("Mathlib." + family + "."):
                    problems[family].append([m, target])
            pending.extend(graph.get(target, ()))
    return dict(checked), {k: sorted(problems[k]) for k in (
        "forwardingStubs", "reverseImports", "MeasureTheory", "Analysis.Fourier", "newOverlays")}


def distribution(sample):
    count = len(sample)
    short = sum(1 <= n <= 2 for n in sample)
    return dict(proofsMeasured=count, medianProofLines=statistics.median(sample) if count else None,
                shortProofs=short, shortShare=short / count if count else None)


def pure(m):
    return m.split(".")[1] not in {"Meta", "Foundations", "Bridges"} and not m.endswith(
        (".All", "Instances", "Synthesis", "Bridge"))


def adjudications(data):
    roles = {}
    for cls, instances in data.items():
        for name, decision in instances.items():
            kernel.require(name not in roles, f"duplicate adjudication: {name}")
            roles[name] = {**decision, "class": cls}
    return roles


def class_metrics(classes, roles, decls, named, consumers):
    rows, problems = {}, defaultdict(list)
    registered = {n for n, d in decls.items() if d.instance and d.head in classes}
    problems["staleAdjudications"] = sorted(roles.keys() - registered)
    for cls in classes:
        instances, carriers = {}, set()
        if cls not in decls or decls[cls].kind != "class":
            problems["missingClasses"].append(cls)
        for name in sorted(registered):
            d = decls[name]
            if d.head != cls:
                continue
            entry = roles.get(d.name, {})
            role = entry.get("role")
            carrier = decls.get(d.canonical)
            empty = d.canonical in {"Unit", "PUnit"} or (
                carrier and carrier.kind in {"struct", "class"}
                and all(prop for _, prop, _ in carrier.fields))
            if empty or role == "empty":
                problems["emptyCarriers"].append(d.name)
            if (role not in {"data", "wrapper", "empty", "tail"} or
                    entry.get("class") != cls or entry.get("carrier") != d.carrier
                    or not isinstance(entry.get("reason"), str) or not entry["reason"].strip()
                    or not d.canonical or not d.carrier):
                problems["unclassified"].append(d.name)
                continue
            if empty:
                role = "empty"
            instances[d.name] = role
            if role == "data" and pure(d.module):
                carriers.add(d.canonical)
        generic = {n for n in named if decls[n].kind == "thm" and not decls[n].private
                   and cls in decls[n].binders}
        users = set().union(*(consumers[n] for n in generic))
        admitted = len(carriers) >= 3 and len(users) >= 2
        if not admitted:
            problems["inadmissible"].append(cls)
        rows[cls] = dict(instances=instances, distinctData=sorted(carriers),
                         genericTheorems=sorted(generic), consumerModules=sorted(users),
                         admitted=admitted)
    return rows, {k: problems[k] for k in ("missingClasses", "emptyCarriers", "unclassified",
                                          "staleAdjudications", "inadmissible")}


def measure(sources, graph, roles, classes=CLASSES):
    imports, starts, decls = graph
    named, lengths, missing = source_declarations(sources, starts, decls)
    consumers, edges = defaultdict(set), defaultdict(set)
    for n in sorted(named):
        src = decls[n]
        values = set(src.values)
        for ref in values | set(src.types):
            dst = decls[ref]
            if src.module == dst.module:
                continue
            if dst.instance:
                role = "instanceUse"
            elif ref not in values or ref not in named:
                continue
            elif dst.kind == "thm":
                role = "theoremReuse"
                if src.kind == "thm":
                    consumers[ref].add(src.module)
            else:
                role = "definitionReuse"
            edges[role].add((n, ref))
            a, b = src.module.split(".")[1], dst.module.split(".")[1]
            if a != b and not {a, b} & {"Foundations", "Meta"}:
                edges["crossDomainPairs"].add((src.module, dst.module))
    rows, issues = class_metrics(classes, roles, decls, named, consumers)
    checked, problems = structural_checks(sources, imports)
    problems.update(issues, missingProofs=missing)
    facts = {n for n in named if decls[n].kind == "thm"}
    witnesses = {n for n in facts if n.endswith("_nonempty")}
    totals = {key: len(edges[key]) for key in
              ("definitionReuse", "theoremReuse", "instanceUse", "crossDomainPairs")}
    totals.update(theorems=len(facts - witnesses), nonempty=len(witnesses), inferredInstances=None,
                  missingProofs=len(missing), includingWitnesses=distribution(list(lengths.values())),
                  **distribution([val for n, val in lengths.items() if n not in witnesses]))
    modules = {}
    by_module = defaultdict(set)
    for n in facts:
        by_module[decls[n].module].add(n)
    for m in sources:
        local = by_module[m]
        sample = [lengths[n] for n in local - witnesses if n in lengths]
        modules[m] = dict(imports=sorted(imports[m]), theorems=len(local - witnesses),
                          nonempty=len(local & witnesses), missingProofs=len(local - lengths.keys()),
                          inferredInstances=None, definitionReuse=0, theoremReuse=0, instanceUse=0,
                          crossDomainConsumers=[], **distribution(sample))
    for key in ("definitionReuse", "theoremReuse", "instanceUse"):
        for n, _ in edges[key]:
            modules[decls[n].module][key] += 1
    for user, provider in sorted(edges["crossDomainPairs"]):
        modules[provider]["crossDomainConsumers"].append(user)
    return dict(totals=totals, classes=rows, checked=checked, problems=problems,
                edges={k: sorted(v) for k, v in edges.items()}, proofLines=lengths,
                modules=modules)


def summary(report):
    return dict(totals=report["totals"], checked=report["checked"], problems=report["problems"],
                classes={cls: {k: len(row[k]) for k in
                         ("instances", "distinctData", "genericTheorems", "consumerModules")}
                         for cls, row in report["classes"].items()})


def main():
    import audit

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="include named edges and proof lengths")
    parser.add_argument("--check-v032", action="store_true", help="enforce architecture constraints")
    args = parser.parse_args()
    os.chdir(ROOT)
    sources = {".".join(p.relative_to(ROOT).with_suffix("").parts): p.read_text()
               for p in sorted((ROOT / "Chemlib").rglob("*.lean"))}
    roles = adjudications(audit.load((ROOT / "catalog/carriers.yaml").read_bytes()))
    graph = probe(sources, kernel.lean_env())
    result = measure(sources, graph, roles)
    if args.json:
        result["adjudications"] = roles
        result["declarations"] = [graph[2][n]._asdict() for n in sorted(graph[2])]
    print(json.dumps(result if args.json else summary(result), indent=2, sort_keys=True))
    return int(args.check_v032 and any(result["problems"].values()))


if __name__ == "__main__":
    sys.exit(main())
