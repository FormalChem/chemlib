#!/usr/bin/env python3
"""Measure Chemlib source architecture without building Lean.

Counts are syntactic. Imports are direct, aggregate counts are unions, and
file lengths include comments and blank lines. Generic calls are identified by
theorem names visible through the import graph, without Lean elaboration.
"""

import argparse
import json
import math
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
PREMISES = "Chemlib.Foundations.Premises"
CLASSES = {
    "EquationOfState": "eos_modules",
    "CanonicalEnsemble": "canonical_modules",
    "ActivatedRateLaw": "activated_modules",
    "AdsorptionIsotherm": "isotherm_modules",
    "StoichiometricSystem": "stoichiometric_modules",
    "LinearTransportLaw": "transport_modules",
    "ReversibleInterface": "reversible_modules",
    "ChemicalMixture": "mixture_modules",
    "ThermodynamicPhase": "phase_modules",
    "ReactionNetworkSystem": "reaction_network_modules",
    "QuantumHamiltonianSystem": "hamiltonian_modules",
    "QuantumHamiltonianSystemFamily": "hamiltonian_family_modules",
}
# Scalar and coupled laws share both API modules and one coverage metric.
FAMILY = {name: name for name in CLASSES}
FAMILY["LinearFluxLaw"] = "LinearTransportLaw"
MINIMUM = {
    "eos_modules": 8, "canonical_modules": 10, "activated_modules": 12,
    "isotherm_modules": 10, "total_typeclass_modules": 40,
    "total_generic_theorems": 30, "signature_premises_modules": 100,
    "domain_quantity_modules": 25, "domain_quantity_domains": 10,
}

# Scan delimiters separately inside nested comments so quotes and -- in
# documentation cannot swallow a closing delimiter.
LEX = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
BLOCK = re.compile(r'/-|-/')
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta|private)[ \t]+)*import[ \t]+([\w.']+)")
COMMAND = re.compile(
    r"(?m)^[ \t]*(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
    r"(?P<mods>(?:(?:noncomputable|private|protected|public|meta|local|scoped|unsafe|partial)\s+)*)"
    r"(?P<kind>section|namespace|end|variables?|instance|class|structure|"
    r"theorem|lemma|def|abbrev|example|opaque|axiom|inductive|open|export|"
    r"attribute|macro_rules|syntax|elab|macro|initialize|set_option|module|import|#\w+)\b"
)
BINDER = re.compile(r"[(\{]\s*([\w'\s]+?)\s*:\s*([^(){}]+)[)}]")
CLASS_BINDER = re.compile(
    r"(?<!\!)\[\s*(?:(\w+'*)\s*:\s*)?(?:[\w']+\.)*("
    + "|".join(FAMILY) + r")\b([^\]]*)\]"
)
REPRESENTATION = re.compile(r"\b(?:RepresentationTheory|PointGroupRepresentation|Representation)\b")
MANIFOLD = re.compile(
    r"\b(?:Manifold|IsManifold|ChartedSpace|ModelWithCorners|ContMDiff|MDifferentiable)\b")
QUANTITY = re.compile(r"\bQuantity\b")
TOOLS = re.compile(
    r"\b(?:dim_eq|positivity|chemlib_simp|UnitScale|toUnits|"
    r"chemlib_(?:units|convert|bound|maxwell|crn))\b")
SIMP = re.compile(r"@\[[^\]]*\bchemlib_simp\b")
DOMAIN_SIMP = re.compile(r"\bchemlib_(?:(?:stoich|thermo)_)?simp\b")
CHEM_TACTIC = re.compile(
    r"(?<![.\w'])chemlib_(?:pos|units|simp_all|stoich|thermo|"
    r"convert|bound|maxwell|crn)(?![\w'])")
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
                      "abbrev", "example", "opaque", "axiom"):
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


def reachable(module, imports):
    seen = set()
    todo = list(imports[module])
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(imports.get(name, ()))
    return seen


def measure():
    sources, imports, long_files = {}, {}, []
    for path in sorted((ROOT / "Chemlib").rglob("*.lean")):
        relative = path.relative_to(ROOT)
        name = ".".join(relative.with_suffix("").parts)
        raw = path.read_text(encoding="utf-8")
        code = code_only(raw)
        imports[name] = set(IMPORT.findall(code))
        if path.name == "All.lean":
            continue
        sources[name] = code
        lines = len(raw.splitlines())
        if lines > 800:
            long_files.append({"path": relative.as_posix(), "lines": lines})

    structures = sorted(text.split()[0].split(".")[-1]
                        for cmd, text, _ in declarations(sources[PREMISES])
                        if cmd["kind"] == "structure")
    if not structures:
        raise ValueError("no Premises structures found")
    premises = re.compile(r"\b(?:" + "|".join(map(re.escape, structures)) + r")\b")
    metrics = {
        "non_unit_mixture_instances": 0,
        "non_barrel_modules": len(sources), "files_over_800": len(long_files),
        "over_800": long_files, "bare_mathlib_tactic": 0,
        "premises_structures": structures, "import_premises": 0,
        "signature_premises_modules": 0, "bare_constants_without_premises": 0,
        "total_quantity_modules": 0, "domain_quantity_modules": 0,
        "domain_quantity_with_dim_tactic": 0, "chemlib_simp_modules": 0,
        "chemlib_simp_rules": 0, "dim_eq_modules": 0, "classes": {},
        "representation_modules": 0, "manifold_modules": 0,
    }
    # An island has no direct consumer outside the barrels. Count imports
    # only when both endpoints are library sources, never facades or Mathlib.
    edges = {(src, dst) for src in sources for dst in imports[src] if dst in sources}
    cross_domain = {(src, dst) for src, dst in edges if src.split(".")[1] != dst.split(".")[1]}
    imported = {dst for _, dst in edges}
    islands = sorted(sources.keys() - imported)
    non_terminal = [m for m in islands if not m.endswith("Synthesis")
                    and not m.startswith("Chemlib.Bridges.")
                    and m not in {"Chemlib.Meta.Automation", "Chemlib.Meta.Status"}]
    domain_sources = {m for m in sources if m.split(".")[1] not in {"Foundations", "Meta"}}
    pure_domain = {m for m in domain_sources if not m.startswith("Chemlib.Bridges.")
                   and not m.endswith(("Instances", "Synthesis", "Bridge"))}
    real_consumers = {dst for src, dst in edges if not src.startswith("Chemlib.Bridges.")
                      and not src.endswith(("Synthesis", "Instances"))}
    uncovered = []
    metrics.update(
        non_terminal_islands=len(non_terminal), non_terminal_island_modules=non_terminal,
        pure_domain_modules=len(pure_domain),
        pure_domain_with_real_consumers=len(pure_domain & real_consumers),
        pure_domain_real_consumer_ratio=len(pure_domain & real_consumers) / len(pure_domain),
        cross_domain_import_edges=len(cross_domain),
        cross_domain_modules=len({m for edge in cross_domain for m in edge}),
        modules_with_consumers=len(imported), island_count=len(islands),
        island_modules=islands,
        isolated_modules=sorted(set(islands) - {src for src, _ in edges}),
    )
    definitions = {cls: set() for cls in FAMILY}
    instances = {cls: [] for cls in FAMILY}
    generic = {cls: {} for cls in FAMILY}
    references, owners, domains = {}, {}, set()
    strict_modules, theorem_domains = set(), set()
    bodies = {}
    metrics.update(foundations_modules=0, meta_modules=0, domain_quantity_theorem_modules=0,
                   domain_chem_tactics_modules=0, domain_simp_rules_total=0)
    for module, code in sources.items():
        domain = module.split(".")[1]
        metrics["foundations_modules"] += domain == "Foundations"
        metrics["meta_modules"] += domain == "Meta"
        has_quantity_theorem = False
        expressions = []
        metrics["bare_mathlib_tactic"] += IMPORT.findall(code).count("Mathlib.Tactic")
        # Count a module once, whether it imports the theory or uses its API directly.
        metrics["representation_modules"] += bool(REPRESENTATION.search(code))
        metrics["manifold_modules"] += bool(MANIFOLD.search(code))
        has_premises = bare = quantity_tool = dim = False
        rules = 0
        references[module] = set()
        for cmd, text, sig in declarations(code):
            kind = cmd["kind"]
            public = "private" not in cmd["mods"]
            name = text.split()[0].split(".")[-1] if text else ""
            if name and kind != "example":
                owners.setdefault(name, set()).add(module)
            rules += bool(SIMP.search(cmd["attrs"]))
            metrics["domain_simp_rules_total"] += len(DOMAIN_SIMP.findall(cmd["attrs"]))
            if kind == "class" and name in FAMILY:
                definitions[name].add(module)
            if kind == "instance":
                # A class in a parameter is not the result of the instance.
                result = signature(text, result_type=True)
                match = re.match(r"(?:[\w']+\.)*(\w+)\b", result)
                if match and match[1] in FAMILY:
                    instances[match[1]].append(module)
                    # A pure phase uses Unit as its sole species.
                    if match[1] == "ChemicalMixture" and not re.search(
                            r"\bUnit\s*(?::=|where\b|$)", result):
                        metrics["non_unit_mixture_instances"] += 1
            if public and kind in ("theorem", "lemma"):
                theorem_sig = sig[len(text.split()[0]):]
                has_quantity_theorem |= bool(QUANTITY.search(theorem_sig))
                for binder in CLASS_BINDER.finditer(sig):
                    generic[binder[2]][module, cmd.start()] = name
            if public and kind in ("theorem", "lemma", "def", "structure"):
                if kind != "structure" or re.search(r"\bextends\b", sig):
                    has_premises |= bool(premises.search(sig[len(text.split()[0]):]))
                    bare |= any(typ.strip() == "ℝ" and
                                {"R", "kB", "F", "NA"}.intersection(names.split())
                                for names, typ in BINDER.findall(sig))
            if kind in ("theorem", "lemma", "def", "example", "instance", "abbrev"):
                expression = text
                if kind not in ("example", "instance"):
                    expression = text[len(text.split()[0]):]
                # Drop the declaration header, including binders and local names.
                expressions.append(text[len(signature(text)):])
                references[module].update(WORDS.findall(expression))
                dim |= bool(re.search(r"\bdim_eq\b", expression))
                if kind in ("theorem", "lemma", "def"):
                    quantity_tool |= bool(QUANTITY.search(expression + " " + sig)
                                          and TOOLS.search(expression))
        bodies[module] = "\n".join(expressions)
        if domain != "Meta":
            metrics["domain_chem_tactics_modules"] += bool(CHEM_TACTIC.search(bodies[module]))
        if (module in domain_sources and not has_quantity_theorem
                and module + "Quantity" not in sources):
            uncovered.append(module)
        if module in domain_sources and has_quantity_theorem:
            metrics["domain_quantity_theorem_modules"] += 1
            theorem_domains.add(domain)
        if module != PREMISES:
            metrics["import_premises"] += PREMISES in imports[module]
            metrics["signature_premises_modules"] += has_premises
            # Meta tactics also use R and F as generic real parameters.
            if not module.startswith("Chemlib.Meta."):
                metrics["bare_constants_without_premises"] += bare and not has_premises
        if QUANTITY.search(IMPORT.sub("", code)):
            metrics["total_quantity_modules"] += 1
            parts = module.split(".")
            if len(parts) > 2 and parts[1] not in ("Foundations", "Meta"):
                domains.add(parts[1])
                metrics["domain_quantity_modules"] += 1
                metrics["domain_quantity_with_dim_tactic"] += quantity_tool
        metrics["chemlib_simp_rules"] += rules
        metrics["chemlib_simp_modules"] += rules > 0
        metrics["dim_eq_modules"] += dim

    metrics["domain_total_modules"] = (
        len(sources) - metrics["foundations_modules"] - metrics["meta_modules"]
    )
    metrics["domain_quantity_theorem_domains"] = len(theorem_domains)
    metrics["domain_quantity_domains"] = len(domains)
    metrics["quantity_domains"] = sorted(domains)
    visible = {m: reachable(m, imports) for m in sources}
    all_modules, all_theorems = set(), set()
    metrics["class_details"] = {
        name: {"instances": len(instances[name]), "generic_theorems": len(generic[name])}
        for name in FAMILY
    }
    for cls, key in CLASSES.items():
        members = [name for name, family in FAMILY.items() if family == cls]
        for name in members:
            if name != cls:
                definitions[cls].update(definitions[name])
                instances[cls].extend(instances[name])
                generic[cls].update(generic[name])
        # The class can live in either half of a pair. Canonical uses System for carriers.
        api_mods = definitions[cls].copy()
        for owner in definitions[cls]:
            stem = re.sub(r"(?:Class|Interface)$", "", owner)
            for suffix in ("Class", "Interface", "System"):
                partner = stem + suffix
                if partner in sources and owner in imports[partner]:
                    api_mods.add(partner)
        # Some APIs use the class name itself as the namespace.
        namespaces = {m.split(".")[-1] for m in api_mods} | set(members)
        ns_alt = "|".join(map(re.escape, sorted(namespaces)))
        opened = re.compile(rf"(?m)^\s*open\s+[^\n]*\b(?:{ns_alt})\b")
        consumers = set(instances[cls])
        strict_modules.update(definitions[cls])
        strict_modules.update(instances[cls])
        strict_modules.update(owner for owner, _ in generic[cls])
        for (owner, _), theorem in generic[cls].items():
            bare_call = re.compile(rf"(?<![.\w']){re.escape(theorem)}(?![\w'])")
            qualified = re.compile(rf"\b(?:{ns_alt})\.{re.escape(theorem)}\b")
            for module, names in references.items():
                if theorem not in names or owner not in visible[module]:
                    continue
                # Do not infer a generic call from a concrete projection
                # with the same short name in another visible namespace.
                candidates = owners[theorem] & (visible[module] | {module})
                code = sources[module]
                if len(candidates) == 1 or qualified.search(code) or opened.search(code):
                    consumers.add(module)
                    # Bare imports and unrelated projections such as h.rate_pos do not count.
                    body = bodies[module]
                    if qualified.search(body) or bare_call.search(body):
                        strict_modules.add(module)
        modules = api_mods | consumers | {m for m in sources if imports[m] & api_mods}
        metrics["classes"][cls] = {
            "modules_importing_or_defining": len(modules),
            "instance_count": len(instances[cls]),
            "modules_with_instances": len(set(instances[cls])),
            "generic_theorems_with_class_binder": len(generic[cls]),
            "domain_consumer_modules": len(consumers - api_mods),
        }
        metrics[key] = len(modules)
        all_modules.update(modules)
        all_theorems.update(generic[cls])
    # After folding LinearFluxLaw into LinearTransportLaw, count only family roots.
    metrics.update(
        domain_without_quantity_coverage=len(uncovered),
        domain_without_quantity_modules=uncovered,
        total_core_instances=sum(len(instances[cls]) for cls in CLASSES),
        native_in_domain_instances=sum(m in pure_domain for cls in CLASSES for m in instances[cls]),
        pure_domain_core_class_modules=len(pure_domain & strict_modules),
        pure_domain_core_class_adoption=len(pure_domain & strict_modules) / len(pure_domain),
    )
    metrics["strict_typeclass_modules"] = len(strict_modules)
    metrics["total_typeclass_modules"] = len(all_modules)
    metrics["total_generic_theorems"] = len(all_theorems)
    return metrics


def failures(metrics, v028=False):
    for key in ("files_over_800", "bare_mathlib_tactic"):
        if metrics[key]:
            yield f"{key} == 0 (actual {metrics[key]})"
    limits = MINIMUM
    if v028:
        limits = {
            "strict_typeclass_modules": 155, "total_generic_theorems": 300,
            "cross_domain_import_edges": 900,
            "domain_quantity_theorem_modules": math.ceil(0.80 * metrics["domain_total_modules"]),
            "domain_quantity_domains": 20,
            "domain_chem_tactics_modules": 130, "domain_simp_rules_total": 500,
            "dim_eq_modules": 180,
        }
        if metrics["island_count"] > 85:
            yield f"island_count <= 85 (actual {metrics['island_count']})"
    for key, limit in limits.items():
        if metrics[key] < limit:
            yield f"{key} >= {limit} (actual {metrics[key]})"


def failures_v029(metrics):
    yield from failures(metrics, v028=True)
    counts = {name: values["instance_count"] for name, values in metrics["classes"].items()}
    for name, minimum in {
        "ThermodynamicPhase": 12, "ChemicalMixture": 12,
        "QuantumHamiltonianSystem": 10, "ReactionNetworkSystem": 10,
    }.items():
        if counts[name] < minimum:
            yield f"{name} instances >= {minimum} (actual {counts[name]})"
    mixtures = metrics["non_unit_mixture_instances"]
    if mixtures < 12:
        yield f"non-Unit ChemicalMixture instances >= 12 (actual {mixtures})"
    total = sum(counts.values())
    if total < 130:
        yield f"core instances >= 130 (actual {total})"
    for key, minimum in (("strict_typeclass_modules", 168), ("total_generic_theorems", 430)):
        if metrics[key] < minimum:
            yield f"{key} >= {minimum} (actual {metrics[key]})"
    if metrics["island_count"] > 25:
        yield f"island_count <= 25 (actual {metrics['island_count']})"


def failures_v030(metrics):
    for key in ("files_over_800", "bare_mathlib_tactic", "bare_constants_without_premises",
                "domain_without_quantity_coverage", "non_terminal_islands"):
        if metrics[key] != 0:
            yield f"{key} == 0 (actual {metrics[key]})"
    if metrics["island_count"] > 18:
        yield f"island_count <= 18 (actual {metrics['island_count']})"
    for key, minimum in {
        "native_in_domain_instances": 130, "total_core_instances": 220,
        "pure_domain_core_class_adoption": 0.60, "pure_domain_real_consumer_ratio": 0.72,
        "strict_typeclass_modules": 230, "total_generic_theorems": 550,
        "domain_chem_tactics_modules": 300, "dim_eq_modules": 330,
        "domain_simp_rules_total": 950,
    }.items():
        if metrics[key] < minimum:
            yield f"{key} >= {minimum} (actual {metrics[key]})"


def markdown(metrics):
    print("# Chemlib architecture\n")
    print("| Metric | Count |\n|---|---:|")
    labels = {
        "non_unit_mixture_instances": "ChemicalMixture instances with non-Unit species",
        "non_barrel_modules": "Non-barrel modules",
        "domain_without_quantity_coverage": "Domain modules without Quantity coverage",
        "non_terminal_islands": "Non-terminal modules without consumers",
        "pure_domain_modules": "Pure domain modules",
        "pure_domain_core_class_modules": "Pure domain modules using core classes",
        "pure_domain_core_class_adoption": "Core class adoption in pure domain modules",
        "pure_domain_with_real_consumers": "Pure domain modules with qualifying consumers",
        "pure_domain_real_consumer_ratio": "Direct consumer coverage in pure domain modules",
        "native_in_domain_instances": "Core instances in pure domain modules",
        "total_core_instances": "Total core instances",
        "strict_typeclass_modules": "Modules defining or using core class APIs",
        "foundations_modules": "Foundations modules",
        "meta_modules": "Meta modules",
        "domain_total_modules": "Domain modules",
        "domain_quantity_theorem_modules": "Domain modules with Quantity theorem signatures",
        "domain_quantity_theorem_domains": "Domains with Quantity theorem signatures",
        "domain_chem_tactics_modules": "Non-Meta modules using chemistry tactics",
        "domain_simp_rules_total": "Chemistry simp registrations",
        "representation_modules": "Modules using representation theory",
        "manifold_modules": "Modules using manifolds",
        "cross_domain_import_edges": "Direct cross-domain imports",
        "cross_domain_modules": "Modules participating in cross-domain imports",
        "modules_with_consumers": "Modules imported by non-barrel modules",
        "island_count": "Modules without non-barrel consumers",
        "files_over_800": "Files over 800 lines",
        "bare_mathlib_tactic": "Bare `import Mathlib.Tactic` lines",
        "import_premises": "Modules importing Premises",
        "signature_premises_modules": "Modules with Premises in public signatures",
        "bare_constants_without_premises": "Bare constant modules without Premises signatures",
        "total_quantity_modules": "All Quantity modules",
        "domain_quantity_modules": "Domain Quantity modules",
        "domain_quantity_with_dim_tactic": (
            "Domain modules using Quantity and automation or units together"
        ),
        "chemlib_simp_modules": "Modules declaring `chemlib_simp` rules",
        "chemlib_simp_rules": "`chemlib_simp` rules",
        "dim_eq_modules": "Modules invoking `dim_eq`",
        "domain_quantity_domains": "Domains using Quantity",
        "total_typeclass_modules": "Distinct modules importing or defining core classes",
        "total_generic_theorems": "Distinct generic theorems",
    }
    for key, value in metrics.items():
        if isinstance(value, float):
            print(f"| {labels[key]} | {value:.2%} |")
        elif isinstance(value, int) and key not in CLASSES.values():
            print(f"| {labels[key]} | {value} |")
    print("\n| Class | Importing or defining | Instances | Instance modules | "
          "Generic theorems | Domain consumers |")
    print("|---|---:|---:|---:|---:|---:|")
    for cls, row in metrics["classes"].items():
        print(f"| {cls} | " + " | ".join(map(str, row.values())) + " |")
    print("\nLinearTransportLaw includes LinearFluxLaw.")
    print("\nTotals count distinct modules and declarations across classes.")
    print("\nPremises structures include " + ", ".join(metrics["premises_structures"]) + ".")
    if metrics["quantity_domains"]:
        print("\nQuantity domains include " + ", ".join(metrics["quantity_domains"]) + ".")
    if metrics["over_800"]:
        print("\n| File over 800 lines | Lines |\n|---|---:|")
        for item in metrics["over_800"]:
            print(f"| `{item['path']}` | {item['lines']} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="print machine-readable counts")
    parser.add_argument("--check-v023", action="store_true", help="enforce v0.2.3 thresholds")
    parser.add_argument("--check-v028", action="store_true", help="enforce v0.28 thresholds")
    parser.add_argument("--check-v029", action="store_true", help="enforce v0.29 thresholds")
    parser.add_argument("--check-v030", action="store_true", help="enforce v0.30 thresholds")
    args = parser.parse_args()
    metrics = measure()
    if args.json:
        print(json.dumps(metrics, indent=2, sort_keys=True))
    else:
        markdown(metrics)
    if args.check_v023 or args.check_v028 or args.check_v029 or args.check_v030:
        failed = list(failures(metrics)) if args.check_v023 else []
        if args.check_v030:
            failed.extend(failures_v030(metrics))
        if args.check_v029:
            failed.extend(failures_v029(metrics))
        elif args.check_v028:
            failed.extend(failures(metrics, v028=True))
        for failure in failed:
            print(f"Failed: {failure}", file=sys.stderr)
        return int(bool(failed))
    return 0


if __name__ == "__main__":
    sys.exit(main())
