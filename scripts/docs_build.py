#!/usr/bin/env python3
"""Generate the core premise inventory directly from Lean sources.

The English ledger at `docs/ASSUMPTION_LEDGER.md` and its Chinese mirror at
`docs/zh-CN/ASSUMPTION_LEDGER.md` are both derived from the same structures.
"""
import argparse
from collections import Counter
import tomllib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "docs/ASSUMPTION_LEDGER.md"
ZH_LEDGER = ROOT / "docs/zh-CN/ASSUMPTION_LEDGER.md"
LEDGER_SUFFIXES = ("Assumptions", "Hypotheses", "Premise", "Regularity")
EXTRA_PREMISE_STRUCTURES = {
    "CountercurrentBalance", "CocurrentBalance", "BoundedSpeedDescent", "CoexistenceAt",
    "SteadyExterior", "Equilibrium", "IdealVapourAt", "ExtensiveOn", "GibbsAt", "HelmholtzAt",
    "ChartAt", "PositiveKinetics", "LocalDetailedBalance", "ActivityKinetics", "FreeEnergyPotential",
    "EquilibriumReservoirs", "IsGenerator", "ECParams", "FrumkinParams", "VHParams", "VTParams",
    "TwoStateMultistepQEParams", "EffectiveTwoStatePreEquilibrium", "ThreeStateMultistepQEParams",
    "ThreeStateCompetitivePreEquilibrium", "Solid", "SerialChain", "Cartesian", "LadderBasis",
    "Sector", "EnergyJet", "IsInterfaceKinetics", "IsSiteEquilibrium",
    "IsDiluteMobilityTransport", "IsIdealVLEFromChemicalPotential",
    "IsSlabReactionDiffusion", "IsSphereReactionDiffusion",
    "IsSteadyCSTRBalance", "IsSteadyPFRProfile",
    "IsIdealElectrochemEquilibrium", "IsLinearizedSphericalPB", "IsRigidRotorMultiplet",
    "IsGrandEnsemble", "IsEuclideanInvariantEquilibrium",
    "UnitScale", "LabeledMolecularGraph", "SummableEnsemble",
}
PREFERRED_WITNESSES = {
    "Chemlib.StatisticalMechanics.GrandCanonical.IsGrandEnsemble": "isGrandEnsemble_witness",
    "Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsEuclideanInvariantEquilibrium":
        "isEuclideanInvariantEquilibrium_witness",
    "Chemlib.Foundations.MatrixTree.ModelAssumptions": "nontrivial_modelAssumptions_witness",
    "Chemlib.Composition.PetriNet.ModelAssumptions": "nontrivial_modelAssumptions_witness",
    "Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions": "nontrivial_hf_modelAssumptions_witness",
    "Chemlib.OrganicAndInorganic.HammettEquation.ModelAssumptions": "nontrivial_modelAssumptions_witness",
    "Chemlib.MaterialsAndSolidState.AvramiKinetics.ModelAssumptions":
        "spherical_growth_modelAssumptions_witness",
    "Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.ModelAssumptions":
        "diatomic_modelAssumptions_witness",
    "Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsolatedMoleculeAssumptions":
        "diatomic_modelAssumptions_witness",
    "Chemlib.ChemicalEngineering.HeatExchangerLMTD.CountercurrentBalance": "countercurrentBalance_witness",
    "Chemlib.ChemicalEngineering.HeatExchangerLMTD.CocurrentBalance": "cocurrentBalance_witness",
    "Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.Sector": "groundRotor_witness",
    "Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.EnergyJet": "groundRotor_witness",
    "Chemlib.Foundations.UnitSystems.UnitScale": "unitScale_nonempty",
    "Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble": "summableEnsemble_nonempty",
}
LEDGER_BASE = "Chemlib/Foundations/Premises.lean"

_STRUCTURE = re.compile(r"^(\s*)(?:@\[[^\]\n]+\]\s+)*structure\s+([A-Za-z_][\w'.]*)")
_NAMESPACE = re.compile(r"^namespace\s+([\w.]+)\s*$")
_SECTION = re.compile(r"^(?:noncomputable\s+)?section(?:\s+[\w.]+)?\s*$")
_END = re.compile(r"^end(?:\s+[\w.]+)?\s*$")
_FIELD = re.compile(
    r"^\s*([\w'?]+)"
    r"(?:\s+(?:\{[^{}]*\}|\([^()]*\)|\[[^\[\]]*\]))*"
    r"\s*:\s*(.*)$")


def strip_comments(source: str) -> str:
    """Remove nested block comments and line comments, keeping line numbers."""
    out, depth, i = [], 0, 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if source.startswith("-/", i) and depth:
            depth -= 1
            i += 2
            continue
        if depth:
            if source[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
            continue
        out.append(source[i])
        i += 1
    return "".join(out)


class Structures:
    """The premise-bearing structures of `Chemlib`.

    Extraction follows the protocol recorded in the ledger itself: a structure
    counts by suffix or explicit inclusion in `EXTRA_PREMISE_STRUCTURES`; its `where` block is
    the run of lines indented more deeply than the `structure` keyword; an
    explicit field is a line at that block's minimal indentation whose
    top-level colon separates a name from a type; fields inherited through
    `extends` are counted at the parent.
    """

    def __init__(self) -> None:
        self.rows: list[dict] = []
        for path in sorted((ROOT / "Chemlib").rglob("*.lean")):
            self.rows.extend(self._scan(path))
        # The shared premise base is not suffix-matched, because it usually
        # carries the parent structures themselves; its field counts are what a
        # child inherits, so they are scanned without the suffix filter.
        base = ROOT / LEDGER_BASE
        base_rows = self._scan(base, suffix_only=False)
        self.rows.extend(base_rows)
        for row in base_rows:
            row["from_base"] = True
        self.base = {row["fqn"]: row["nfields"] for row in base_rows}
        # `extends` names a parent by its short name, and many domains declare
        # a structure called `ModelAssumptions`, so candidates are indexed by
        # name and resolved per domain first.
        self._by_short: dict[str, list[dict]] = {}
        for row in self.rows:
            self._by_short.setdefault(row["name"], []).append(row)

    def _resolve(self, parent: str, domain: str) -> dict | None:
        short = parent.rsplit(".", 1)[-1]
        candidates = self._by_short.get(short, [])
        for row in candidates:
            if row["domain"] == domain and row.get("from_base"):
                return row
        for row in candidates:
            if row["domain"] == domain:
                return row
        return candidates[0] if len(candidates) == 1 else None

    @staticmethod
    def _scan(path: Path, suffix_only: bool = True) -> list[dict]:
        relative = path.relative_to(ROOT).as_posix()
        domain = path.relative_to(ROOT / "Chemlib").parts[0]
        lines = strip_comments(path.read_text(encoding="utf-8")).splitlines()
        found: list[dict] = []
        # `section ... end` blocks and `namespace ... end` blocks nest, so a
        # plain counter mislabels structures: the stack records each opener and
        # only namespace entries contribute to a qualified name.
        stack: list[tuple[str, ...]] = []
        index = 0
        while index < len(lines):
            line = lines[index]
            match = _NAMESPACE.match(line)
            if match:
                stack.append(tuple(match.group(1).split(".")))
                index += 1
                continue
            if _SECTION.match(line):
                stack.append(())
                index += 1
                continue
            if _END.match(line):
                if stack:
                    stack.pop()
                index += 1
                continue
            match = _STRUCTURE.match(line)
            if match:
                indent, name = len(match.group(1)), match.group(2)
                if name.endswith(LEDGER_SUFFIXES) or name in EXTRA_PREMISE_STRUCTURES or not suffix_only:
                    namespaces = [part for entry in stack for part in entry]
                    found.append(Structures._record(
                        line[match.end():], indent, name, lines, index,
                        namespaces, domain, relative))
            index += 1
        return found

    @staticmethod
    def _record(header: str, indent: int, name: str, lines: list[str],
                start: int, namespaces: list[str], domain: str,
                relative: str) -> dict:
        block, index = [], start + 1
        while index < len(lines):
            line = lines[index]
            if not line.strip():
                index += 1
                continue
            if len(line) - len(line.lstrip()) <= indent:
                break
            block.append(line)
            index += 1
        fields: list[tuple[str, str]] = []
        if block:
            least = min(len(line) - len(line.lstrip()) for line in block)
            for line in block:
                if len(line) - len(line.lstrip()) != least:
                    continue
                match = _FIELD.match(line)
                if match:
                    fields.append((match.group(1), match.group(2).strip()))
        propositional = [t == "Prop" or t.endswith(" Prop") for _n, t in fields]
        kind = "prop" if fields and all(propositional) else "data"
        # `extends` may continue onto following lines before `where`.
        clause = header
        cursor = start + 1
        while "where" not in clause and cursor < len(lines):
            if lines[cursor].strip() and not lines[cursor][0].isspace():
                break
            clause += " " + lines[cursor]
            cursor += 1
        extends = re.search(r"\bextends\b(.*?)(?:\s+where\b|$)", clause)
        parents = [parent.strip() for parent in extends.group(1).split(",")] if extends else []
        return {
            "fqn": ".".join(namespaces + [name]),
            "name": name,
            "domain": domain,
            "file": relative,
            "line": start + 1,
            "nfields": len(fields),
            "field_names": [field for field, _type in fields],
            "kind": kind,
            "extends": [parent for parent in parents if parent],
        }

    def inherited(self, row: dict, seen: frozenset[str] = frozenset()) -> int:
        """Fields contributed by the shared premise base along the ancestry.

        Only the base file's own structures contribute: when a structure
        extends a local parent that itself extends the base, the parent is
        traversed but its own fields are not counted, because they are already
        part of the parent's local baseline.
        """
        total = 0
        for parent in row["extends"]:
            short = parent.rsplit(".", 1)[-1]
            if short in seen:
                continue
            parent_row = self._resolve(parent, row["domain"])
            if parent_row is None:
                total += self.base.get(short, 0)
                continue
            if parent_row.get("from_base"):
                total += parent_row["nfields"]
            total += self.inherited(parent_row, seen | {short})
        return total


# Skip single-line let bindings in the result type before looking for the proof.
_DECLARATION = re.compile(
    r"^(?:public\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def)\s+([\w'.]+)\s*:(?!=)\s*"
    r"(?:let\s+[^\n]*\n\s*)*", re.M)
_RESULT_TOKEN = re.compile(r":=|->|=>|[\w'.]+|\S")


def result_type(code, start):
    """Group arguments so named parameters and nested arrows stay inside their type."""
    groups = [[]]
    for match in _RESULT_TOKEN.finditer(code, start):
        token = match[0]
        if len(groups) == 1 and token in (":=", "where"):
            return groups[0]
        if token in ("(", "[", "{", "⟨"):
            groups.append([])
        elif token in (")", "]", "}", "⟩"):
            if len(groups) == 1:
                break
            inner = groups.pop()
            # Only parentheses can group an entire result type.
            groups[-1].append(tuple(inner) if token == ")" else ())
        else:
            groups[-1].append(token)
    return []


def ungroup(tokens):
    while len(tokens) == 1 and isinstance(tokens[0], tuple):
        tokens = tokens[0]
    return tokens


def structure_application(tokens, names):
    """The structure must be the type constructor, not an argument or operand."""
    tokens = ungroup(tokens)
    return bool(tokens) and tokens[0] in names and all(
        isinstance(arg, tuple) or re.fullmatch(r"[\w'.]+|!", arg) for arg in tokens[1:])


def witness_result(tokens, names, pos_reals=frozenset()):
    """Recognize a constructed value, an inhabited type or an existential witness."""
    tokens = ungroup(tokens)
    if not tokens:
        return False
    head = tokens[0]
    if head == "Exists" and len(tokens) == 2:
        tokens = ungroup(tokens[1:])
        if not tokens or tokens[0] != "fun":
            return False
    separator = "=>" if head == "Exists" else ","
    if head in ("∃", "∀", "Exists") and separator in tokens:
        end = tokens.index(separator)
        binder = ungroup(tokens[1:end])
        if head != "∀" and ":" in binder and structure_application(binder[binder.index(":") + 1:], names):
            return True
        bound = pos_reals
        if head == "∀":
            # Only allow universal quantification over inhabited scalar base domains,
            # rejecting conditional vacuity such as `∀ h : False, Nonempty M`.
            if ":" not in binder:
                return False
            colon = binder.index(":")
            domain = ungroup(binder[colon + 1:])
            if len(domain) != 1 or domain[0] not in {"ℝ", "Real", "ℕ", "Nat", "ℤ", "Int"}:
                return False
            if domain[0] in ("ℝ", "Real"):
                vars_ = [v for v in binder[:colon] if isinstance(v, str) and re.fullmatch(r"\w[\w']*", v)]
                bound = pos_reals | frozenset(vars_)
        return witness_result(tokens[end + 1:], names, bound)
    # Reject arbitrary conditional witnesses (`False → Nonempty M`, `Nonempty M → Nonempty M`);
    # only allow a strictly positive real domain guard `0 < x` for an outer `∀ x : ℝ`.
    for i, token in enumerate(tokens):
        if token in ("→", "->"):
            lhs = ungroup(tokens[:i])
            if (len(lhs) == 3 and ((lhs[0] == "0" and lhs[1] == "<" and lhs[2] in pos_reals)
                                   or (lhs[2] == "0" and lhs[1] == ">" and lhs[0] in pos_reals))):
                return witness_result(tokens[i + 1:], names, pos_reals)
            return False
        if token in ("∃", "∀"):
            break
        if token in ("↔", "∨", "⟷"):
            return False
    if "∧" in tokens:
        i = tokens.index("∧")
        return witness_result(tokens[:i], names, pos_reals) or witness_result(tokens[i + 1:], names, pos_reals)
    if head == "Nonempty" and len(tokens) == 2:
        return structure_application(tokens[1:], names)
    return structure_application(tokens, names)


def quality_settings():
    path = ROOT / "formalchem.toml"
    if not path.exists():
        return True, True
    quality = tomllib.loads(path.read_text(encoding="utf-8"))["quality"]
    flags = (quality["require_five_point_model_assumptions_for_core"],
             quality["require_nonempty_premise_witness"])
    if not all(type(flag) is bool for flag in flags):
        raise ValueError("expected boolean premise requirements")
    return flags


def witness(row, require_section=True, require_witness=True):
    source = (ROOT / row["file"]).read_text()
    section = re.search(r"^## ModelAssumptions\s*$(.*?)-/", source, re.M | re.S)
    if require_section and (not section or len(re.findall(r"^\s*[-*] \*\*", section[1], re.M)) < 5):
        raise ValueError(f"missing five-point ModelAssumptions section in {row['file']}")
    code = strip_comments(source)
    preferred = PREFERRED_WITNESSES.get(row["fqn"])
    names = {row["name"]}
    if preferred:
        # A stronger witness may construct an extension of the requested structure.
        names.update(re.findall(r"^structure\s+(\w+).*?\bextends\s+" +
                                re.escape(row["name"]) + r"\b", code, re.M))
    for match in _DECLARATION.finditer(code):
        name = match[1]
        if preferred and name != preferred:
            continue
        if witness_result(result_type(code, match.end()), names):
            return name, code.count("\n", 0, match.start()) + 1
    if not require_witness:
        return None, None
    detail = f" ({preferred})" if preferred else ""
    raise ValueError(f"missing public witness for {row['fqn']}{detail}")


def witness_link(name, link, line):
    return f"[`{name}`]({link}{line})" if name else "—"


def render():
    flags = quality_settings()
    structures = Structures()
    lines = ["# Chemlib Assumption Ledger", "",
             "| Structure | Local fields | Extends | Inherited from Premises | Witness |",
             "|---|---|---|---:|---|"]
    for row in sorted(structures.rows, key=lambda r: r["fqn"]):
        name, line = witness(row, *flags)
        link = "../" + row["file"] + "#L"
        fields = ", ".join(f"`{n}`" for n in row["field_names"]) or "—"
        parents = ", ".join(f"`{n}`" for n in row["extends"]) or "—"
        lines.append(f"| [`{row['fqn']}`]({link}{row['line']}) | {fields} | {parents} | "
                     f"{structures.inherited(row)} | {witness_link(name, link, line)} |")
    return "\n".join(lines) + "\n"


def render_zh():
    flags = quality_settings()
    structures = Structures()
    collected = []
    for row in sorted(structures.rows, key=lambda r: r["fqn"]):
        name, line = witness(row, *flags)
        collected.append((row, name, line, structures.inherited(row)))
    domains = sorted({row["domain"] for row, _n, _l, _i in collected})
    by_domain = {domain: [] for domain in domains}
    for entry in collected:
        by_domain[entry[0]["domain"]].append(entry)

    summary = [
        "## 域汇总", "",
        "| 域 | 结构体 | 本地字段 | 继承自 Premises | 见证 |",
        "|---|---:|---:|---:|---:|",
    ]
    for domain in domains:
        group = by_domain[domain]
        summary.append(
            f"| `{domain}` | {len(group)} | "
            f"{sum(row['nfields'] for row, _n, _l, _i in group)} | "
            f"{sum(inherited for _r, _n, _l, inherited in group)} | {sum(bool(n) for _, n, _, _ in group)} |")
    summary.append(
        f"| 合计 | {len(collected)} | "
        f"{sum(row['nfields'] for row, _n, _l, _i in collected)} | "
        f"{sum(inherited for _r, _n, _l, inherited in collected)} | {sum(bool(n) for _, n, _, _ in collected)} |")

    sections = []
    for domain in domains:
        block = [
            f"### `{domain}`", "",
            "| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |",
            "|---|---|---|---:|---|",
        ]
        for row, name, line, inherited in by_domain[domain]:
            link = "../../" + row["file"] + "#L"
            fields = ", ".join(f"`{n}`" for n in row["field_names"]) or "—"
            parents = ", ".join(f"`{n}`" for n in row["extends"]) or "—"
            block.append(
                f"| [`{row['fqn']}`]({link}{row['line']}) | {fields} | {parents} | "
                f"{inherited} | {witness_link(name, link, line)} |")
        sections.append("\n".join(block))

    header = "\n".join([
        "# Chemlib 前提账目", "",
        "> 英文版：[`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md)；"
        "本页为中文镜像，条目与数据与英文版逐一对应。", "",
        "本页由 `scripts/docs_build.py` 扫描 `Chemlib/**/*.lean` 源码生成，记录每个承载前提的结构体："
        "完整的 Lean 限定名与声明位置、`where` 块中的本地显式字段、`extends` 列出的父结构、"
        "沿继承链来自 `Chemlib/Foundations/Premises.lean` 共享前提底座的字段数，"
        "以及同文件中构造该结构体实例的公开见证声明。", "",
        "阅读约定：结构体名称以 `Assumptions`、`Hypotheses`、`Premise` 或 `Regularity` 结尾，"
        "或属于显式列出的承载前提结构体。`结构` 与 `见证` 列给出 Lean 限定名，链接指向源文件中的声明行；"
        "`本地字段` 列出结构体 `where` 块内的显式字段名，经 `extends` 继承的字段属于父结构，"
        "不在子结构处重复计数；`父结构` 为 `extends` 子句列出的父结构；"
        "`继承自 Premises` 为沿继承链继承自共享前提底座的字段数。",
    ])
    return "\n\n".join([header, "\n".join(summary), "## 域明细", *sections]) + "\n"


def coverage_outputs():
    registry = ROOT / "docs/SEMANTIC_AUDIT.md"
    if not registry.is_file():
        return {}
    import audit

    entries = audit.load((ROOT / "formalization.yaml").read_bytes())["entries"]
    active = audit.records(registry.read_text(encoding="utf-8"))
    infra = active["SA-INFRA-Premises"]
    shared = len(audit.declarations(infra))
    rows = [active[e["id"]] for e in entries if e["id"] in active]
    counts = Counter(row["verdict"] for row in rows)
    stale = sum(row.get("derived_status") == "stale" for row in rows)
    total = len(entries)
    reviewed = len(rows)
    percent = f"{reviewed / total:.0%}" if total else "0%"
    registered = sum(len(group["declarations"]) for e in entries for group in e["verified_declarations"])
    audited = sum(len(audit.declarations(row)) for row in rows)
    verdicts = ("verified_faithful", "verified_with_caveats", "needs_revision", "stale")
    counts["stale"] = stale
    begin, end = "<!-- generated:coverage:begin -->", "<!-- generated:coverage:end -->"
    outputs = {}
    for zh, path in enumerate((registry, ROOT / "docs/zh-CN/SEMANTIC_AUDIT.md")):
        text = path.read_bytes().decode("utf-8")
        if text.count(begin) != 1 or text.count(end) != 1:
            raise ValueError(f"missing or duplicate coverage markers: {path}")
        before, rest = text.split(begin)
        old, after = rest.split(end)
        if "```" in old or "```" in before:
            raise ValueError(f"coverage markers must precede audit records: {path}")
        if zh:
            breakdown = "、".join(f"**{counts[v]}** 条 `{v}`" for v in verdicts)
            lines = [
                f"本台账记录 `FormalChem/chemlib` 全部 **{total} 条 proved 目录条目**（{registered:,} 条登记定理）及 "
                f"**`Chemlib.Foundations.Premises`** 基础设施模块（{shared} 条共享声明）的独立双盲语义审计结果。",
                "", "## 覆盖摘要", "",
                f"- **已审目录条目**：**{reviewed} / {total}（{percent}）**——{breakdown}",
                f"- **已审基础设施模块**：**1 / 1**（`{infra['module']}`，{shared} 条声明，`{infra['verdict']}`）",
                f"- **已审声明总数**：**{audited + shared:,}**（{audited:,} 条目录定理 + {shared} 条共享基础前提声明）",
            ]
        else:
            breakdown = ", ".join(f"**{counts[v]}** `{v}`" for v in verdicts)
            lines = [
                f"This ledger records independent dual-blind semantic audits covering all **{total} proved catalog entries** "
                f"({registered:,} registered theorems) and the **`Chemlib.Foundations.Premises`** infrastructure module "
                f"({shared} shared declarations) in `FormalChem/chemlib`.",
                "", "## Coverage Summary", "",
                f"- **Catalog entries audited**: **{reviewed} / {total} ({percent})** — {breakdown}",
                f"- **Infrastructure modules audited**: **1 / 1** (`{infra['module']}`, {shared} declarations, `{infra['verdict']}`)",
                f"- **Total audited declarations**: **{audited + shared:,}** ({audited:,} catalog theorems + {shared} shared foundation declarations)",
            ]
        outputs[path] = before + "\n".join([begin, *lines, end]) + after
    return outputs


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true")
    outputs = {LEDGER: render(), ZH_LEDGER: render_zh(), **coverage_outputs()}
    if parser.parse_args().check:
        stale = [path for path, output in outputs.items()
                 if not path.exists() or path.read_bytes() != output.encode("utf-8")]
        for path in stale:
            print(f"[stale] {path.relative_to(ROOT).as_posix()}")
        if stale:
            raise SystemExit("stale ledger: run python3 -B scripts/docs_build.py")
    else:
        for path, output in outputs.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            if not path.exists() or path.read_bytes() != output.encode("utf-8"):
                path.write_text(output, encoding="utf-8")
    print(f"Assumption ledger: {outputs[LEDGER].count('| [`Chemlib.')} structures")
    print(f"中文前提账目：{outputs[ZH_LEDGER].count('| [`Chemlib.')} 个结构体")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
