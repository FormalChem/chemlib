#!/usr/bin/env python3
"""Generate the core premise inventory from kernel metadata.

The English ledger at `docs/ASSUMPTION_LEDGER.md` and its Chinese mirror at
`docs/zh-CN/ASSUMPTION_LEDGER.md` are both derived from the same structures.
"""
import argparse
import json
from collections import Counter
import tomllib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "docs/ASSUMPTION_LEDGER.md"
ZH_LEDGER = ROOT / "docs/zh-CN/ASSUMPTION_LEDGER.md"


class Structures:
    """Compatibility view shared with the AI index."""

    def __init__(self):
        data = json.loads((ROOT / "catalog/premise_metadata.json").read_bytes())
        self.rows = data["structures"]
        if (data["schema_version"] != 1 or not self.rows
                or len({r["fqn"] for r in self.rows}) != len(self.rows)):
            raise ValueError("invalid premise metadata")

    @staticmethod
    def inherited(row):
        return row["inherited"]


def quality_settings():
    path = ROOT / "formalchem.toml"
    if not path.exists():
        return True, True
    quality = tomllib.loads(path.read_text(encoding="utf-8"))["quality"]
    flags = (quality["require_five_point_physical_scope_for_core"],
             quality["require_nonempty_premise_witness"])
    if not all(type(flag) is bool for flag in flags):
        raise ValueError("expected boolean premise requirements")
    return flags


def witness(row, require_section=True, require_witness=True):
    source = (ROOT / row["file"]).read_text()
    section = re.search(r"^## Physical Scope\s*$(.*?)-/", source, re.M | re.S)
    if require_section and (not section or len(re.findall(r"^\s*[-*] \*\*", section[1], re.M)) < 5):
        raise ValueError(f"missing five-point Physical Scope section in {row['file']}")
    if require_witness and not all(row.get(k) for k in ("witness_fqn", "witness_display", "witness_line")):
        raise ValueError(f"missing public witness for {row['fqn']}")
    return row.get("witness_display"), row.get("witness_line")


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
    active = audit.records(audit.load_ledger_text(ROOT))
    infra = active["SA-INFRA-Premises"]
    shared = len(audit.declarations(infra))
    metadata = audit.load((ROOT / "catalog/semantic_metadata.yaml").read_bytes())["entries"]
    rows = [active[e["id"]] for e in entries if e["id"] in active
            and metadata[e["id"]]["record_id"] != "pending"]
    counts = Counter(row["verdict"] for row in rows)
    stale = sum(row.get("derived_status") == "stale" for row in rows)
    total = len(entries)
    reviewed = len(rows)
    percent = "100%" if total and reviewed == total else (f"{(1000 * reviewed // total) / 10:.1f}%" if total else "0%")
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
                f"**`Chemlib.Foundations.Premises`** 基础设施模块（{shared} 条共享声明）的独立双盲语义审计进度。",
                "", "## 覆盖摘要", "",
                f"- **已审目录条目**：**{reviewed} / {total}（{percent}）**——{breakdown}",
                f"- **已审基础设施模块**：**1 / 1**（`{infra['module']}`，{shared} 条声明，`{infra['verdict']}`）",
                f"- **已审声明总数**：**{audited + shared:,}**（{audited:,} 条目录定理 + {shared} 条共享基础前提声明）",
            ]
        else:
            breakdown = ", ".join(f"**{counts[v]}** `{v}`" for v in verdicts)
            lines = [
                f"This ledger records independent dual-blind semantic audit progress for **{total} proved catalog entries** "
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
