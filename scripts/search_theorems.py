#!/usr/bin/env python3
"""Search indexed Chemlib theorems and their Lean source signatures without building Lean."""

import argparse
import gzip
from functools import lru_cache
import json
from pathlib import Path
import re

from architecture_metrics import COMMAND, code_only, declarations, signature


ROOT = Path(__file__).resolve().parents[1]
ALIAS = re.compile(r"(?m)^alias\s+([\w.']+)\s*:=\s*([\w.']+)")


@lru_cache(maxsize=64)
def source_signatures(path):
    """Resolve theorem names in each namespace, retaining active section binders."""
    result = {}
    if not path.exists():
        return result
    for file in sorted(path.rglob("*.lean")) if path.is_dir() else [path]:
        code = code_only(file.read_text(encoding="utf-8"))
        headers = {cmd.start(): (text, sig) for cmd, text, sig in declarations(code)
                   if cmd["kind"] in ("theorem", "lemma", "def", "abbrev", "structure", "class", "opaque")
                   and "private" not in cmd["mods"]}
        scopes = []
        for cmd in COMMAND.finditer(code):
            kind = cmd["kind"]
            if kind == "namespace":
                scopes.append(code[cmd.end():code.find("\n", cmd.end())].strip())
            elif kind == "section":
                scopes.append("")
            elif kind == "end" and scopes:
                scopes.pop()
            elif cmd.start() in headers:
                text, sig = headers[cmd.start()]
                name = sig.split()[0]
                full = ".".join([s for s in scopes if s] + [name]).removeprefix("_root_.")
                header = signature(text)
                result[full] = (" ".join(header.split()), " ".join(sig[len(header):].split()))
        for alias, target in ALIAS.findall(code):
            matches = [k for k in result if k.endswith("." + target)]
            if len(matches) == 1:
                key = matches[0]
                header, context = result[key]
                result[key[:-len(target)] + alias] = (header.replace(target, alias, 1), context)
    return result


OPERATORS = {"≤": "LE.le", "<=": "LE.le", "<": "LT.lt", "=": "Eq", "≠": "Ne",
             "!=": "Ne", "∃": "Exists", "↔": "Iff", "<->": "Iff", "¬": "Not",
             "∧": "And", "∨": "Or"}
TOKEN = re.compile(r"<->|<=|!=|[≤<=≠∃↔¬∧∨]|[\w']+(?:\.[\w']+)*")


def constants(expr):
    tokens = [OPERATORS.get(t, t) for t in TOKEN.findall(expr) if t != "_"]
    if not tokens and expr.strip() != "_":
        raise ValueError(f"invalid type pattern {expr!r}")
    return tokens


def contains(names, target):
    return any(n and (n == target or n.endswith("." + target)) for n in names)


def type_filter(pattern):
    pattern = pattern.replace("⊢", "|-")
    if re.search(r"(?:\|-|(?<!<)->|→)\s*$", pattern):
        raise ValueError("missing conclusion in type pattern")
    left, turnstile, right = pattern.partition("|-")
    if "|-" in right:
        raise ValueError("expected at most one |-")
    required = [c for part in left.split(",") for c in constants(part)] if left.strip() else []
    conclusion = constants(right) if turnstile else []
    # Infix notation supplies the head even when the left operand is named.
    head = next((OPERATORS[t] for t in TOKEN.findall(right) if t in OPERATORS),
                conclusion[0] if conclusion else None)

    def matches(row):
        names = row["classes"] + row["hyps"] if turnstile else row["all_consts"]
        return (all(contains(names, c) for c in required)
                and (not head or contains([row["concl_head"]], head))
                and all(contains(row["concl_consts"], c) for c in conclusion))
    return matches


def load_index():
    path = ROOT / "catalog/type_index.json"
    if path.exists():
        index = json.loads(path.read_bytes())
    elif path.with_suffix(".json.gz").exists():
        with gzip.open(path.with_suffix(".json.gz")) as stream:
            index = json.load(stream)
    else:
        raise ValueError("missing type index. Run python3 -B scripts/kernel.py --type-index")
    if index.get("schema_version") != 1 or len(index["declarations"]) != index["declaration_count"]:
        raise ValueError("invalid type index. Regenerate with scripts/kernel.py --type-index")
    return index["declarations"]


def search(args):
    matches = type_filter(args.type)
    query = re.compile(args.query if args.regex else re.escape(args.query), re.IGNORECASE)
    # Catalog entries annotate results only. They never supply candidates or type data.
    catalog = ROOT / "catalog/ai_index.json"
    entries = json.loads(catalog.read_bytes())["entries"] if catalog.exists() else []
    metadata = {name: entry for entry in entries for name in entry["declarations"]}
    for row in load_index():
        name, module = row["name"], row["module"]
        if args.name.casefold() not in name.casefold() or args.module.casefold() not in module.casefold():
            continue
        if args.typeclass and not contains(row["classes"], args.typeclass):
            continue
        if args.concl and not contains([row["concl_head"]], OPERATORS.get(args.concl, args.concl)):
            continue
        if not matches(row):
            continue
        entry = metadata.get(name, {})
        domain = entry.get("domain", module.split(".")[1] if "." in module else module)
        if args.domain and args.domain.casefold() != domain.casefold():
            continue
        premises = entry.get("premise_structures", [])
        if args.premise and not contains(premises + row["all_consts"], args.premise):
            continue
        path = module.replace(".", "/") + ".lean"
        title, ident = entry.get("title", ""), entry.get("id", "")
        if args.query and not any(query.search(s) for s in (name, title, ident)):
            if not any(query.search(s) for s in source_signatures(ROOT / path).get(name, ())):
                continue
        yield dict(row, path=path, domain=domain, title=title, id=ident,
                   import_module=module, premise_structures=premises)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--type", default="", help="constants anywhere, or hypotheses |- conclusion head")
    parser.add_argument("--class", dest="typeclass", help="typeclass binder")
    parser.add_argument("--concl", help="conclusion head")
    parser.add_argument("--name", default="", help="declaration name substring")
    parser.add_argument("--module", default="", help="defining module substring")
    parser.add_argument("--query", default="", help="name, signature, entry title or ID")
    parser.add_argument("--domain", help="catalog domain, e.g. Kinetics")
    parser.add_argument("--premise", help="catalog premise structure or signature identifier")
    parser.add_argument("--regex", action="store_true", help="interpret --query as a regex")
    parser.add_argument("--json", action="store_true", help="print an array of matches")
    parser.add_argument("--signatures", action=argparse.BooleanOptionalAction, default=True,
                        help="show available source signatures for displayed matches")
    parser.add_argument("--limit", type=int, default=20, help="maximum results (default 20)")
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("--limit must be nonnegative")
    try:
        results = list(search(args))
    except (ValueError, OSError, re.error) as exc:
        parser.error(str(exc))
    rows = results[:args.limit]
    for row in rows:
        if args.signatures:
            row["signature"], row["section_binders"] = source_signatures(
                ROOT / row["path"]).get(row["name"], ("", ""))
    if args.json:
        print(json.dumps(rows, ensure_ascii=False, indent=2))
    else:
        print(f"{len(results)} matches")
        for row in rows:
            print(f"{row['name']}  [{row['domain']}]  import {row['import_module']}")
            if row.get("signature"):
                print("  " + row["signature"])
            if row.get("section_binders"):
                print("  section variables: " + row["section_binders"])


if __name__ == "__main__":
    main()
