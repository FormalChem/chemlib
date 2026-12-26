#!/usr/bin/env python3
"""Search indexed Chemlib theorems and their Lean source signatures without building Lean."""

import argparse
from itertools import islice
import json
from pathlib import Path
import re

from architecture_metrics import COMMAND, code_only, declarations, signature


ROOT = Path(__file__).resolve().parents[1]
CLASS = re.compile(r"\[\s*(?:[\w']+\s*:\s*)?([\w.']+)(?=\s|\])")
ALIAS = re.compile(r"(?m)^alias\s+([\w.']+)\s*:=\s*([\w.']+)")


def typeclasses(binders):
    """Read top-level instance binders, excluding indexing and list notation."""
    depth = 0
    for token in re.finditer(r"[(){}\[\]⟨⟩:]", binders):
        if token[0] == ":" and depth == 0:
            break
        if token[0] == "[" and depth == 0:
            match = CLASS.match(binders, token.start())
            if match:
                yield match[1]
        if token[0] in "({[⟨":
            depth += 1
        elif token[0] in ")}]⟩":
            depth -= 1


def source_signatures(path):
    """Resolve theorem names in each namespace, retaining active section binders."""
    result = {}
    for file in sorted(path.rglob("*.lean")) if path.is_dir() else [path]:
        code = code_only(file.read_text(encoding="utf-8"))
        headers = {cmd.start(): (text, sig) for cmd, text, sig in declarations(code)
                   if cmd["kind"] in ("theorem", "lemma") and "private" not in cmd["mods"]}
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


def matches_name(needle, names):
    return not needle or any(needle.casefold() in (n.casefold(), n.split(".")[-1].casefold())
                             for n in names)


def search(entries, args, pattern):
    premise_names = {p.rsplit(".", 1)[-1].casefold() for e in entries
                     for p in e["premise_structures"]}
    for entry in entries:
        if args.domain and entry["domain"].casefold() != args.domain.casefold():
            continue
        signatures = source_signatures(ROOT / entry["path"])
        premises = entry["premise_structures"]
        for name in entry["declarations"]:
            header, context = signatures.get(name, ("", ""))
            if not any(pattern.search(s) for s in (name, header, context, entry["title"],
                                                   entry["id"])):
                continue
            classes = sorted(set(typeclasses(context + " " + header)))
            if not matches_name(args.typeclass, classes):
                continue
            if args.premise and not matches_name(args.premise, premises):
                if args.premise.rsplit(".", 1)[-1].casefold() not in premise_names:
                    continue
                if not matches_name(args.premise, re.findall(r"[\w.']+", header + " " + context)):
                    continue
            yield {"name": name, "signature": header, "section_binders": context,
                   "domain": entry["domain"], "id": entry["id"], "title": entry["title"],
                   "import_module": entry["import_module"], "path": entry["path"],
                   "classes": classes, "premise_structures": premises}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--query", default="", help="name, signature, entry title or ID")
    parser.add_argument("--domain", help="catalog domain, e.g. Kinetics")
    parser.add_argument("--class", dest="typeclass", help="typeclass binder, e.g. EquationOfState")
    parser.add_argument("--premise", help="catalog premise structure or signature identifier")
    parser.add_argument("--regex", action="store_true", help="interpret --query as a regex")
    parser.add_argument("--json", action="store_true", help="print an array of matching theorems")
    parser.add_argument("--limit", type=int, default=20, help="maximum results (default 20)")
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("--limit must be nonnegative")
    try:
        pattern = re.compile(args.query if args.regex else re.escape(args.query), re.IGNORECASE)
    except re.error as exc:
        parser.error(f"invalid --query regex: {exc}")
    index = json.loads((ROOT / "catalog/ai_index.json").read_text(encoding="utf-8"))
    rows = list(islice(search(index["entries"], args, pattern), args.limit))
    if args.json:
        print(json.dumps(rows, ensure_ascii=False, indent=2))
    else:
        for row in rows:
            print(f"{row['name']}  [{row['domain']}]  import {row['import_module']}")
            if row["signature"]:
                print("  " + row["signature"])
            if row["section_binders"]:
                print("  section variables: " + row["section_binders"])


if __name__ == "__main__":
    main()
