#!/usr/bin/env python3
"""Export the proved catalog with active semantic reviews and local premise structures."""
import argparse
import json
import os
from pathlib import Path
import re

import audit
import check_repo

ROOT = Path(__file__).resolve().parents[1]
from docs_build import Structures
from kernel import require


def build_index():
    entries, groups = check_repo.catalog()
    metadata = check_repo.check_semantic_metadata(entries)
    reviews = audit.records(audit.load_ledger_text(ROOT))
    structures = Structures().rows
    by_file = {}
    for row in structures:
        by_file.setdefault(Path(row["file"]), set()).add(row["fqn"])
    items = []
    for key, entry in entries.items():
        path = Path(entry["path"])
        modules = entry["verified_declarations"]
        declarations = [name for group in modules for name in group["declarations"]]
        # A directory entry exposes all its constituent modules through Main.
        module = path / "Main.lean" if path.is_dir() else path
        require(module.is_file(), f"missing import module: {key}")
        premises = sorted(name for file, names in by_file.items() if file.is_relative_to(path)
                          for name in names)
        meta = metadata[key]
        # A previous verdict does not cover an expanded declaration list.
        if meta["record_id"] == "pending":
            verdict, caveats = "pending", meta["caveats_en"]
        else:
            require(key in reviews, f"missing active audit record: {key}")
            review = reviews[key]
            verdict = review["verdict"]
            caveats = check_repo.active_caveats(key, meta, review)
        items.append({
            "id": key,
            "title": entry["title"],
            "domain": entry["domain"],
            "path": entry["path"],
            "canonical_id": entry["canonical_id"],
            "import_module": ".".join(module.with_suffix("").parts),
            "derivation_depth": meta["derivation_depth"],
            "reference": meta["reference"],
            "primary_theorem": meta["primary_theorem"],
            "verdict": verdict,
            "caveats": caveats,
            "premise_structures": premises,
            "declarations": declarations,
        })
    return {"schema_version": 1, "package": "chemlib", "entries_count": len(items),
            "declarations_count": len(groups), "entries": items}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=check_repo.ROOT / "catalog/ai_index.json")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    out = args.out.absolute()
    os.chdir(check_repo.ROOT)
    text = json.dumps(build_index(), ensure_ascii=False, indent=2) + "\n"
    data = text.encode("utf-8")
    require(not check_repo.INTERNAL.search(check_repo.SCIENCE.sub("", text)) and
            not any(re.search(pattern, data) for pattern in check_repo.REDACTIONS.values()),
            "index contains a non-public value")
    if args.check:
        if not out.is_file() or out.read_bytes() != data:
            raise SystemExit(f"[stale] {args.out}")
    else:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)


if __name__ == "__main__":
    main()
