#!/usr/bin/env python3
"""Report and enforce the public declaration API baseline."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import sys
import tomllib

from kernel import deterministic_gzip

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / "catalog/api_baseline.json.gz"


def current_version():
    """Read the package version used by the current checkout."""
    data = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    return "v" + str(data["version"]).lstrip("v")


def read_index():
    with gzip.open(ROOT / "catalog/type_index.json.gz", "rt", encoding="utf-8") as stream:
        index = json.load(stream)
    decls = index["declarations"]
    if not decls or len(decls) != index["declaration_count"]:
        raise ValueError("incomplete type index")
    return decls


def public_declaration(row):
    """Use the same public surface for types and simp, excluding compiler-generated rules."""
    suffixes = (".mk", ".inj", ".injEq", ".sizeOf_spec", ".casesOn", ".rec", ".recOn",
                ".noConfusion", ".noConfusionType", ".below", ".brecOn", ".eq_1")
    name = row["name"]
    return (row["kind"] not in {"ctor", "recursor"} and not name.endswith(suffixes)
            and "._proof_" not in name)


def rows(decls):
    out = {}
    for row in decls:
        if not public_declaration(row):
            continue
        name = row["name"]
        if not isinstance(row.get("type"), str) or not row["type"]:
            raise ValueError(f"missing normalized type for {name}")
        out[name] = {k: row[k] for k in ("module", "kind", "hyps", "concl_head", "concl_consts")}
        out[name]["type_sha256"] = hashlib.sha256(row["type"].encode()).hexdigest()
    return out


def global_simp_declarations(decls):
    """Fully qualified names in Lean's imported global simp set, regardless of source line."""
    if any(type(row.get("global_simp")) is not bool for row in decls):
        raise ValueError("missing global simp metadata in type index")
    return sorted({row["name"] for row in decls if row["global_simp"] and public_declaration(row)})


def read_baseline():
    with gzip.open(BASELINE, "rt", encoding="utf-8") as stream:
        return json.load(stream)


def write_baseline(data):
    BASELINE.parent.mkdir(exist_ok=True)
    payload = json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    BASELINE.write_bytes(deterministic_gzip(payload.encode()))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("report", "semver-minor"), default="report")
    parser.add_argument("--version", default=current_version(), help="version to report or write")
    parser.add_argument("--update-baseline", action="store_true")
    parser.add_argument("--simp-list", action="store_true", help="list global simp declaration names")
    args = parser.parse_args(argv)
    strict = args.mode == "semver-minor"
    if strict and args.update_baseline:
        print("cannot update the API baseline during a compatibility check", file=sys.stderr)
        return 1
    decls = read_index()
    current = rows(decls)
    simp = global_simp_declarations(decls)
    if args.update_baseline:
        write_baseline({"version": args.version, "declarations": current,
                        "global_simp_declarations": simp})
        print(f"baseline updated: {args.version}, {len(current)} declarations, {len(simp)} global simp")
        return 0

    if not BASELINE.is_file():
        if strict:
            print(f"missing API baseline: {BASELINE.name}", file=sys.stderr)
            return 1
        baseline = {}
    else:
        baseline = read_baseline()
    old = baseline.get("declarations", {})
    old_simp = baseline.get("global_simp_declarations")
    if strict and (not isinstance(old_simp, list) or not all(isinstance(s, str) for s in old_simp)):
        print("missing or invalid global_simp_declarations in API baseline", file=sys.stderr)
        return 1
    if strict and (not isinstance(old, dict) or not old):
        print("missing or empty declarations in API baseline", file=sys.stderr)
        return 1
    removed = sorted(old.keys() - current.keys())
    changed = sorted(k for k in old.keys() & current.keys() if old[k] != current[k])
    added = sorted(current.keys() - old.keys())
    simp_removed = sorted(set(old_simp or []) - set(simp))
    simp_added = sorted(set(simp) - set(old_simp or []))
    report = {"baseline": len(old), "current": len(current), "removed": removed,
              "changed": changed, "added": added, "global_simp_count": len(simp),
              "simp_removed": simp_removed, "simp_added": simp_added, "version": args.version}
    if args.simp_list:
        report["global_simp_declarations"] = simp
    print(json.dumps(report, indent=2))
    return int(strict and bool(removed or changed or simp_removed))


if __name__ == "__main__":
    raise SystemExit(main())
