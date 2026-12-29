#!/usr/bin/env python3
"""Report and enforce the public declaration API baseline."""
import argparse, gzip, hashlib, json, re
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / "catalog/api_baseline.json.gz"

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
    if not BASELINE.exists(): return {"version": "v0.34.0", "declarations": {}}
    return json.loads(gzip.open(BASELINE, "rt", encoding="utf-8").read())

def write_baseline(data):
    BASELINE.parent.mkdir(exist_ok=True)
    with gzip.open(BASELINE, "wt", encoding="utf-8", compresslevel=9) as f:
        json.dump(data, f, ensure_ascii=False, sort_keys=True, separators=(",", ":"))

def main():
    p=argparse.ArgumentParser(); p.add_argument("--mode", choices=("report","semver-minor"), default="report"); p.add_argument("--update-baseline", action="store_true"); a=p.parse_args()
    current=rows()
    if a.update_baseline:
        write_baseline({"version":"v0.34.0","declarations":current}); print(f"baseline updated: {len(current)}"); return 0
    old=read_baseline().get("declarations", {})
    removed=sorted(set(old)-set(current)); changed=sorted(k for k in set(old)&set(current) if old[k]!=current[k]); added=sorted(set(current)-set(old))
    print(json.dumps({"baseline":len(old),"current":len(current),"removed":removed,"changed":changed,"added":added}, indent=2))
    if a.mode == "semver-minor" and (removed or changed): return 1
    return 0
if __name__ == "__main__": raise SystemExit(main())
