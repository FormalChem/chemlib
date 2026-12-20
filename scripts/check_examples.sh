#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
shopt -s nullglob
files=(Examples/*.lean)
if (( ${#files[@]} == 0 )); then
    echo "No Lean files found in Examples/" >&2
    exit 1
fi
python3 -B - "${files[@]}" <<'PY'
from pathlib import Path
import sys

sys.path.insert(0, "scripts")
from check_repo import source_policy

for name in sys.argv[1:]:
    path = Path(name)
    source_policy(path, path.read_text(encoding="utf-8"))
PY
for f in "${files[@]}"; do
    lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$f"
done
