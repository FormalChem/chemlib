#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Accept an existing Lean environment for single-file checks against a built library.
if [[ -z "${LEAN_PATH:-}" ]]; then
    LEAN_PATH="$(lake env printenv LEAN_PATH)"
    export LEAN_PATH
fi
python3 -B - <<'PY'
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, "scripts")
from check_repo import source_policy

suite = Path("ChemlibTest")
barrel = suite / "All.lean"
files = sorted(set(suite.glob("*.lean")) - {barrel, suite / "Main.lean"})
if not files:
    sys.exit("No test modules found in ChemlibTest/")
imports = barrel.read_text(encoding="utf-8").splitlines()
for path in files:
    if f"public import ChemlibTest.{path.stem}" not in imports:
        sys.exit(f"Missing import for {path} in {barrel}")

# Make the barrel resolve only freshly compiled test modules.
with tempfile.TemporaryDirectory() as out:
    (Path(out) / suite).mkdir()
    os.environ["LEAN_PATH"] = out + os.pathsep + os.environ["LEAN_PATH"]
    for path in [*files, barrel]:
        print(f"Checking {path}", flush=True)
        source_policy(path, path.read_text(encoding="utf-8"))
        subprocess.run(["lean", "-j", "1", "-DwarningAsError=true", "-DautoImplicit=false",
                        "-DrelaxedAutoImplicit=false", "-o", Path(out) / path.with_suffix(".olean"),
                        path], check=True)
PY
