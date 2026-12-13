#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH" PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/.."
exec python3 -B scripts/check_repo.py --verify-only "$@"
