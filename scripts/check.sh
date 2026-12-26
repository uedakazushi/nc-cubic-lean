#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "${BASH_SOURCE[0]}")/env.sh"
cd "$NC_CUBIC_ROOT"
case "$#" in
  0)
    python3 scripts/project_check.py
    python3 scripts/dependency_info.py check
    lake build NcCubic
    lake env lean scripts/Audit.lean
    python3 scripts/project_check.py --lean-check
    echo 'Current library checked. Use --complete to check all classical results.'
    exit 0 ;;
  1)
    case "$1" in
      --normal-form|--complete|--classical-check) exec python3 scripts/project_check.py "$1" ;;
    esac ;;
esac
echo 'Usage: bash scripts/check.sh [--normal-form|--classical-check|--complete]' >&2
exit 2
