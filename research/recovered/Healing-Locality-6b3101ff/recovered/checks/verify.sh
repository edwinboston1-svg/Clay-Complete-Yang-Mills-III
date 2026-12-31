#!/usr/bin/env bash
# Run from any directory with a patched III checkout as argument 1.
set -euo pipefail
repo=$(realpath "${1:?pass path to III checkout}")
here=$(cd "$(dirname "$0")" && pwd)
cd "$repo/LEAN/aperanton"
lake build Aperanton.IndependentMarksAndConditionalComparison Aperanton.LocalRepairsAndExteriorMarginals4D
lake env lean "$here/Axioms.lean"
python3 "$here/audit.py"
