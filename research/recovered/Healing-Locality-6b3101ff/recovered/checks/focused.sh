#!/usr/bin/env bash
# Lean 4.35.0 and matching Mathlib oleans must be on PATH and LEAN_PATH.
set -euo pipefail
repo=$(realpath "${1:?pass path to the reviewed III checkout}")
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
python3 "$here/extract.py" "$repo"
cp "$here"/../LEAN/aperanton/Aperanton/*.lean Aperanton/
cp "$here"/Axioms.lean .
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
for p in Aperanton/RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D Aperanton/IndependentMarksAndConditionalComparison Aperanton/LocalRepairsAndExteriorMarginals4D; do
  echo "checking $p"
  lean -o "$p.olean" "$p.lean"
done
lean Axioms.lean
