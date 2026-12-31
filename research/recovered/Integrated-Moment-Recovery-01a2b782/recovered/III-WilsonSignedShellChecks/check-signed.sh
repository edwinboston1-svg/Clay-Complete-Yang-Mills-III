#!/usr/bin/env bash
set -euo pipefail
D="${LEAN_CACHE_ROOT:?provide a directory containing lean-4.35.0-linux and ml/.lake}"
BIN="$D/lean-4.35.0-linux/bin/lean"
MATH="$D/ml/.lake"
DEST="$PWD/work/ring-check"
mkdir -p "$DEST/Aperanton"
export LEAN_PATH="$DEST:$MATH/build/lib/lean"
for lib in "$MATH"/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$lib"; done
ROOT="$PWD/III/LEAN/aperanton"
MODULE=Aperanton/WilsonSignedShellResponse4D
"$BIN" --version
rm -f "$DEST/$MODULE.olean"
P="$ROOT/Probes/WilsonSignedShellResponse4D/Axioms_WilsonSignedShellResponse4D"
"$BIN" -j2 -DautoImplicit=false -DwarningAsError=true -R "$ROOT" -o "$DEST/$MODULE.olean" "$ROOT/$MODULE.lean"
"$BIN" -j2 -DautoImplicit=false -DwarningAsError=true -R "$ROOT" "$P.lean" | tee work/ring-probe.out
cmp work/ring-probe.out "$P.out"
test "$(grep -c 'depends on axioms' work/ring-probe.out)" = 5
sed 's/(∫ x, f x ∂μ) + Complex.I/(∫ x, f x ∂μ) - Complex.I/' "$ROOT/$MODULE.lean" > work/false-sign.lean
sed 's/= (∫ x, φ (X 0 x) ∂μ) +/= 0 +/' "$ROOT/$MODULE.lean" > work/false-seam.lean
for c in false-sign false-seam; do
  if cmp -s "$ROOT/$MODULE.lean" work/$c.lean; then exit 8; fi
  if "$BIN" -j2 -DautoImplicit=false -DwarningAsError=true work/$c.lean >work/$c.out 2>&1; then exit 9; fi
  grep -m1 'error: unsolved goals' work/$c.out
done
OTHER=Aperanton/WilsonProjectedHeadTuple4D
Q="$ROOT/Probes/WilsonProjectedHeadTuple4D/Axioms_WilsonProjectedHeadTuple4D"
rm -f "$DEST/$OTHER.olean"
"$BIN" -j2 -DautoImplicit=false -DwarningAsError=true -R "$ROOT" -o "$DEST/$OTHER.olean" "$ROOT/$OTHER.lean"
"$BIN" -j2 -DautoImplicit=false -DwarningAsError=true -R "$ROOT" "$Q.lean" >work/ring-other.out
cmp work/ring-other.out "$Q.out"
tail -2 "$ROOT/Aperanton.lean" >work/ring-imports.lean
"$BIN" -j2 -DautoImplicit=false -DwarningAsError=true work/ring-imports.lean
echo 'Verified both modules, probes and joint import in isolation'
python3 work/ring-geometry.py >work/geometry-replay.out
cmp work/ring-geometry.out work/geometry-replay.out
echo 'Shell graph checks passed'
