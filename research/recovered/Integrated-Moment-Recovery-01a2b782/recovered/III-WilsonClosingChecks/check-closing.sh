#!/usr/bin/env bash
set -euo pipefail
D="${LEAN_CACHE_ROOT:?provide a directory containing lean-4.35.0-linux and ml/.lake}"
BIN="$D/lean-4.35.0-linux/bin/lean"
MATH="$D/ml/.lake"
DEST="$PWD/work/closing-check"
mkdir -p "$DEST/Aperanton"
export LEAN_PATH="$DEST:$MATH/build/lib/lean"
for lib in "$MATH"/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$lib"; done
ROOT="$PWD/III/LEAN/aperanton"
MODULE=Aperanton/WilsonClosingPlaquetteMoments4D
"$BIN" --version
rm -f "$DEST/$MODULE.olean"
"$BIN" -j2 -DautoImplicit=false -DwarningAsError=true -R "$ROOT" -o "$DEST/$MODULE.olean" "$ROOT/$MODULE.lean"
P="$ROOT/Probes/WilsonClosingPlaquetteMoments4D/Axioms_WilsonClosingPlaquetteMoments4D"
"$BIN" -j2 -DautoImplicit=false -DwarningAsError=true -R "$ROOT" "$P.lean" | tee work/closing-probe.out
test "$(grep -c 'depends on axioms' work/closing-probe.out)" = 7
sed 's/h \* (2\*A)\^n ≤ 1\/2/h * (2*A)^n ≤ 2/' "$ROOT/$MODULE.lean" >work/failed-absorb.lean
sed 's/+ dg \* (fx - f) := by/+ 0 := by/' "$ROOT/$MODULE.lean" >work/failed-joint.lean
for c in failed-absorb failed-joint; do
  if cmp -s "$ROOT/$MODULE.lean" "work/$c.lean"; then exit 1; fi
  if "$BIN" -j2 -DautoImplicit=false -DwarningAsError=true work/$c.lean >work/$c.out 2>&1; then exit 2; fi
  grep -m1 'error:' work/$c.out
done
cmp work/closing-probe.out "$P.out"
for name in WilsonProjectedHeadTuple4D WilsonSignedShellResponse4D; do
  P="$ROOT/Probes/$name/Axioms_$name"
  rm -f "$DEST/Aperanton/$name.olean"
  "$BIN" -j2 -DautoImplicit=false -DwarningAsError=true -R "$ROOT" -o "$DEST/Aperanton/$name.olean" "$ROOT/Aperanton/$name.lean"
  "$BIN" -j2 -DautoImplicit=false -DwarningAsError=true -R "$ROOT" "$P.lean" >"work/closing-$name.out"
  cmp "work/closing-$name.out" "$P.out"
done
tail -3 "$ROOT/Aperanton.lean" >work/closing-imports.lean
"$BIN" -j2 -DautoImplicit=false -DwarningAsError=true work/closing-imports.lean
echo 'Three modules, probes and combined import passed'
python3 work/closing-geometry.py >work/closing-gcheck.out
cmp work/closing-gcheck.out work/closing-geometry.out
echo 'Delayed closure verification passed'
