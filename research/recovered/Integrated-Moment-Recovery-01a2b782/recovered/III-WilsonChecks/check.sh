#!/usr/bin/env bash
set -euo pipefail
D="${LEAN_CACHE_ROOT:?Set LEAN_CACHE_ROOT to the parent of lean-4.35.0-linux and ml, or set the two paths below}"
BIN="${LEAN_BIN:-$D/lean-4.35.0-linux/bin/lean}"
MATH="${MATHLIB_LAKE:-$D/ml/.lake}"
DEST="$PWD/work/verify-two"
mkdir -p "$DEST/Aperanton"
export LEAN_PATH="$DEST:$MATH/build/lib/lean"
for lib in "$MATH"/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$lib"; done
ROOT="$PWD/III/LEAN/aperanton"
MODULE=Aperanton/WilsonProjectedHeadTuple4D
"$BIN" --version
rm -f "$DEST/$MODULE.olean"
"$BIN" -j2 -DautoImplicit=false -DwarningAsError=true -R "$ROOT" -o "$DEST/$MODULE.olean" "$ROOT/$MODULE.lean"
"$BIN" -j2 -DautoImplicit=false -DwarningAsError=true -R "$ROOT" "$ROOT/Probes/WilsonProjectedHeadTuple4D/Axioms_WilsonProjectedHeadTuple4D.lean" |tee work/axiom-recheck

cmp work/axiom-recheck "$ROOT/Probes/WilsonProjectedHeadTuple4D/Axioms_WilsonProjectedHeadTuple4D.out"
test "$(grep -c 'depends on axioms' work/axiom-recheck)" = 10
sed 's/lower i - upper i/lower i + upper i/' "$ROOT/$MODULE.lean" > work/reject-shift.lean
sed 's/bf x \* k (h x) + bf x/bf x * k (h x) - bf x/' "$ROOT/$MODULE.lean" > work/reject-contact.lean
for ctrl in reject reject-shift reject-contact; do
  if "$BIN" -j2 -DautoImplicit=false -DwarningAsError=true "work/$ctrl.lean" >"work/$ctrl.out" 2>&1; then exit 19; fi
  grep -m1 'error' "work/$ctrl.out"
done
grep -q '⊢ False' work/reject.out
grep -q 'linarith failed' work/reject-shift.out
grep -q 'unsolved goals' work/reject-contact.out
echo 'Module and probe passed, all three controls rejected'

python3 work/evidence.py
