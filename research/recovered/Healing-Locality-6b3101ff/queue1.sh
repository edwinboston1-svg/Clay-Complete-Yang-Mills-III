#!/usr/bin/env bash
set -eo pipefail
export LC_ALL=C PATH="/c/Users/Edwin Boston/.elan/bin:$PATH" LEAN_NUM_THREADS=1
cd "/c/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton"
W="/c/Users/Edwin Boston/Documents/ChatGPT/Healing-Locality-6b3101ff"
export ELAN_TOOLCHAIN="$(tr -d '\r\n' <lean-toolchain)"
. ../../STDLIB/scripts/lib/leanslot.sh
trap 'ls_release' EXIT
echo "asked $(date -Is)"
lockq_list lean
ls_acquire heal-6b3101ff
[[ $LS_HAVE_NAMED = 1 && $LS_HAVE_DIR = 1 ]] || exit 8
echo "received $(date -Is) $(git rev-parse HEAD)"

run_build() {
  local tag=$1; shift
  echo "running $tag $(date -Is)"
  local err=0
  lake build "$@" >"$W/$tag.log" 2>&1 || err=$?
  echo "finished $tag rc=$err $(date -Is)"
  grep -E 'error:|IndependentMarksAnd|LocalRepairsAnd|HealingLocal|CornerAverageReads|BufferedRepair|completed successfully' "$W/$tag.log" | tail -30 || :
  return "$err"
}
run_build original Aperanton.IndependentMarksAndConditionalComparison Aperanton.LocalRepairsAndExteriorMarginals4D
lake env lean "$W/recovered/checks/Axioms.lean" >"$W/original-axioms.log" 2>&1
echo "original axioms ok $(date -Is)"
if [[ -f "$W/next-ready" ]]; then bash "$W/next.sh"; fi
echo "done $(date -Is)"
