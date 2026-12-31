export LC_ALL=C
cd "/c/Users/Edwin Boston/OneDrive/Desktop/III" || exit 9
set -eo pipefail
export PATH="/c/Users/Edwin Boston/.elan/bin:$PATH"
dir="/c/Users/Edwin Boston/Documents/ChatGPT/III-Recovery-01a2b781"
cd LEAN/aperanton
. ../../STDLIB/scripts/lib/leanslot.sh
export ELAN_TOOLCHAIN="$(tr -d '\r\n' <lean-toolchain)"
exec > "$dir/lean-slot.log" 2>&1
date
export LS_LIMIT=300
trap 'ls_release' EXIT
ls_acquire III-Recovery-01a2b781 || { rc=$?; echo "ACQUIRE_RC=$rc";date;exit $rc; }
echo ACQUIRED
date
lake env lean -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false "$(cygpath -m "$dir/OrderedWilsonAnnulusCalibration4D.lean")" || { rc=$?; echo "LEAN_RC=$rc"; exit $rc; }
echo LEAN_RC=0
date