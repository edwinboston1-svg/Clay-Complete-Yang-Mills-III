#!/usr/bin/env bash
# Run from III/LEAN/aperanton using Git for Windows bash.
set -eo pipefail
export LC_ALL=C
export PATH="$HOME/.elan/bin:$PATH"
dir="$(cd "$(dirname "$0")" && pwd)"
test -f lakefile.toml && test -r ../../STDLIB/scripts/lib/leanslot.sh || exit 9
. ../../STDLIB/scripts/lib/leanslot.sh
export ELAN_TOOLCHAIN="$(tr -d '\r\n' <lean-toolchain)"
trap 'ls_release' EXIT
ls_acquire "III-ordered-annulus-$$" || { rc=$?; printf 'ACQUIRE_RC=%d\n' "$rc"; exit "$rc"; }
lake env lean -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3 \
  -DrelaxedAutoImplicit=false "$(cygpath -m "$dir/OrderedWilsonAnnulusCalibration4D.lean")" || {
  rc=$?; printf 'LEAN_RC=%d\n' "$rc"; exit "$rc"
}
echo LEAN_RC=0
