#!/bin/sh
# ΔΙΟΣΚΟΥΡΟΙ verify.sh -- the twins for export, verified from their face lists alone by a stranger's hand.
# POSIX sh and GNU awk with -M (arbitrary precision; GMP/MPFR).  No III, no git, no float, no network.
# Run from any copy of this directory:   sh verify.sh        exit 0 = every claim reproduced, else the first line that says why.
set -u
D=$(cd "$(dirname "$0")" && pwd)
command -v gawk >/dev/null 2>&1 || { echo "DIOSKOUROI REFUSED: gawk is required (GNU awk built with -M, GMP/MPFR)"; exit 3; }
gawk -M 'BEGIN { x = 2; x = x ^ 70; if (x != 1180591620717411303424) exit 1 }' 2>/dev/null || { echo "DIOSKOUROI REFUSED: this gawk has no exact -M arithmetic"; exit 3; }
for f in twin_a.faces twin_b.faces expected.txt dioskouroi.awk; do
  [ -f "$D/$f" ] || { echo "DIOSKOUROI REFUSED: $f is absent from $D"; exit 2; }
done
gawk -M -v FA="$D/twin_a.faces" -v FB="$D/twin_b.faces" -v EXP="$D/expected.txt" -f "$D/dioskouroi.awk"
