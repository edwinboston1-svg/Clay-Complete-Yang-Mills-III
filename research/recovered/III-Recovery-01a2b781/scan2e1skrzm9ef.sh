export LC_ALL=C
cd "/c/Users/Edwin Boston/OneDrive/Desktop/III" || exit 9
date; git rev-parse HEAD; git log -5 --oneline; . STDLIB/scripts/lib/hypostasis.sh && hps_cert
git ls-files | grep -Ei '(6b30d11d|434038|handoff|2915|2916|sign.?audit|dependenc.*gap|gap.*dependenc)' | grep -iE 'lean|docs/|/ym|434038|handoff' | tail -60
grep -inE 'reserved|theorem|_4D=' STDLIB/scripts/clay_complete_ym_gate.sh | head -18
grep -nE '^#' DOCS/III-THE-BREAKTHROUGHS.md | cut -c1-150 | head -70
git log -4 --oneline -- LEAN/aperanton/Aperanton/{TheThirteenVertexTwins*,TwoVertexDisjoint*}
git status --short -uno -- LEAN/aperanton/
