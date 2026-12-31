export LC_ALL=C
cd "/c/Users/Edwin Boston/OneDrive/Desktop/III" || exit 9
git ls-files DOCS/ | grep -iE '(TWINS|DIOSKOUROI|OMOSEMON|SIGN.*LOOP|DISJOINT|CORRELATION|MASS.*AUDIT|HANDOFF|2026[-_]12[-_]27|SAME.SIGN|20261227|DEPENDENC)' | tail -95
git ls-files | grep -iE '(faa749|6b30d11d|6b30.d11d|434038|2915_|2916_)' | head -35
grep -nEi '(reserved|clayYangMillsStatement4D_holds)' STDLIB/scripts/clay_complete_ym_gate.sh LEAN/aperanton/Aperanton/ClayCompleteJaffeWittenTarget4D.lean | head -22
grep -nEi 'pencil|disjoint.*loop|covariance|DIOSKOUROI|OMOSEMON' DOCS/III-SYMPAN-THE-UNIVERSE.md | cut -c1-200 | head -24
sed -n '653,735p;827,1072p' DOCS/III-THE-BREAKTHROUGHS.md | grep -Ei 'mass gap|Wilson|pencil|sign|DIOSKOUROI' | cut -c1-185 | head -28
git log -12 --format='%h %ai %<(112,trunc)%s' -- LEAN/aperanton/Aperanton.lean
