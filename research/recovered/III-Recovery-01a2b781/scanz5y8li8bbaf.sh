export LC_ALL=C
cd "/c/Users/Edwin Boston/OneDrive/Desktop/III" || exit 9
git grep -in -E 'reserved (five|names|theorem)|five (reserved|names)|clayCompleteFaithfulYangMills4D_nonempty_of_simple' -- 'DOCS/*CLAY*' 'DOCS/*LEDGER*' 'STDLIB/scripts/*clay*' 'LEAN/aperanton/*ClayComplete*' | cut -c1-230 | head -18
grep -nE '^[^[:space:]].*(reserved|nonempty_of_simple|holds)' LEAN/aperanton/Aperanton/ClayCompleteJaffeWittenTarget4D.lean | cut -c1-190 | tail -10
sed -n '15108,15130p' DOCS/III-EVERY-THEOREM-AND-THE-MODEL-THAT-UNIFIES-THEM.md | head -16
git log --format='%h %as %<(82,trunc)%s' -1 -- DOCS/III-AUTOKYKLOS-THE-CLOSED-LOOP-PREREGISTRATION.md
git show -s --format='%h %as %<(91,trunc)%s' 99a6cbe2f4 beb73b709b bda54672b4
