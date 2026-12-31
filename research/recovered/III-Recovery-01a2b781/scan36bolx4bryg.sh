export LC_ALL=C
cd "/c/Users/Edwin Boston/OneDrive/Desktop/III" || exit 9
dest="/c/Users/Edwin Boston/Documents/ChatGPT/III-Recovery-01a2b781"
git diff-tree --no-commit-id --name-only -r 18723028bf c46b3b85bd > "$dest/2916.paths"
git diff-tree --no-commit-id --name-only -r 18723028bf > "$dest/2915.paths"
cat "$dest"/291[56].paths | sort -u > "$dest/roots.paths"
git archive --format=zip -o "$dest/roots-2915-2916.zip" c46b3b85bd -- $(cat "$dest/roots.paths")
git log --no-walk --format=fuller 18723028bf c46b3b85bd > "$dest/commits.txt"
wc -l "$dest"/*.paths; sha256sum "$dest/roots-2915-2916.zip"
for f in DOCS/MASTER_LEDGER_OF_THE_PROOF_2026-12-27.md DOCS/STATUS_OF_THE_DEPENDENCY_CHAIN_2026-12-26.md DOCS/HANDOFF_2026-12-27_COLD_INTERVAL_AND_SECOND_RUNG_OF_SU2.md; do wc -l "$f"; grep -nE '^#{1,3} ' "$f" | head -30; done
sed -n '492,510p' STDLIB/scripts/clay_complete_ym_gate.sh
tail -43 DOCS/III-OMOSEMON-THE-SAME-SIGN-PREREGISTRATION.md
head -32 DOCS/III-DIOSKOUROI-THE-TWINS-FOR-EXPORT-PREREGISTRATION.md