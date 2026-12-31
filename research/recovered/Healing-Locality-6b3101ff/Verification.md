# Verification of the recovered proof and continuation

## Evidence

The original and continuation runs are distinct. The archived upstream extract served the original focused check only. The project build here used the real project imports. The original proof, original patch and original check archive remain unchanged under `original/`.

| Check | Result |
|---|---|
| Original downloads | ZIP CRC passed. The two separate downloads agree with the archive. Eight upstream file digests in the extractor agree with the project. |
| Original Lean modules | Both recovered files matched their archived copies byte for byte. The targeted Lake build completed successfully with 10,373 jobs, including reused jobs. The 11 original axiom queries passed against those modules. |
| Two additional Lean modules | Both compiled individually with `lake env lean` to separate project object files. Their combined preliminary run initially failed on six rewrite expressions. Explicit function arguments and beta reduction fixed them. The final import of the tower succeeded. |
| [All theorem probes](CheckAll.lean) | The [58 axiom reports](axioms-final.log) match the 58 distinct requested names. Every reported set is a subset of `propext`, `Classical.choice`, `Quot.sound`. No added axioms, placeholders or native decision procedures were used. |
| [Radius control](NegativeControl.lean) | [Lean output](NegativeControl.out) accepts the first example at d = 258 and rejects only the forged second assertion at d = 257 as false. This probe deliberately has a nonzero exit status. |
| [Exact controls](controls.py) | [Output](controls.out) covers the original arithmetic, shared marks, an independent finite quaternion model of the rim effect, a three-integration ratio check and the radii. These finite examples cannot certify the continuous SU(2) example. |
| Combined patch | Replayed using `git apply --whitespace=error` on the relevant files at the original baseline. The two documentation files and four Lean files matched their intended bytes. The ZIP is CRC-checked and includes a SHA-256 manifest. |

The [build record](BuildReport.txt) identifies the digests, commands and moving HEAD. Both locks were held through the build and released after the successful final check. The recovered files emit whitespace warnings. The new files emit unused section-variable warnings and one deprecated simp-lemma warning. There was no whole-library rebuild and no change to aggregate imports. No root was assigned. No commit or push was made.

## What the new Lean proof gives

The 384-term corner average has `AverageLaws` and read radius 3. Its normalized factor, after the isolated repair mixture, gives a field kernel with the required pinned identities. `healed_of_supported` gives the conclusion of H from its supported histories and stated deterministic budgets. `rough_vanishes` excludes the exact indicator at the healed site. The actual repaired kernel satisfies `LocalStep`. The theorem `separated_history` handles the fixed exterior and intervening fields, and `rough_corner_comparison` gives the literal supremum bound for all positive depths. Its right side still needs a small physical estimate. The area and noise bounds cannot be inferred from support alone.

## Reproduction

Use the repository’s shared Lean slot and its pinned toolchain. In an unpatched checkout at `a80cc304ac2e77608b411aab11e5dc38f9b56d63`, apply [the combined patch](Healing-Locality-continuation.patch) once from the root. It already contains the original changes. In the current workspace the changes are present. Keep any subsequent edits to the recursion page. Never install the upstream extract from the historical archive over the real source.

From `LEAN/aperanton`, `lake build Aperanton.BufferedRepairTower4D` is the transitive target for future rebuilds. Then run `lake env lean` on [CheckAll.lean](CheckAll.lean) and, separately, on [NegativeControl.lean](NegativeControl.lean). The exact commands that ran here are in the build record. To replay the finite checks, run the supplied `controls.py` from the same project directory with its sibling `original/` directory in place.
