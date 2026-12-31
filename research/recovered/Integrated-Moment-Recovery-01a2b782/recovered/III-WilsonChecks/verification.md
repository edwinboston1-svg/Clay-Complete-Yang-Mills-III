# Local verification for the III Wilson calculation

Source snapshot [5a71b633](https://github.com/edwinboston1-svg/III/commit/5a71b6337304359cf8847c13491aab4b11eaa033) with the original import file at Git blob 304444803dbc0091c5af6d8208565789972279be. The supplied patch is relative to that snapshot and preserves its 2913 imports. Six paths change. It was prepared in a sparse local source tree from the GitHub connector with a disposable index. No remote operations that change the repository were performed.

## Scope

Lean 4.35.0 elaborated the new module from source with autoImplicit disabled, warnings as errors, an isolated output directory and a pre-existing local Mathlib cache. The probe imported that compiled module. The ten printed axiom sets use only propext, Classical.choice and Quot.sound. The negative cases respectively omit the contact-size condition, reverse the sign in the paired shift and reverse the sign of the second scalar contact. All were rejected. The last two controls are constructed from the checked source by one substitution each in check.sh. The archive includes the exact rejection logs. Two additional negative propositions are proved in the probe.

This was a focused check. It does not compile the full Aperanton import file or rebuild any Wilson source theorem. The local source snapshot was incomplete. The estimates and exact identities involving the lattice, including the hypotheses of the weighted_cell theorem, require the accompanying mathematical proofs.

## Reproduction

Unpack and run check.sh in the extracted directory with LEAN_CACHE_ROOT set to the parent of lean-4.35.0-linux and ml, containing the Lean executable and an already built Mathlib project respectively. The LEAN_BIN and MATHLIB_LAKE environment variables can override these paths with LEAN_CACHE_ROOT set to a working directory. The script uses two Lean workers and a private output directory. It also runs the deterministic rational checks in work/evidence.py, which can be run separately with Python 3. The finite checks are algebra and indexing checks, with no inference about the Wilson distribution from samples.

The new module, probes, manuscripts and original and appended import files are included. The original ledger is work/newbase. See work/final-build.out, work/finite-checks.out and work/patch.out for the recorded checks. The script does not re-run the repository's Git guards. Those ran on the sparse disposable index, with forward and reverse patch checks and comparison of the resulting trees. When using a later import ledger keep all concurrent imports and add the single new import once.
