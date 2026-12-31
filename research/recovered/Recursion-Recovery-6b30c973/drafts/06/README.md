# Reproducing the fixed-threshold checks

This is an additive companion for edwinboston1-svg/III at 1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743. It leaves the shared module imports, build tree and worktree unchanged. The standalone file under DOCS is intentionally outside the Lake root.

The paper is FixedThreshold.md. The integer certificate runs with Python 3.12, NumPy 2.3.5 and SciPy 1.17.0 in the tested environment. Allow several GiB of free RAM for the Fourier proposal and replay. Run these separately from the included directory.

    python -B VerifyResponse.py
    python -B AuditGeometry.py

Certificate.txt and Geometry.txt contain the observed results. The proposal uses floating point and need not round identically on different platforms. All accepted inequalities are checked on the resulting integer arrays. The geometry audit checks the walk counts independently of the stencil construction and performs small grid checks in addition to the counting proof.

With Lean 4.35.0, set LEAN to the Lean executable and LEAN_PATH to the compiled Mathlib and dependency search paths, or run the following Python command in a matching Lake environment with lean on PATH.

    python -B AuditLean.py

The script uses a temporary module directory and one Lean thread. Lean.txt records the reimported axiom output and error locations for intentionally altered statements. Negative controls check that the supplied proofs fail for the altered goals. They are not mathematical independence proofs. No Wilson estimate has been added as an axiom.

The accompanying patch installs these same files under DOCS/WilsonVolume20261227/FixedThreshold. The patch and the raw files are two formats of the same work. Use one format. The patch has no deletions or changes to existing paths.
