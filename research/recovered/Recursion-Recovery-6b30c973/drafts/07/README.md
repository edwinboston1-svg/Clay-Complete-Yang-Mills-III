# Wilson mirror and signed score checks

The paper is WilsonMirrorAndScores.md. The added files install under DOCS/WilsonVolume20261227/MirrorAndScores in III. They make no changes to the import ledger, build files, or existing modules. The attached patch and directory provide the same files. The isolated Lean module is deliberately outside the Lake import graph.

The paper checks the initial III snapshot 1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743 and the later recursion note at 70fceda8413fee177605e918e044fd03e701b9bb. For the schedule, both choices of start, and the common deletion quantifier, see §§4–8. Section 10 treats the later Theorem B separately.

### Reproduction

The tested environment used Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0 and Lean 4.35.0. Run in this directory, preferably sequentially. Allow several GiB of memory for the first program.

    python -B VerifyResponse.py
    python -B AuditGeometry.py
    python -B VerifyMirror.py
    python -B AuditFold.py

The first two are included from the threshold calculations to make this replay independent of any previous download. They check the actual signed paths, their linear lifts and the integer replay of the nine proposed inequalities. Floating point proposes the dual vectors. Acceptance of the stencil inequalities uses integer arithmetic. Slight changes in a floating proposal can change printed integers on another machine. The third program independently solves two Fourier tests on that stencil over Gaussian rational numbers. It verifies full, unrestricted stationarity after the block tree reduction, then the response as a rational function of sharpness. Its last calculation checks core saturation and the actual wire multiplicities. The fourth checks diagonal seams by free word reduction. See Certificate.txt, Geometry.txt, Mirror.txt and Fold.txt.

For the Lean audit use LEAN set to the Lean executable and LEAN_PATH set to compiled Mathlib and dependency libraries, or an equivalent Lake environment with lean on PATH.

    python -B AuditLean.py

Lean.txt gives the observed reimported axiom report and intentional failure checks. The audit uses a temporary build directory, checks both direct and reimported reports and tests twelve changed goals in a separate file. Rejection checks the submitted proofs against the changes. It does not prove independence. The audit does not build III.

PatchAudit.txt at archive root reports isolated staged guards and fresh-tree application. SHA256SUMS covers each included file other than the manifest. Run sha256sum -c SHA256SUMS at the archive root.
