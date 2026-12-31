# The common exterior test and the Wilson record law

The Markdown paper and this isolated replay are proposed additions under DOCS/WilsonVolume20261227/ExteriorAndPrediction. The accompanying patch has no overlap with the earlier proposed documents. It does not touch the import list, build configuration or shared Lean modules. The alternative to the patch is the matching bridge directory in the archive.

## Replay

Use Python 3.12 with NumPy, SciPy and SymPy. From this directory run sequentially

    python -B CheckExterior.py
    python -B AuditFold.py
    python -B AuditGeometry.py
    python -B VerifyMirror.py
    python -B VerifyResponse.py

The first script checks scalar constants, the oriented finite heat sums by integer walk convolution, the given box sizes, and noncommuting SU(2) relative gauges at three small embedded box sizes. The latter checks are numerical diagnostics at seventeen instants per path. They do not establish a uniform theorem. The other four scripts are the earlier geometry and mirror replay, rerun here with byte-identical output. The last one needs several GiB of memory. It proposes arrays in floating point and checks the nine stencil bounds with integers. Different proposals may change the printed numerators. Compare with Exterior.txt, Fold.txt, Geometry.txt, Mirror.txt and Certificate.txt.

For the isolated Lean 4.35.0 checks set LEAN to the executable path and LEAN_PATH to the matching built Mathlib and dependency library paths, or use an equivalent prepared Lake environment. Then run

    python -B AuditLean.py

The script compiles to a temporary directory, checks direct axiom probes, imports that compiled module into a separate client and checks the probes again. It verifies that each of eleven intentionally altered goals rejects the submitted proof. Failure on altered goals is a regression check only. The script does not prove independence. The finite common-event theorem assumes the directional inequalities. Existence of the optimizing measure, Wilson disintegrations, analytic estimates, the angular testing argument, and the level recursion are outside the isolated Lean module. No claim is made about a complete III build.

The source files accessed are pinned in the paper. SourceHashes.txt records the full blobs compared where downloaded in full, and the two import snapshots. The later scalar cube result is not a two-head estimate. This package does not include or modify the shared source tree.

To check the archive use sha256sum -c SHA256SUMS at its root. PatchAudit.txt records staging in a private Git index, the guard checks and a separate application and byte comparison. The patch consists only of new files.
