# Projected Wilson comparisons · 27 December 2026

Read ProjectedComparisons.md for the two separate laws, exact targets and proofs. In particular (47) is a conditional equivalence. The fixed-rate inequality (59) is unpaid. The upstream source declarations are linked there. No change to the import list or any live Lean build is needed.

## Reproduce the checks

From this folder use Python 3.10 or later. For the second command use Lean 4.35.0 with a matching built Mathlib and absolute paths in LEAN_PATH. LEAN may specify the path to lean.

```sh
python3 CheckComparisons.py
python3 AuditLean.py
```

Checks.txt and LeanChecks.txt record the outputs. The first script enumerates 192 paths for every parent and direction on coarse sides two and three with periodic wraps. At the high seam it tests all six pairs among the four singleton-or-empty offsets for every direction on noncommuting quaternion fields, including producing means from one finer torus. It checks the pair change, log bound, density formula and a changed weight. The six-staple spherical normalizer check compares direct polar quadrature with the series, including a doubled-argument control. The script separately enumerates crossing faces and the compatible forest at three radii. The exponents and rate comparisons use rational arithmetic. Floating-point checks are diagnostics. They do not establish the probability statements.

The Lean file formalizes finite implications and counts only. The audit builds the file in a disposable directory at one thread, checks its eight axiom reports, imports the object in a separate file and checks the reports again. It rejects positive-file warnings, unexpected axioms and missing failures in the proof regions of eight changed conclusions. For the controls it uses one combined altered source. The displayed axiom sets are subsets of propext, Classical.choice and Quot.sound.

The changes are false in general. Take u=1 for strict dot decrease. Take all parameters one at equality for the circle loss. Take k=c=1 and p=1/2 for the strict floor. For the weighted prefix take w from 1 to 1/2, T from -1 to 1 and m from -1 to 3. For the binary identity take nonzero l with r different from p and nonzero weight and rate. For the envelope take T=0, b=1/2, A=1 and two steps at equality. The count controls remove a constant and change the leading coefficient.

The Lean module imports Mathlib only. No III root was compiled, edited, or certified here. In particular the earlier probes and negative controls for 2883 and 2892 are independent obligations. The patch in the surrounding archive adds just this documentation directory in III. From the repository root, use git apply --check ProjectedComparisons.patch before applying it. Both check scripts run from the added folder.
