# III · Wilson predictions in a free interior

The mathematical paper is WilsonFreeInterior.md. It continues the normalized signed price (126) in Exterior and Prediction and the two inputs in Prediction and Corridors. See §9.1 for the surviving exterior projection and the common-event entropy inequality, and §10 for scale dependence. The fixed positive rate and the physical recursion remain open.

This is an isolated review bundle. The patch adds only the files in this directory under DOCS/WilsonVolume20261227/FreeInterior. It does not modify the ledger, the guards, the queue or other proofs. The root of the archive also contains the patch, its application log and a SHA-256 manifest.

## Reproduction

Use Python 3 in this directory. The Lean run needs Lean 4.35.0 and matching built Mathlib dependencies. Set LEAN and LEAN_PATH to the binary and library directories if they do not already resolve. The runner uses a private temporary folder with one Lean worker. The Python checks use NumPy, SciPy and SymPy.

```
python -B AuditLean.py
python -B CheckInterior.py
python -B CheckPrediction.py
python -B AuditFold.py
python -B VerifyMirror.py
python -B VerifyResponse.py
```

The corresponding logs are Lean.txt, Interior.txt, Prediction.txt, Fold.txt, Mirror.txt and Certificate.txt. The last four scripts were copied from the earlier review bundle and replayed. VerifyResponse uses floating point to propose a stencil and integer checks for acceptance. The Fourier and quadrature outputs in Interior.txt are numerical cross-checks. They do not verify asymptotic correlations or the mathematical proof.

WilsonFreeInterior4D.lean has 17 isolated declarations. The checks include the pressure split, shell absorption, deletion and normalization algebra, the crossing count, the bound on a tested Rayleigh quotient, the signed finite-sum price and Bayes normalization. AuditLean requires every reported axiom list to be contained in the usual propext, Classical.choice and Quot.sound list, both directly and on reimport. It then builds one deliberately altered file and requires a diagnostic in each affected theorem. Rejection is a negative control on those proofs. No physical posterior, Hodge estimate, all-level exchange or mass gap was verified by Lean here.
