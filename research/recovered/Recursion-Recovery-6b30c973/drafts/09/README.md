# III Wilson prediction and corridors

The paper continues the local tangent test (126). It gives two fixed-rate criteria, an obstruction to certain geometric inferences, and a shrinking-rate estimate. The physical fixed-rate bound remains open. Section 6.5 checks the more recent conditional exchange proposal and the extension using 2927.

This is an isolated review bundle. The proposed patch adds files only under DOCS/WilsonVolume20261227/PredictionAndCorridors. It does not edit the import ledger, its guards, registered proofs or a build queue.

## Standalone replay

Use the included sources from this folder. The Lean check expects Lean 4.35.0 and a compatible already-built Mathlib. Set LEAN to the executable and LEAN_PATH to the dependency library directories, or use an environment where they resolve automatically. The running directory of Lean is a new temporary directory, the number of workers is one, and a client reimports the temporary compiled module. The runner checks both axiom reports and a file with twelve altered conclusions, requiring an error in each affected declaration. The controls test rejection of the alterations. They are not separate formal proofs of the negations.

Run these commands in order with Python 3. The two older stencil checks additionally need NumPy, SciPy and SymPy.

```
python -B AuditLean.py
python -B CheckPrediction.py
python -B AuditFold.py
python -B VerifyResponse.py
python -B VerifyMirror.py
```

The corresponding recorded outputs are Lean.txt, Prediction.txt, Fold.txt, Certificate.txt and Mirror.txt. The last three programs were carried forward and rerun. Floating proposals in the response script are checked by integer arithmetic. The Python tests check scalar constants, multiplicities, finite geometries and necessary algebra. The conditional laws, minimax, probability bounds, rate transfer, repair comparison and physical hypotheses are discussed in the paper. The sample calculations do not evaluate the full Wilson integral.

SourceHashes.txt identifies inspected source snapshots and the preceding local papers. The last check used III at 3c12c98f81f30c612fba99abf971abf8e3eaceb9. No compilation of that repository or its registered probes is represented by this check.
