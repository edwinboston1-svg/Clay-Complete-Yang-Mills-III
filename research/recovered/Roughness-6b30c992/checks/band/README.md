# Signed Wilson band checks

These are standalone checks for sections 3–4 and Appendix A of the accompanying paper. They do not build III. Use Lean 4.35.0 with compatible Mathlib objects already on LEAN_PATH. The imported Bochner set-integral object is identified by its local hash in toolchain.log. The local installation did not expose a Mathlib Git revision.

From a fresh copy of this directory with that environment loaded, run

```sh
bash check.sh
```

The script builds into a new temporary directory. It prints all eleven axiom reports and runs the deterministic finite checks with Python 3 and NumPy. The original run used NumPy 2.3.5. The included audit.log contains the Lean report. The original build.log is empty because no diagnostics were emitted. The logs in this archive are records of a run, not inputs to the proof.

The Lean file proves three integral estimates, integrability and seven bounds for sign-changing factors and products. The signed moment identity, a bound on the inner interval, and the analytic envelope hypotheses are inputs. The Wilson measure, strip and ring arguments, spectral localization and greedy interval selection are paper proofs. Numeric checks exercise finite quaternion identities, filter bounds, polynomial interpolation, scale arithmetic and mask quadrature. They do not estimate a Wilson expectation or verify the target budget.
