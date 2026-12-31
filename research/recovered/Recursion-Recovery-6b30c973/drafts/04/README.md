# Physical Wilson ladder and signed posterior · 27 December 2026

Read ProjectedWilson.md first. The two integer tables are part of the proof of (2)–(4). The source links are pinned in the paper. The matrix was found by numerical search. The delivered integer checks use no solver, floating-point inference or random sampling.

## Finite verification

From this directory run the following with standard Python 3.10 or later.

```sh
python3 CheckCurl.py
python3 CheckGeometry.py
python3 CheckControls.py
```

Compare the concatenated outputs with FiniteChecks.txt. CurlStencil.txt gives the signed face coefficients for one output, including zero padding to a side-four table. The other five rows are recovered using axis permutations. CurlGram.txt contains the denominator and the entire integer matrix. The checker verifies the path boundary, parity, one- and two-step absolute row sums, quadratic identity by translation, six constant null vectors and positivity of 90 leading principal minors by exact fraction-free elimination. The geometry script checks the disk boundaries, separating layer counts and the four crossing wires on small periodic tori. CheckControls.py tests eight changed data or code cases in disposable copies. The finite cases supplement the general proofs.

## Isolated Lean verification

WeightedCurl4D.lean is a standalone file. Use Lean 4.35.0 with built Mathlib. In the corresponding project shell with LEAN_PATH set to absolute compiled dependency paths run the following. If lean is on PATH the LEAN variable is optional.

```sh
python3 /absolute/path/to/AuditLean.py
```

For example, from a matching Mathlib environment use lake env python3 followed by the absolute script path. The script compiles one temporary module, checks its axiom reports and imports its compiled object in a separate client. It tests one false conclusion per declaration in a separate forged file. It refuses missing probes, unexpected axiom sets, positive-file warnings and missing failures in the target proofs. Every invocation uses one Lean thread. The recorded output is LeanChecks.txt.

The changed conclusions drop the factor two, reverse the reciprocal correction, reverse the sign of the forcing, reverse the denominator correction, delete the evidence, increase the price floor and delete the adjoint allowance. They are genuinely stronger or false. For example take a single normalized step from one with quadratic coefficient 1/4 and zero forcing at equality. For the price floor take cost one, loss zero and both inputs at equality. For the adjoint allowance use C=1, e=0, v declining from one to zero, w zero and u increasing from one to two.

This file only formalizes scalar implications. It does not formalize the mask calculation or the nonlinear or probabilistic estimates. The script neither imports nor verifies III's earlier roots. It leaves existing build outputs alone.

## Local integration

The companion archive includes a patch adding this directory under DOCS/WilsonVolume20261227/ProjectedWilson. Check it with git apply --check before applying. There is no change to Aperanton.lean or the ladder kernels and no reserved import number. The patch excludes the archive and the patch itself.
