import Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D

open Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D

/- FORGED CONTROL. A false claim that must be rejected: the centred value is at most `e`, the
   two means of the residual dropped (the probe proves that this fails at `A = 3`, `C = 2`,
   `Dd = 0`, `e = 1`, `c = 1`, `eM = 2`, `eT = 0`). -/
example {A C Dd e eM eT c : ℝ} (h1 : |A - (C - Dd)| ≤ e)
    (h2 : |C| ≤ c * eM) (h3 : |Dd| ≤ c * eT) : |A| ≤ e :=
  abs_le_of_centred_residual h1 h2 h3
