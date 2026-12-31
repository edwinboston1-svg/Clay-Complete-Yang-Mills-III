/- Forged4: the cubic defect is claimed with the factor `15` in the place of `16`.
   Expected: one type mismatch at the term. -/
import Aperanton.CubicColdBoxCriterion4D

set_option linter.style.header false
set_option autoImplicit false

open SwapDefectSpine (box4)
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CubicColdBoxCriterion4D

example {β : ℝ} (N : ℕ) [NeZero N] :
    cubicDefect SU2Group su2FundRep β N =
      15 * logZBox SU2Group su2FundRep β N (box4 0 0 0 0) -
        logZBox SU2Group su2FundRep β N (box4 1 1 1 1) :=
  cubicDefect_eq_logZBox SU2Group su2FundRep β N
