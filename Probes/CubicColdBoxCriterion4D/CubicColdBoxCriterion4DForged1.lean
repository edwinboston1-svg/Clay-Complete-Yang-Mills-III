/- Forged1: THE BOUND is handed `-1 ≤ β` where `0 ≤ β` is asked (a hypothesis on the coupling of
   the lattice measure). Expected: one type mismatch at `hβ_bad`. -/
import Aperanton.CubicColdBoxCriterion4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CubicColdBoxCriterion4D

example {β : ℝ} (hβ_bad : -1 ≤ β) {N : ℕ} (hN : 0 < N) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤
      cubicDefect SU2Group su2FundRep β N :=
  swapDefect4D_le_cubicDefect SU2Group su2FundRep hβ_bad hN
