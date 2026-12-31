/- Forged5 (slope page 147): the criterion's hypothesis on the lattice quantity is bent from
   `cubicDefect ≤ 1 / 80` to `cubicDefect ≤ 1`. Expected: one type mismatch at `h_bad`. -/
import Aperanton.CubicColdBoxCriterion4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CubicColdBoxCriterion4D

example {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (h_bad : cubicDefect SU2Group su2FundRep β N ≤ 1) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 :=
  swapDefect4D_le_of_cubicDefect_le SU2Group su2FundRep hβ hN h_bad
