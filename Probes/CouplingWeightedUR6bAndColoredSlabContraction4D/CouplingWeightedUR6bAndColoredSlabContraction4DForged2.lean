import Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

set_option autoImplicit false

namespace Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4DForged2

open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

-- Forged2: Weakens `0 < γ` to `0 ≤ γ` in `pow_four_mul_exp_neg_le` (false at `x = 1, γ = 0`).
theorem forged2 {x γ : ℝ} (hx : 0 ≤ x) (hγ_bad : 0 ≤ γ) :
    x ^ 4 * Real.exp (-γ * x) ≤ 256 / γ ^ 4 :=
  @pow_four_mul_exp_neg_le x γ hx hγ_bad

end Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4DForged2
