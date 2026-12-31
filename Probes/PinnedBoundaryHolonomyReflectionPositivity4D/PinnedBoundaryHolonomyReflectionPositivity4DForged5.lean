import Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

set_option autoImplicit false

namespace Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged5

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

-- Forged 5 (written 2026-12-02): ONE HYPOTHESIS of `PBHR3b` is bent and handed to the module's
-- own row. The row asks the half time side `2 ≤ n`; here `1 ≤ n` is asked (a time side 2,
-- where the reflection maps the pinned slice onto itself). The third control of the landing
-- hands a unit condition about other numbers than the axis of its statement, and its unbent
-- copy is refused as well; the unit condition itself cannot be bent in this row, since the
-- mean current is written with its proof. The unbent copy is `unbent_forged5` of the second
-- positive text.
theorem forged_mean_current_bound_on_a_time_side_two
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (n : ℕ) (hN0 : N 0 = 2 * n) (h2n_bad : 1 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 ≤
      ∫ t in (0 : ℝ)..Real.pi, |su2PinnedMeanCurrent4D β β_pin N hunit t| :=
  su2_pinned_mean_current_integral_bound_54_3 (N := N) (n := n) hN0 h2n_bad hN1 β β_pin hunit

end Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged5
