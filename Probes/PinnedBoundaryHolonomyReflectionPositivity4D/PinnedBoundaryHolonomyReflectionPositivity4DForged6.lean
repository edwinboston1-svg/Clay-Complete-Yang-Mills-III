import Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

set_option autoImplicit false

namespace Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged6

open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

-- Forged 6 (written 2026-12-02): ONE HYPOTHESIS of `PBHR2a` is bent and handed to the module's
-- own row. The row asks an even time side, `N 0 = 2 * n`; here an odd one is asked,
-- `N 0 = 2 * n + 1`, where the site reflection of the library has no pair of halves. Every
-- other clause is as the row asks it. The unbent copy is `unbent_forged6` of the second
-- positive text.
theorem forged_positive_definiteness_on_an_odd_time_side
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (n : ℕ) (hN0_bad : N 0 = 2 * n + 1) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) (g : Fin 3 → SU2Group) (c : Fin 3 → ℝ) :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, c i * c j *
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N ((g j)⁻¹ * g i) :=
  pinnedHolonomyZ4D_posDef_50_3_b SU2Group (N := N) (n := n) hN0_bad h2n hN1
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    (charPlaq_inv SU2Group su2FundRep) β β_pin g c

end Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged6
