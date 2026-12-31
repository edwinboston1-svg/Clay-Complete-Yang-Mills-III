import Aperanton.ColdCubeAllAxisCellCovAndTail4D

set_option autoImplicit false

namespace Aperanton.ColdCubeAllAxisCellCovAndTail4DForged5

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ColdPairTail4D
open Aperanton.ColdCubeAllAxisCellCovAndTail4D

-- Forged 5 (written 2026-12-02): THE COLD-BOX HYPOTHESIS `hcold` of `CCAC3a` is bent and
-- handed to the module's own row (the row that the library's box-average module uses). The
-- row asks the bar `1 / 80`; here the bar `1 / 75` is asked. Every other clause is as the row
-- asks it. The unbent copy is `unbent_forged5` of the second positive text.
theorem forged_far_susceptibility_from_the_bar_one_seventy_fifth
    (R : ContUnitaryRep SU2Group 2) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold_bent : swapDefect4D SU2Group (charPlaq SU2Group R) β N₀ ≤ 1 / 75)
    (k : ℕ) (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (x : Site4D (cube4 (2 * M))) (ρ : ℕ) (hρ : 3 ≤ ρ) :
    ∑ w : Site4D (cube4 (2 * M)),
        (if ρ < torusInfDist (2 * M) x w then
          |cubeCubeCov SU2Group (N := cube4 (2 * M)) (charPlaq SU2Group R) β x w| else 0) ≤
      ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        (64 * tailRate N₀ ^ (ρ + 1) / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
  @cold_cube_far_susceptibility_le SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β hβ N₀ hN₀ hcold_bent k hk M inferInstance hM hM4 x ρ hρ

end Aperanton.ColdCubeAllAxisCellCovAndTail4DForged5
