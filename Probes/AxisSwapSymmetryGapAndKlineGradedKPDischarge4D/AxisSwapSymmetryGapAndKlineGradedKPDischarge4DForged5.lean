import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

set_option autoImplicit false

namespace Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged5

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.Klitys
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

-- Forged 5 (written 2026-12-02): the open HYPOTHESIS `_hslope` of the first part of `ASGK2c` is
-- bent and handed to the module's own row, which ends at (UNB). The row asks the linear slope
-- bound at every coupling beyond the last cold one where the defect is at most `1 / 75`; here it
-- is asked only where the defect is at most `1 / 80`. The cold floor and the bound on `C` are as
-- the row asks them. The unbent copy is `unbent_forged5` of the second positive text.
theorem forged_unb_from_slopes_on_the_cold_sublevel_only
    {M₀ : ℕ} (hM₀ : 0 < M₀) {β_floor : ℝ} (hβ_fl : 0 ≤ β_floor)
    (hcold_fl : swapDefect4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq β_floor M₀ ≤
        1 / 80)
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β_floor ≤ B →
      ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β_floor B, C β ≤ c_B)
    (hslope_bent : ∀ (k : ℕ) (β : ℝ),
      β_floor ≤ β →
      lastColdOf (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2))
        (2 ^ k * (32 * M₀)) ≤ β →
      swapDefect4D (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq β
        (2 ^ k * (32 * M₀)) ≤ 1 / 80 →
      defectSlope (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq β
        (2 ^ k * (32 * M₀)) ≤ C β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq) :=
  (unboundedCold_of_linear_slopes_above_coldPair_and_su2_logConcave.{0}).1 (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)) hM₀ hβ_fl hcold_fl hC_bdd hslope_bent

end Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged5
