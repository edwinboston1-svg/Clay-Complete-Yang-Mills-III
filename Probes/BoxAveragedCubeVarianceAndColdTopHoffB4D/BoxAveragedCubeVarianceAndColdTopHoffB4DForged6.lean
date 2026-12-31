import Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D
import Aperanton.SUNCompactSimpleLieGroup4D

set_option autoImplicit false

namespace Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged6

open Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ColdPairTail4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

-- Forged 6 (written 2026-12-02): THE COUPLING WINDOW `hβle` of `BACV4` is bent and handed to
-- the module's own row. The row asks `β ≤ 1 / (430 * d)`; here a window ten times wider,
-- `β ≤ 1 / (43 * d)`, is asked. Every other clause is as the row asks it. The unbent copy is
-- `unbent_forged6` of the second positive text.
theorem forged_var_bound_in_a_ten_times_wider_window {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier SU2Group d) {β : ℝ}
    (hβ0 : 0 < β) (hβle_bent : β ≤ 1 / (43 * (d : ℝ)))
    (k : ℕ) (hk : 1 ≤ k)
    {Q : Finset (Site4D (cube4 (2 * (2 ^ k * 16))))} (hQ : Q.Nonempty) :
    ymExpect4D SU2Group C.wilsonPlaq β (cube4 (2 * (2 ^ k * 16)))
        (fun U ↦ (boxAveragedCubeField C.wilsonPlaq Q U -
          fieldMean C.wilsonPlaq β (cube4 (2 * (2 ^ k * 16)))
            (plaqCubeCellField C.wilsonPlaq)) ^ 2) ≤
      (8192 + ((3 * (d : ℝ) + 2) / d) ^ 2 *
        (64000000 * (16 : ℝ) ^ 4 +
          4 * ((2 * (2 ^ k * 16) : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) /
        (Q.card : ℝ) :=
  @unconditional_boxAveraged_var_inv_card_4D SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    d C β hβ0 hβle_bent k hk Q hQ

end Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged6
