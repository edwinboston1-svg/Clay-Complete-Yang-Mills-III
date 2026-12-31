import Aperanton.ColdCubeAllAxisCellCovAndTail4D

set_option autoImplicit false

namespace Aperanton.ColdCubeAllAxisCellCovAndTail4DForged6

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ColdPairTail4D
open Aperanton.ColdCubeAllAxisCellCovAndTail4D

-- Forged 6 (written 2026-12-02): THE COUPLING WINDOW `hβle` of `CCAC4b` is bent and handed to
-- the module's own row. The row asks `β ≤ 1 / (430 * d)`; here a window ten times wider,
-- `β ≤ 1 / (43 * d)`, is asked (the fourth landing control has no window binder and hands a
-- term of another kind in its place). Every other clause is as the row asks it. The unbent
-- copy is `unbent_forged4_6` of the second positive text.
theorem forged_decay_in_a_ten_times_wider_window
    (C : CompactNonAbelianGaugeCarrier SU2Group 2) {β : ℝ} (hβ0 : 0 < β)
    (hβle_bent : β ≤ 1 / (43 * ((2 : ℕ) : ℝ)))
    (k : ℕ) (hk : 1 ≤ k)
    (x w : Site4D (cube4 (2 * (2 ^ k * 16))))
    (hd3 : 3 ≤ torusInfDist (2 * (2 ^ k * 16)) x w) :
    |cubeCubeCov SU2Group (N := cube4 (2 * (2 ^ k * 16))) C.wilsonPlaq β x w| ≤
      ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        ((17 / 20 : ℝ) ^ (((torusInfDist (2 * (2 ^ k * 16)) x w - 3 : ℕ) : ℝ) / 16) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
  @unconditional_dyadic_allAxis_cubeCubeCov_decay SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 C β hβ0 hβle_bent k hk x w hd3

end Aperanton.ColdCubeAllAxisCellCovAndTail4DForged6
