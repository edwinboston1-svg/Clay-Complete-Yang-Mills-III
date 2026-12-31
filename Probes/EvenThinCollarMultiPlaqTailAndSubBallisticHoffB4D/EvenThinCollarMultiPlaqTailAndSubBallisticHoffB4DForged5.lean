import Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

set_option autoImplicit false

namespace Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DForged5

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

-- Forged 5 (written 2026-12-02): ONE HYPOTHESIS of `ETCM3` is bent and handed to the module's
-- own row. The row asks the side schedule `K` to tend to infinity (its proof takes `3 ≤ K m`
-- from it, for a torus side of at least 16); here `K` is asked to tend to 3. Every other
-- clause is as the row asks it. The third control of the landing changes the conclusion of
-- this row, not a hypothesis. The unbent copy is `unbent_forged3_4_5` of the second positive
-- text.
theorem forged_badTail_le_one_with_a_bounded_side_schedule
    {C_sh δ_col : ℝ} (hC_sh : 0 < C_sh) (hδ : 0 < δ_col)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_bent : Tendsto K atTop (𝓝 3))
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      (R : ℝ) ≤ (C_sh * δ_col / 4) * β_sc m →
      ymExpect4D SU2Group su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (twoLoopTorusSide M₁ K m / 8)),
          evenThinCollarGoodEvent4D su2FaithfulCarrierETCM δ_col (twoLoopTorusSide M₁ K m)
            (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect SU2Group su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m) R 0
                  (plaqCubeCellField su2FaithfulCarrierETCM.wilsonPlaq 0) U -
                fieldMean su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField su2FaithfulCarrierETCM.wilsonPlaq)|))) ≤ 1 :=
  evenThinCollar_subBallistic_badTail_eventually_le_one su2FaithfulCarrierETCM hC_sh hδ
    hK_bent hβ_top

end Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DForged5
