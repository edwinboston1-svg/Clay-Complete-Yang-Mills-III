import Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

set_option autoImplicit false

namespace Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DForged6

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.PlaquetteChessboard4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

-- Forged 6 (written 2026-12-02): THE ONE HYPOTHESIS `hmgf_shell` of `RSGT3d` is bent in a
-- second place and handed to the module's own row, which ends at the two bounds of `hoffB`.
-- The row asks the bound of the moment generating function of the stopped field at the scale
-- `R ^ 4`, the volume of the ball; here it is asked at the scale `R ^ 3`. Every other clause is
-- as the row asks it. The unbent copy is `unbent_forged5_6` of the second positive text.
theorem forged_hoffB_from_the_shell_mgf_at_the_scale_R_cubed
    {ℓ_conf C_mgf M_mgf δ₀ δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hM_mgf : 1 ≤ M_mgf)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hmgf_bent : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)
          (fun U ↦ Real.exp (((su2FaithfulCarrierRSGT.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 3) *
            |stopCondCentred SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) δ₀
              (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq) U|))) ≤ M_mgf) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField su2FaithfulCarrierRSGT
            (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField su2FaithfulCarrierRSGT
            (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :=
  faithful_hoffB_hlfFree_of_stoppingDom_subexp_mgf su2FaithfulCarrierRSGT
    hℓ hC_mgf hM_mgf hδ₀ huv_pos huv_le1 hK_top hβ_top hmgf_bent

end Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DForged6
