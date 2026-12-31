/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVShortDistanceAFAndAnnulus4D

/-!
# Positive Verification Probe `K1`–`K6` for `Aperanton.UVShortDistanceAFAndAnnulus4D`

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 7.
-/

set_option autoImplicit false

namespace Aperanton.UVShortDistanceAFAndAnnulus4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.RungSchwingerLimit
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D

/-- `K1`: Exact rational `SU(2)` (`9 / 7744`) and `SO(3)` (`16 / 121`) `cAFCube` pins, `(32 / 3)^2`
    covariance, strict inequality `< 9 / π⁴`, and `r → 0⁺` `twoPointRadialAF` limit. -/
theorem k1_cAFCube_su2_so3_pins_and_ratio :
    cAFCube 2 4 3 = 9 / 7744 ∧
    cAFCube 3 1 3 = 16 / 121 ∧
    (32 / 3 : ℝ) ^ 2 * cAFCube 2 4 3 = cAFCube 3 1 3 ∧
    cAFCube 2 4 3 < c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup ∧
    Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadialAF (9 / 7744) r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (9 / 7744)) := by
  have h := cAFCube_and_twoPointRadialAF_laws
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
    (by decide : 0 < 3) (by norm_num : (0 : ℝ) < 9 / 7744)
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `K2`: `SUNGroup 2` instantiation of `afAlignedRefBump4D_shift_alignment` and
    `faithful_hv_floor_of_offDiag_hLat_af` deriving `hv_floor` from `4 * δ ≤ r` `hLat_af` alone. -/
theorem k2_su2_afAlignedRefBump4D_and_hv_floor_from_hLat_af
    {ℓ_conf r_uv a : ℝ} (hℓ : 0 < ℓ_conf) (hr_uv : 0 < r_uv)
    (ha_pos : 0 < a) (ha_le : a ≤ r_uv / 400)
    {M₀ : ℕ} [NeZero M₀] (K : ℕ → ℕ) (β_lat : ℕ → ℝ)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 le_rfl)
                (canonicalCubeScale (sunFaithfulGaugeCarrier 2 le_rfl).c_R
                  (twoLoopSpacing ℓ_conf M₀) m)
                (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            twoPointRadialAF (9 / 7744) (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    4 * ((3 / 100 : ℝ) * r_uv) ≤ (3 / 20 : ℝ) * r_uv ∧
    (afAlignedRefBump4D r_uv hr_uv).t₀ = r_uv / 20 ∧
    ∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      ∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale (sunFaithfulGaugeCarrier 2 le_rfl).c_R
            (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          latVar (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (β_lat m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (plaqCubeCellField (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq)
            B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos := by
  let F2 := sunFaithfulGaugeCarrier 2 le_rfl
  have hal := afAlignedRefBump4D_shift_alignment F2.wilsonPlaq 1 (cube4 M₀) hr_uv ha_pos ha_le
    (plaqCubeCellField F2.wilsonPlaq) (fun z v U ↦ plaqCubeCellField_shift _ z v U)
  obtain ⟨s₀, c_uv, v₀, hc_uv, hv₀, _hwin, hfloor⟩ :=
    faithful_hv_floor_of_offDiag_hLat_af F2 hℓ (by norm_num : (0 : ℝ) < 9 / 7744) K β_lat hLat_af
  exact ⟨hal.2.2.2.2.2.1, hal.1, s₀, c_uv, v₀, hc_uv, hv₀, hfloor⟩

/-- `K3`: `SUNGroup 2` instantiation of `abs_annulusCondCentred_le_collar_osc_and_two` and
    `faithful_hoffB_of_subexp_annulus_and_largeField`. -/
theorem k3_su2_collar_osc_and_subexp_mgf_to_hoffB
    {M R : ℕ} [NeZero M] (β : ℝ) (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → SUNGroup 2)
    {ℓ_conf C_ann₀ M_mgf C_lf δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₀ K m)) → SUNGroup 2))
    (hG_meas : ∀ (m R' : ℕ), MeasurableSet (G_good m R'))
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R' : ℕ,
      1 ≤ R' → (R' : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (β_lat m)
        (cube4 (twoLoopTorusSide M₀ K m))
        (Set.indicator (G_good m R') (fun U ↦
          Real.exp ((((sunFaithfulGaugeCarrier 2 le_rfl).c_R * C_ann₀)⁻¹ * (R' : ℝ) ^ 4) *
            |annulusCondCentred (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
              (β_lat m) (twoLoopTorusSide M₀ K m) R'
              (plaqCubeCellField (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq) 0 U|))) ≤ M_mgf)
    (hlf : ∀ᶠ m : ℕ in atTop, ∀ R' : ℕ,
      1 ≤ R' → (R' : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (β_lat m)
        (cube4 (twoLoopTorusSide M₀ K m))
        (Set.indicator (G_good m R')ᶜ (fun _ ↦ (1 : ℝ))) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R' : ℝ)))) :
    let F2 := sunFaithfulGaugeCarrier 2 le_rfl
    let C_lin := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))
    |annulusCondCentred (SUNGroup 2) F2.wilsonPlaq β M R (plaqCubeCellField F2.wilsonPlaq) z W| ≤
      2 ∧
    1 ≤ C_lin ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F2.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F2
            (canonicalCubeScale F2.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  let F2 := sunFaithfulGaugeCarrier 2 le_rfl
  have hs := continuous_charPlaq (SUNGroup 2) F2.rep
  have hs1 : 0 < F2.wilsonPlaq 1 := by
    change 0 < charPlaq (SUNGroup 2) F2.rep 1
    rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F2.two_le_dim)
  have habs : ∀ u : SUNGroup 2, |F2.wilsonPlaq u| ≤ F2.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq (SUNGroup 2) F2.rep u| ≤ charPlaq (SUNGroup 2) F2.rep 1
    rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim (SUNGroup 2) F2.rep u
  have h2 := (abs_annulusCondCentred_le_collar_osc_and_two (SUNGroup 2) hs β M R 0 z
    (plaqCubeCellField F2.wilsonPlaq) (fun x ↦ continuous_plaqCubeCellField hs x)
    (fun x v U ↦ plaqCubeCellField_shift _ x v U) W).2.2.2 habs hs1
  have hhoff := faithful_hoffB_of_subexp_annulus_and_largeField F2 hℓ hC₀ hM_mgf
    huv_pos huv_le1 hK_top β_lat G_good hG_meas hmgf hlf
  exact ⟨h2, hhoff.1, hhoff.2.1⟩

/-- `K4`: `SU2Group` instantiation of `latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse`. -/
theorem k4_su2_iterCoarse_schwinger_and_o4HaarIso_pushforward
    (aSeq : ℕ → ℝ) (β₀ a : ℝ) {M : ℕ} [NeZero M] (r k : ℕ)
    (F_s : SchwartzMap (SpacetimeN k) ℂ) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let φ := plaqCubeCellField (N := scaleBox4D r (cube4 M)) s
    latticeSchwinger s β₀ (scaleBox4D r (cube4 M)) a φ k F_s =
      (∫ x : SpacetimeN k,
        F_s x * ((iterCoarseSiteCorr SU2Group s aSeq β₀ (cube4 M) r a φ k x : ℝ) : ℂ)) ∧
    o4HaarIsoSchwinger s β₀ (scaleBox4D r (cube4 M)) a φ k F_s =
      (∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
        (∫ x : SpacetimeN k,
          (schwartzO4N k Q⁻¹ F_s) x *
            ((iterCoarseSiteCorr SU2Group s aSeq β₀ (cube4 M) r a φ k x : ℝ) : ℂ))
        ∂(probHaar (Matrix.orthogonalGroup (Fin 4) ℝ))) := by
  have hs := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  have hp := latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse SU2Group hs aSeq β₀
    (cube4 M) r a (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
    (fun z ↦ continuous_plaqCubeCellField hs z) k F_s
  exact ⟨hp.2.1, hp.2.2⟩

/-- `K5`: `SU2Group` instantiation of `offDiag_delta_lt_r_coincidence_and_cAFCube_foils` witnessing
    `euclidNorm4 (x_diag 0 - x_diag 1) = 0`, `twoPointRadialAF c_AF 0 = 0`, and diagonal variance
    `siteCorr ... 2 x_diag = Z^2 * fieldVar ...`. -/
theorem k5_delta_lt_r_coincidence_and_bump_foils
    {M : ℕ} [NeZero M] (β Z a c_AF : ℝ) {r r_uv : ℝ} (hr : 0 < r) (hr_uv : 0 < r_uv) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let φ := plaqCubeCellField (N := cube4 M) s
    let δ_bad := (3 / 4 : ℝ) * r
    let x_diag : SpacetimeN 2 := fun _ ↦ ![r / 2, 0, 0, 0]
    δ_bad < r ∧
    ¬ (4 * δ_bad ≤ r) ∧
    euclidNormSq4 (x_diag 0) ≤ δ_bad ^ 2 ∧
    euclidNormSq4 (x_diag 1 - ![r, 0, 0, 0]) ≤ δ_bad ^ 2 ∧
    euclidNorm4 (x_diag 0 - x_diag 1) = 0 ∧
    twoPointRadialAF c_AF (euclidNorm4 (x_diag 0 - x_diag 1)) = 0 ∧
    siteCorr s β (cube4 M) a (aff Z (fieldMean s β (cube4 M) φ) φ) 2 x_diag =
      Z ^ 2 * fieldVar s β (cube4 M) φ := by
  have hf := offDiag_delta_lt_r_coincidence_and_cAFCube_foils
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β Z a c_AF (cube4 M)
    (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
    (fun x v U ↦ plaqCubeCellField_shift _ x v U) hr hr_uv
  exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1⟩

/-- `K6`: `rfl` identity of the ten re-exported home constants with their home definitions. -/
theorem k6_home_exports_rfl :
    @Aperanton.UVShortDistanceAFAndAnnulus4D.faithfulRescaledCubeField =
      @Aperanton.FaithfulRescaledCubeField4D.faithfulRescaledCubeField ∧
    @Aperanton.UVShortDistanceAFAndAnnulus4D.faithfulRescaledCubeFam =
      @Aperanton.FaithfulRescaledCubeField4D.faithfulRescaledCubeFam ∧
    @Aperanton.UVShortDistanceAFAndAnnulus4D.killingCouplingRatio =
      @Aperanton.UVOctaveScales4D.killingCouplingRatio ∧
    @Aperanton.UVShortDistanceAFAndAnnulus4D.uvOctaveScale =
      @Aperanton.UVOctaveScales4D.uvOctaveScale ∧
    @Aperanton.UVShortDistanceAFAndAnnulus4D.uvCoarseSide =
      @Aperanton.UVOctaveScales4D.uvCoarseSide ∧
    @Aperanton.UVShortDistanceAFAndAnnulus4D.faithfulOneLoopSlope =
      @Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope ∧
    @Aperanton.UVShortDistanceAFAndAnnulus4D.faithfulTransmutedLambdaYM =
      @Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTransmutedLambdaYM ∧
    @Aperanton.UVShortDistanceAFAndAnnulus4D.faithfulTwoLoopBetaSchedule =
      @Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule ∧
    @Aperanton.UVShortDistanceAFAndAnnulus4D.annulusCondCentred =
      @Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred ∧
    @Aperanton.UVShortDistanceAFAndAnnulus4D.o4HaarIsoSchwinger =
      @Aperanton.UVPropagatorAndAnisotropySymanzik4D.o4HaarIsoSchwinger :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aperanton.UVShortDistanceAFAndAnnulus4DProbe

section AxiomChecks
open Aperanton.UVShortDistanceAFAndAnnulus4DProbe

#print axioms k1_cAFCube_su2_so3_pins_and_ratio
#print axioms k2_su2_afAlignedRefBump4D_and_hv_floor_from_hLat_af
#print axioms k3_su2_collar_osc_and_subexp_mgf_to_hoffB
#print axioms k4_su2_iterCoarse_schwinger_and_o4HaarIso_pushforward
#print axioms k5_delta_lt_r_coincidence_and_bump_foils
#print axioms k6_home_exports_rfl

end AxiomChecks
