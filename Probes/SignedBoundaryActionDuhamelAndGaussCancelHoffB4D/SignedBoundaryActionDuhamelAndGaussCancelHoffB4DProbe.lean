/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

/-!
# Probe for `Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D` (`Wave 90`,
`§9CR`/`§9CS`)
Exercises `SBAG1a`--`SBAG1e`, `SBAG2a`--`SBAG2d`, `SBAG3a`--`SBAG3c`, and `SBAG4` kept whole on
`SU2Group` and `SUNGroup 3`, plus verbatim unbent copies `unbent_forged1`--`unbent_forged4` of all
four open-hypothesis bends (`0` `: True`).
-/

set_option autoImplicit false

namespace Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D
open Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

noncomputable section

theorem probe_sbag1_sbag2_sbag4_su2_su3
    (β : ℝ) (g γ : Site4D (cube4 16) → SU2Group)
    (W₂ : Link4D (cube4 16) → SU2Group)
    (W₃ : Link4D (cube4 16) → SUNGroup 3)
    (p : Plaquette4D (cube4 16))
    (u_in : Subtype (domIntLinkPred 16 (torusInfBall4D 16 0 2)) → SU2Group) :
    domCondExpect SU2Group sbagSu2Plaq β 16 (torusInfBall4D 16 0 2)
        (plaqCubeCellField sbagSu2Plaq 0) (gaugeTransform4D γ W₂) =
      domCondExpect SU2Group sbagSu2Plaq β 16 (torusInfBall4D 16 0 2)
        (plaqCubeCellField sbagSu2Plaq 0) W₂ ∧
    plaqBdryDuhamelInt SU2Group sbagSu2Plaq β 16 (torusInfBall4D 16 0 2) 1 (gaugeTransform4D γ 1)
        (plaqCubeCellField sbagSu2Plaq 0) p =
      -plaqBdryDuhamelInt SU2Group sbagSu2Plaq β 16 (torusInfBall4D 16 0 2) 1
        (gaugeTransform4D γ⁻¹ 1) (plaqCubeCellField sbagSu2Plaq 0) p ∧
    combFixedConfig4D 16 (gaugeTransform4D g (1 : Link4D (cube4 16) → SU2Group)) = 1 ∧
    domBdryActionDiff4D sbagSu2Plaq 16 (torusInfBall4D 16 0 2) 1
        (combFixedConfig4D 16 (gaugeTransform4D g 1)) u_in = 0 ∧
    domBdryActionCenteredDiff4D sbagSu2Plaq 16 (torusInfBall4D 16 0 2)
        (combFixedConfig4D 16 (gaugeTransform4D g 1)) u_in = 0 ∧
    domCondExpect (SUNGroup 3) sbagSu3Carrier.wilsonPlaq 0 16 (torusInfBall4D 16 0 2)
        (plaqCubeCellField sbagSu3Carrier.wilsonPlaq 0) W₃ -
      domCondExpect (SUNGroup 3) sbagSu3Carrier.wilsonPlaq 0 16 (torusInfBall4D 16 0 2)
        (plaqCubeCellField sbagSu3Carrier.wilsonPlaq 0) 1 = 0 :=
  sbag_su2_su3_pureGauge_vanishing_and_oddness_checks β g γ W₂ W₃ p u_in

theorem probe_sbag1e_comb_duhamel_invariance_su2
    (β t : ℝ) {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (h : Site4D (cube4 M) → SU2Group)
    (W : Link4D (cube4 M) → SU2Group) :
    duhamelDomCov SU2Group sbagSu2Plaq β M D 1
        (combFixedConfig4D M (gaugeTransform4D h W)) t
        (plaqCubeCellField sbagSu2Plaq 0)
        (domBdryActionDiff4D sbagSu2Plaq M D 1
          (combFixedConfig4D M (gaugeTransform4D h W))) =
      duhamelDomCov SU2Group sbagSu2Plaq β M D 1
        (combFixedConfig4D M W) t
        (plaqCubeCellField sbagSu2Plaq 0)
        (domBdryActionDiff4D sbagSu2Plaq M D 1 (combFixedConfig4D M W)) :=
          by
  have hs_c : Continuous sbagSu2Plaq := continuous_charPlaq SU2Group su2FaithfulCarrierRSGT.rep
  have hs_conj : ∀ a u : SU2Group, sbagSu2Plaq (a * u * a⁻¹) = sbagSu2Plaq u :=
    fun a u ↦ charPlaq_conj SU2Group su2FaithfulCarrierRSGT.rep a u
  have hgi : ∀ (γ : Site4D (cube4 M) → SU2Group) (U : Link4D (cube4 M) → SU2Group),
      plaqCubeCellField sbagSu2Plaq 0 (gaugeTransform4D γ U) =
        plaqCubeCellField sbagSu2Plaq 0 U := fun γ U ↦ by
    simp only [plaqCubeCellField, plaquetteHolonomy4D_gaugeTransform, hs_conj]
  exact (combFixedConfig4D_continuous_pureGauge_one_and_gauge_invariance
    hs_c hs_conj β D
    (continuous_plaqCubeCellField hs_c 0) hgi).2.2.2.2.2 h W t

/-- Verbatim unbent counterpart of `Forged1` (`hsigned_gf` exponent `(R : ℝ) ^ 4` on `SBAG3b`). -/
theorem unbent_forged1
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (γ_fix : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group) →
      (Site4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group))
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group) →
      ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group, Φ_ext m R W ≤ B_ext)
    (hsigned_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁
          K m)
          (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (gaugeTransform4D (γ_fix m R W) W) t
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
              W) 1
            (gaugeTransform4D (γ_fix m R W) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide
        M₁ K m))
        (Set.indicator (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
            (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp
            (((su2FaithfulCarrierRSGT.c_R * C_mgf)⁻¹ * C_lin) * Φ_ext m R W))) ≤ M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
        |domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁
          K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1 -
          fieldMean su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4)) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField su2FaithfulCarrierRSGT
              (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField su2FaithfulCarrierRSGT
              (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :=
  hoffB_hlfFree_of_gaugeFixed_signedBdryAction_cov_and_coldWallShift
    su2FaithfulCarrierRSGT R₀ hℓ hC_mgf hC_lin hM_ext hδ₀ huv_pos huv_le1
    hK_top hβ_top γ_fix Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf hcw_shift

/-- Verbatim unbent counterpart of `Forged2` (`hcw_shift` exponent `(R : ℝ) ^ 4` on `SBAG3b`). -/
theorem unbent_forged2
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (γ_fix : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group) →
      (Site4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group))
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group) →
      ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group, Φ_ext m R W ≤ B_ext)
    (hsigned_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁
          K m)
          (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (gaugeTransform4D (γ_fix m R W) W) t
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
              W) 1
            (gaugeTransform4D (γ_fix m R W) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide
        M₁ K m))
        (Set.indicator (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
            (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp
            (((su2FaithfulCarrierRSGT.c_R * C_mgf)⁻¹ * C_lin) * Φ_ext m R W))) ≤ M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
        |domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁
          K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1 -
          fieldMean su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4)) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField su2FaithfulCarrierRSGT
              (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField su2FaithfulCarrierRSGT
              (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :=
  hoffB_hlfFree_of_gaugeFixed_signedBdryAction_cov_and_coldWallShift
    su2FaithfulCarrierRSGT R₀ hℓ hC_mgf hC_lin hM_ext hδ₀ huv_pos huv_le1
    hK_top hβ_top γ_fix Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf hcw_shift

/-- Verbatim unbent counterpart of `Forged3` (`hzero_gf` exponent `(R : ℝ) ^ 4` on `SBAG3c`). -/
theorem unbent_forged3
    {ℓ_conf C_mgf C_dip C_rem C_lin C_quad C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hC_quad : 0 ≤ C_quad) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_lin Φ_quad : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) →
      SU2Group) → ℝ)
    (hΦ_lin_meas : ∀ (m R : ℕ), Measurable (Φ_lin m R))
    (hΦ_quad_meas : ∀ (m R : ℕ), Measurable (Φ_quad m R))
    (hΦ_lin_bdd : ∀ (m R : ℕ), ∃ B₁ : ℝ, ∀ W, Φ_lin m R W ≤ B₁)
    (hΦ_quad_bdd : ∀ (m R : ℕ), ∃ B₂ : ℝ, ∀ W, Φ_quad m R W ≤ B₂)
    (hzero_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁
          K m)
          (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionCenteredDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_lin m R W)
    (hvar_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁
          K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
              W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionCenteredDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁
              K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) W)) -
          duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide
            M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
              W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionCenteredDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁
              K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_rem / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_quad / (β_sc m * (R : ℝ) ^ 4)) * Φ_quad m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide
        M₁ K m))
        (Set.indicator (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
            (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp ((su2FaithfulCarrierRSGT.c_R * C_mgf)⁻¹ *
            (C_lin * Φ_lin m R W + C_quad * Φ_quad m R W)))) ≤
        M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
        |domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁
          K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1 -
          fieldMean su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4)) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField su2FaithfulCarrierRSGT
              (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField su2FaithfulCarrierRSGT
              (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :=
  hoffB_hlfFree_of_combFixed_zeroEndpoint_and_covVariation
    su2FaithfulCarrierRSGT R₀ hℓ hC_mgf hC_lin hC_quad hM_ext hδ₀ huv_pos huv_le1
    hK_top hβ_top Φ_lin Φ_quad
    hΦ_lin_meas hΦ_quad_meas hΦ_lin_bdd hΦ_quad_bdd
    hzero_gf hvar_gf hext_mgf hcw_shift

/-- Verbatim unbent counterpart of `Forged4` (`hvar_gf` exponent `(R : ℝ) ^ 4` on `SBAG3c`). -/
theorem unbent_forged4
    {ℓ_conf C_mgf C_dip C_rem C_lin C_quad C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hC_quad : 0 ≤ C_quad) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_lin Φ_quad : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) →
      SU2Group) → ℝ)
    (hΦ_lin_meas : ∀ (m R : ℕ), Measurable (Φ_lin m R))
    (hΦ_quad_meas : ∀ (m R : ℕ), Measurable (Φ_quad m R))
    (hΦ_lin_bdd : ∀ (m R : ℕ), ∃ B₁ : ℝ, ∀ W, Φ_lin m R W ≤ B₁)
    (hΦ_quad_bdd : ∀ (m R : ℕ), ∃ B₂ : ℝ, ∀ W, Φ_quad m R W ≤ B₂)
    (hzero_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁
          K m)
          (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionCenteredDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_lin / (β_sc m * (R : ℝ) ^ 4)) * Φ_lin m R W)
    (hvar_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁
          K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
              W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionCenteredDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁
              K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) W)) -
          duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide
            M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
              W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionCenteredDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁
              K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_rem / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_quad / (β_sc m * (R : ℝ) ^ 4)) * Φ_quad m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide
        M₁ K m))
        (Set.indicator (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
            (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp ((su2FaithfulCarrierRSGT.c_R * C_mgf)⁻¹ *
            (C_lin * Φ_lin m R W + C_quad * Φ_quad m R W)))) ≤
        M_ext)
    (hcw_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
        |domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁
          K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1 -
          fieldMean su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq)| ≤
          C_cw / (β_sc m * (R : ℝ) ^ 4)) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField su2FaithfulCarrierRSGT
              (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField su2FaithfulCarrierRSGT
              (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :=
  hoffB_hlfFree_of_combFixed_zeroEndpoint_and_covVariation
    su2FaithfulCarrierRSGT R₀ hℓ hC_mgf hC_lin hC_quad hM_ext hδ₀ huv_pos huv_le1
    hK_top hβ_top Φ_lin Φ_quad
    hΦ_lin_meas hΦ_quad_meas hΦ_lin_bdd hΦ_quad_bdd
    hzero_gf hvar_gf hext_mgf hcw_shift

end

end Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4DProbe
