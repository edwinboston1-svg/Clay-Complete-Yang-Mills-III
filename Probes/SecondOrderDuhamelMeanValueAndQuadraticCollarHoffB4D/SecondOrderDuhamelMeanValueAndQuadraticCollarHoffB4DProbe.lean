/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SecondOrderDuhamelMeanValueAndQuadraticCollarHoffB4D

/-!
# Probe for `Aperanton.SecondOrderDuhamelMeanValueAndQuadraticCollarHoffB4D` (`Wave 88`, `§9CR`)
Exercises `SDMQ1a`--`SDMQ1b`, `SDMQ2a`--`SDMQ2c`, `SDMQ3` (kept whole on `SU2Group` and
`SUNGroup 3`), and `SDMQ4`, plus verbatim unbent copies `unbent_forged1`--`unbent_forged4` of all
four open-hypothesis bends on `SDMQ3` (`0` `: True`, `§9CR.2` reconciled).
-/

set_option autoImplicit false

namespace Aperanton.SecondOrderDuhamelMeanValueAndQuadraticCollarHoffB4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D
open Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D
open Aperanton.SecondOrderDuhamelMeanValueAndQuadraticCollarHoffB4D

noncomputable section

theorem probe_sdmq2_sdmq4_su2_su3
    (β : ℝ) (g : Site4D (cube4 16) → SU2Group)
    (p : Plaquette4D (cube4 16))
    (U₂ : Link4D (cube4 16) → SU2Group)
    (U₃ : Link4D (cube4 16) → SUNGroup 3) :
    ballSurfacePlaqSecondOrderRem SU2Group sbagSu2Plaq 0 16 2 p U₂ = 0 ∧
    ballSurfacePlaqSecondOrderRem (SUNGroup 3) sbagSu3Carrier.wilsonPlaq 0 16 2 p U₃ = 0 ∧
    ballSurfacePlaqSecondOrderRem SU2Group sbagSu2Plaq β 16 2 p
      (combFixedConfig4D 16 (gaugeTransform4D g 1)) = 0 ∧
    fieldMean sbagSu2Plaq β (cube4 16) (plaqCubeCellField sbagSu2Plaq) -
        domCondExpect SU2Group sbagSu2Plaq β 16 (ballSites4D 16 2)
          (plaqCubeCellField sbagSu2Plaq 0) 1 =
      ymExpect4D SU2Group sbagSu2Plaq β (cube4 16)
        (fun U ↦ domCondExpect SU2Group sbagSu2Plaq β 16 (ballSites4D 16 2)
            (plaqCubeCellField sbagSu2Plaq 0) (combFixedConfig4D 16 U) -
          domCondExpect SU2Group sbagSu2Plaq β 16 (ballSites4D 16 2)
            (plaqCubeCellField sbagSu2Plaq 0) 1) := by
  have h4 := sdmq_su2_su3_checks_beta_zero_and_pureGauge_vanishing β g p U₂ U₃
  have hs_c : Continuous sbagSu2Plaq := continuous_charPlaq SU2Group su2FaithfulCarrierRSGT.rep
  have hs_conj : ∀ h u : SU2Group, sbagSu2Plaq (h * u * h⁻¹) = sbagSu2Plaq u :=
    fun h u ↦ charPlaq_conj SU2Group su2FaithfulCarrierRSGT.rep h u
  exact ⟨h4.1, h4.2.1, h4.2.2.1,
    coldWall_shift_eq_ymExpect4D_combFixed_diff hs_c hs_conj β (ballSites4D 16 2)⟩

/-- Verbatim unbent counterpart of `Forged1` (`hsigned_gf` `(R : ℝ) ^ 4` on `SDMQ3`). -/
theorem unbent_forged1
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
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
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
              W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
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
    (htorus_comb_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
        |ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide
          M₁ K m))
          (fun U ↦ domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) U) -
            domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide
              M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1)| ≤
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
  hoffB_hlfFree_of_combFixed_coldWallTower_and_signedDuhamel
    su2FaithfulCarrierRSGT R₀ hℓ hC_mgf hC_lin hM_ext hδ₀ huv_pos huv_le1
    hK_top hβ_top Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf htorus_comb_shift

/-- Verbatim unbent counterpart of `Forged2` (`hsigned_gf` linear `(R : ℝ) ^ 4` on `SDMQ3`). -/
theorem unbent_forged2
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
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
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
              W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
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
    (htorus_comb_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
        |ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide
          M₁ K m))
          (fun U ↦ domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) U) -
            domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide
              M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1)| ≤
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
  hoffB_hlfFree_of_combFixed_coldWallTower_and_signedDuhamel
    su2FaithfulCarrierRSGT R₀ hℓ hC_mgf hC_lin hM_ext hδ₀ huv_pos huv_le1
    hK_top hβ_top Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf htorus_comb_shift

/-- Verbatim unbent counterpart of `Forged3` (`htorus_comb_shift` `(R : ℝ) ^ 4` on `SDMQ3`). -/
theorem unbent_forged3
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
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
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
              W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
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
    (htorus_comb_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
        |ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide
          M₁ K m))
          (fun U ↦ domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) U) -
            domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide
              M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1)| ≤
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
  hoffB_hlfFree_of_combFixed_coldWallTower_and_signedDuhamel
    su2FaithfulCarrierRSGT R₀ hℓ hC_mgf hC_lin hM_ext hδ₀ huv_pos huv_le1
    hK_top hβ_top Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf htorus_comb_shift

/-- Verbatim unbent counterpart of `Forged4` (`hext_mgf` tilt `C_lin` on `SDMQ3`). -/
theorem unbent_forged4
    {ℓ_conf C_mgf C_dip C_lin C_cw M_ext δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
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
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
              W) 1
            (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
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
    (htorus_comb_shift : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁
        K m) 0 R,
        |ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide
          M₁ K m))
          (fun U ↦ domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
              (combFixedConfig4D (twoLoopTorusSide M₁ K m) U) -
            domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (twoLoopTorusSide
              M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0
                R W)
              (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1)| ≤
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
  hoffB_hlfFree_of_combFixed_coldWallTower_and_signedDuhamel
    su2FaithfulCarrierRSGT R₀ hℓ hC_mgf hC_lin hM_ext hδ₀ huv_pos huv_le1
    hK_top hβ_top Φ_ext hΦ_ext_meas hΦ_ext_bdd hsigned_gf hext_mgf htorus_comb_shift

end

end Aperanton.SecondOrderDuhamelMeanValueAndQuadraticCollarHoffB4DProbe
