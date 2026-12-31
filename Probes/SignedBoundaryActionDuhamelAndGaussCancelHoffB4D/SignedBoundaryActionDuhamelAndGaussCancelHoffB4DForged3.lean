/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

/-!
# Forged3 for `SignedBoundaryActionDuhamelAndGaussCancelHoffB4D` (`Wave 90`, `§9CS.6`)
Bends open hypothesis `hzero_gf` (`(R : ℝ) ^ 3` instead of `(R : ℝ) ^ 4`) on `SBAG3c`.
-/

set_option autoImplicit false

namespace Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4DForged3

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.StoppingDomainSmallFieldDuhamelAndShellMGF4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D
open Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4D

noncomputable section

theorem forged3_bent_hzero_gf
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
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 3) +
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
    su2FaithfulCarrierRSGT (C_dip := C_dip) (C_rem := C_rem) (C_cw :=
      C_cw) R₀ hℓ hC_mgf hC_lin hC_quad hM_ext hδ₀ huv_pos huv_le1
    hK_top hβ_top Φ_lin Φ_quad
    hΦ_lin_meas hΦ_quad_meas hΦ_lin_bdd hΦ_quad_bdd
    hzero_gf hvar_gf hext_mgf hcw_shift

end

end Aperanton.SignedBoundaryActionDuhamelAndGaussCancelHoffB4DForged3
