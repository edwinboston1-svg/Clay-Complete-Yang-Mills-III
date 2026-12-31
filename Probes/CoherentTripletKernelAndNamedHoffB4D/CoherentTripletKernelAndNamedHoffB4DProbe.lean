/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoherentTripletKernelAndNamedHoffB4D

/-!
# Probe for `Aperanton.CoherentTripletKernelAndNamedHoffB4D` (`Wave 94`, `§9CX.4`--`§9CX.8`)
Exercises `CTKN1`--`CTKN4` kept whole on `SU2Group` and `SUNGroup 3` plus verbatim unbent copies
`unbent_forged1`--`unbent_forged4` (`0` `: True`).
-/

set_option autoImplicit false

namespace Aperanton.CoherentTripletKernelAndNamedHoffB4DProbe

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
open Aperanton.RetypedColdWallAndCoherentBoundaryKernelHoffB4D
open Aperanton.CoherentTripletKernelAndNamedHoffB4D

noncomputable section

theorem probe_ctkn1_ctkn4_su2_su3 (β δ₀ : ℝ) :
    (∀ (g h : Site4D (cube4 16) → SU2Group) (W : Link4D (cube4 16) → SU2Group),
      namedCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β δ₀ 16 2
        (gaugeTransform4D g (1 : Link4D (cube4 16) → SU2Group)) = 0 ∧
      domCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16 2
        (torusInfBall4D 16 0 2) (gaugeTransform4D h W) =
        domCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16 2
          (torusInfBall4D 16 0 2) W) ∧
    (∀ (g : Site4D (cube4 16) → SUNGroup 3),
      namedCoherentTripletInduced4D (SUNGroup 3) sbagSu3Carrier.wilsonPlaq β δ₀ 16 2
        (gaugeTransform4D g (1 : Link4D (cube4 16) → SUNGroup 3)) = 0) ∧
    (∀ {B_unif : ℝ} (W : Link4D (cube4 16) → SU2Group),
      0 < β → 0 ≤ B_unif →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16
          (torusInfBall4D 16 0 2) 1 W t
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq 16
            (torusInfBall4D 16 0 2) 1 W)| ≤ B_unif / β) →
      |domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16
          (torusInfBall4D 16 0 2) (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) W -
        domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq β 16
          (torusInfBall4D 16 0 2) (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1| ≤
        B_unif) :=
  ctkn_su2_su3_pureGauge_zero_and_supFoil_checks β δ₀

/-- Verbatim unbent counterpart of `Forged1` (`hzero_gf` `(R : ℝ) ^ 4` on `CTKN3`). -/
theorem unbent_forged1
    {ℓ_conf C_mgf C_zero C_rem C_ind C_cw M_trip δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_ind : 0 ≤ C_ind) (hC_cw : 0 ≤ C_cw) (hM_trip : 1 ≤ M_trip)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hzero_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
          (twoLoopTorusSide M₁ K m)
          (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_zero / ((β_sc m) ^ 2 * (R : ℝ) ^ 4))
    (hrem_trip : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
                W) 1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W)) -
          duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
                W) 1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_rem / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_ind / (β_sc m * (R : ℝ) ^ 4)) *
              namedCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
                δ₀ (twoLoopTorusSide M₁ K m) R W)
    (htrip_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
            (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((su2FaithfulCarrierRSGT.c_R * C_mgf)⁻¹ * C_ind) *
            namedCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
              δ₀ (twoLoopTorusSide M₁ K m) R W))) ≤ M_trip)
    (hcw_retyped : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1 -
          fieldMean su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq)| ≤
          C_cw / (R : ℝ) ^ 4) :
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
  hoffB_hlfFree_of_namedCoherentTripletInduced
    su2FaithfulCarrierRSGT (C_zero := C_zero) (C_rem := C_rem) (C_cw := C_cw)
    R₀ hℓ hC_mgf hC_ind hC_cw hM_trip hδ₀ huv_pos huv_le1
    hK_top hβ_top hzero_gf hrem_trip htrip_mgf hcw_retyped

/-- Verbatim unbent counterpart of `Forged2` (`hrem_trip` `(R : ℝ) ^ 4` on `CTKN3`). -/
theorem unbent_forged2
    {ℓ_conf C_mgf C_zero C_rem C_ind C_cw M_trip δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_ind : 0 ≤ C_ind) (hC_cw : 0 ≤ C_cw) (hM_trip : 1 ≤ M_trip)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hzero_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
          (twoLoopTorusSide M₁ K m)
          (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_zero / ((β_sc m) ^ 2 * (R : ℝ) ^ 4))
    (hrem_trip : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
                W) 1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W)) -
          duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
                W) 1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_rem / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_ind / (β_sc m * (R : ℝ) ^ 4)) *
              namedCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
                δ₀ (twoLoopTorusSide M₁ K m) R W)
    (htrip_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
            (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((su2FaithfulCarrierRSGT.c_R * C_mgf)⁻¹ * C_ind) *
            namedCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
              δ₀ (twoLoopTorusSide M₁ K m) R W))) ≤ M_trip)
    (hcw_retyped : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1 -
          fieldMean su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq)| ≤
          C_cw / (R : ℝ) ^ 4) :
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
  hoffB_hlfFree_of_namedCoherentTripletInduced
    su2FaithfulCarrierRSGT (C_zero := C_zero) (C_rem := C_rem) (C_cw := C_cw)
    R₀ hℓ hC_mgf hC_ind hC_cw hM_trip hδ₀ huv_pos huv_le1
    hK_top hβ_top hzero_gf hrem_trip htrip_mgf hcw_retyped

/-- Verbatim unbent counterpart of `Forged3` (`htrip_mgf` rate `C_ind` on `CTKN3`). -/
theorem unbent_forged3
    {ℓ_conf C_mgf C_zero C_rem C_ind C_cw M_trip δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_ind : 0 ≤ C_ind) (hC_cw : 0 ≤ C_cw) (hM_trip : 1 ≤ M_trip)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hzero_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
          (twoLoopTorusSide M₁ K m)
          (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_zero / ((β_sc m) ^ 2 * (R : ℝ) ^ 4))
    (hrem_trip : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
                W) 1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W)) -
          duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
                W) 1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_rem / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_ind / (β_sc m * (R : ℝ) ^ 4)) *
              namedCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
                δ₀ (twoLoopTorusSide M₁ K m) R W)
    (htrip_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
            (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((su2FaithfulCarrierRSGT.c_R * C_mgf)⁻¹ * C_ind) *
            namedCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
              δ₀ (twoLoopTorusSide M₁ K m) R W))) ≤ M_trip)
    (hcw_retyped : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1 -
          fieldMean su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq)| ≤
          C_cw / (R : ℝ) ^ 4) :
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
  hoffB_hlfFree_of_namedCoherentTripletInduced
    su2FaithfulCarrierRSGT (C_zero := C_zero) (C_rem := C_rem) (C_cw := C_cw)
    R₀ hℓ hC_mgf hC_ind hC_cw hM_trip hδ₀ huv_pos huv_le1
    hK_top hβ_top hzero_gf hrem_trip htrip_mgf hcw_retyped

/-- Verbatim unbent counterpart of `Forged4` (`hcw_retyped` `(R : ℝ) ^ 4` on `CTKN3`). -/
theorem unbent_forged4
    {ℓ_conf C_mgf C_zero C_rem C_ind C_cw M_trip δ₀ δ_uv : ℝ} (R₀ : ℕ)
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf)
    (hC_ind : 0 ≤ C_ind) (hC_cw : 0 ≤ C_cw) (hM_trip : 1 ≤ M_trip)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hzero_gf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
          (twoLoopTorusSide M₁ K m)
          (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) 1
          (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
          (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
          (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_zero / ((β_sc m) ^ 2 * (R : ℝ) ^ 4))
    (hrem_trip : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) t
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
                W) 1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W)) -
          duhamelDomCov SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W) 0
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0)
            (domBdryActionDiff4D su2FaithfulCarrierRSGT.wilsonPlaq (twoLoopTorusSide M₁ K m)
              (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R
                W) 1 (combFixedConfig4D (twoLoopTorusSide M₁ K m) W))| ≤
          C_rem / ((β_sc m) ^ 2 * (R : ℝ) ^ 4) +
            (C_ind / (β_sc m * (R : ℝ) ^ 4)) *
              namedCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
                δ₀ (twoLoopTorusSide M₁ K m) R W)
    (htrip_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
            (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((su2FaithfulCarrierRSGT.c_R * C_mgf)⁻¹ * C_ind) *
            namedCoherentTripletInduced4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
              δ₀ (twoLoopTorusSide M₁ K m) R W))) ≤ M_trip)
    (hcw_retyped : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      max R₀ 1 < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
        (twoLoopTorusSide M₁ K m) 0 R,
        |domCondExpect SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (roughStopDom su2FaithfulCarrierRSGT.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq 0) 1 -
          fieldMean su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq)| ≤
          C_cw / (R : ℝ) ^ 4) :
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
  hoffB_hlfFree_of_namedCoherentTripletInduced
    su2FaithfulCarrierRSGT (C_zero := C_zero) (C_rem := C_rem) (C_cw := C_cw)
    R₀ hℓ hC_mgf hC_ind hC_cw hM_trip hδ₀ huv_pos huv_le1
    hK_top hβ_top hzero_gf hrem_trip htrip_mgf hcw_retyped

end

end Aperanton.CoherentTripletKernelAndNamedHoffB4DProbe
