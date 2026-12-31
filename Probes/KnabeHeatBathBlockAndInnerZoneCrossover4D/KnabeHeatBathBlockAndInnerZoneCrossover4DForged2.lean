/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-! # Negative Control `Forged2` for `Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D` -/

set_option autoImplicit false

namespace Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4DForged2

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GradedBridgeReduction4D Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.UnboundedCold
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-- `Forged2`: Attempts to pass `SONGroup 3` (`so3IsCompactConnectedSimpleLieGroup`) into
    `faithfulFormB_of_generalRangeExit_and_knabe_gap`, which requires `[SimplyConnectedSpace]`. -/
theorem forged_so3_knabe_formB
    {d : ℕ} (F : FaithfulGaugeCarrier (SONGroup 3) d)
    {r₀ m_patch M₀ : ℕ} [NeZero M₀]
    (hr₀ : 2 ≤ r₀) (hrm : r₀ < m_patch) (hmM₀ : m_patch ≤ M₀)
    {B_Φ Γ_m : ℝ} (hBΦ : 0 ≤ B_Φ)
    (hγ₀_pos : 0 < Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ))
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (as : ℕ → List ℝ) (has_len : ∀ m : ℕ, (as m).length = m)
    (T_exit : ℕ → CoupledL1SchurTheory (SONGroup 3) r₀ M₀)
    (hT_side : ∀ m : ℕ, (T_exit m).sideTheory =
      GradedBridgeReduction4D.blockAlong (SONGroup 3) (continuous_charPlaq (SONGroup 3) F.rep)
        (as m) (GradedBridgeReduction4D.wilsonTheory (SONGroup 3)
          (continuous_charPlaq (SONGroup 3) F.rep)
          (faithfulTwoLoopBetaSchedule F β_cross δβ m)))
    (hT_splaq : ∀ m : ℕ, (T_exit m).s_plaq = F.wilsonPlaq)
    (hΦ_bd : ∀ (m : ℕ) (p : PatchLinkIdx r₀ → SONGroup 3), |(T_exit m).Φ_loc p| ≤ B_Φ)
    (hRw_h_bd : ∀ (m : ℕ) (U : Link4D (boxHalf4D M₀) → SONGroup 3),
      |(T_exit m).R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ (m : ℕ) (V : Link4D (boxFull4D M₀) → SONGroup 3),
      |(T_exit m).R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_l1 : ∀ m : ℕ,
      ∫ U, |(T_exit m).E_lf_h U| ∂(linkHaar4D (SONGroup 3) (boxHalf4D M₀)) ≤
        (1 / 5120 : ℝ) * ((T_exit m).z_half *
          dressedPartition4D (SONGroup 3) (T_exit m).s_plaq (T_exit m).β_eff (T_exit m).c_rect
            (boxHalf4D M₀)
            (fun U' ↦ localPatchAction4D (T_exit m).Φ_loc U' + (T_exit m).R_wrap_h U')))
    (hElf_f_l1 : ∀ m : ℕ,
      ∫ V, |(T_exit m).E_lf_f V| ∂(linkHaar4D (SONGroup 3) (boxFull4D M₀)) ≤
        (1 / 2560 : ℝ) * ((T_exit m).z_half ^ 2 *
          dressedPartition4D (SONGroup 3) (T_exit m).s_plaq (T_exit m).β_eff (T_exit m).c_rect
            (boxFull4D M₀)
            (fun V' ↦ localPatchAction4D (T_exit m).Φ_loc V' + (T_exit m).R_wrap_f V')))
    (hlen_exit : ∀ m : ℕ,
      500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d : ℝ) * |(T_exit m).β_eff| +
            12 * (d : ℝ) * |(T_exit m).c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap_exit : ∀ m : ℕ,
      1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d : ℝ) * |(T_exit m).β_eff| +
            12 * (d : ℝ) * |(T_exit m).c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ))
    (hpatch_half : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxHalf4D M₀)) (ω : Link4D (boxHalf4D M₀) → SONGroup 3)
        {g : (dressedCubePatch4D m_patch x₀ → SONGroup 3) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg →
        Γ_m * gibbsVar (probHaar (SONGroup 3))
            (fun σ : dressedCubePatch4D m_patch x₀ → SONGroup 3 ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar (SONGroup 3))
            (fun σ : dressedCubePatch4D m_patch x₀ → SONGroup 3 ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g)
    (hpatch_full : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxFull4D M₀)) (ω : Link4D (boxFull4D M₀) → SONGroup 3)
        {g : (dressedCubePatch4D m_patch x₀ → SONGroup 3) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg →
        Γ_m * gibbsVar (probHaar (SONGroup 3))
            (fun σ : dressedCubePatch4D m_patch x₀ → SONGroup 3 ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar (SONGroup 3))
            (fun σ : dressedCubePatch4D m_patch x₀ → SONGroup 3 ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g) :
    UnboundedCold (swapDefect4D (SONGroup 3) F.wilsonPlaq) :=
  (faithfulFormB_of_generalRangeExit_and_knabe_gap (SONGroup 3)
    so3IsCompactConnectedSimpleLieGroup F hr₀ hrm hmM₀ hBΦ hγ₀_pos hβc hδ_lo hδ_zero
    as has_len T_exit hT_side hT_splaq hΦ_bd hRw_h_bd hRw_f_bd hElf_h_l1 hElf_f_l1
    hlen_exit hgap_exit hpatch_half hpatch_full).2.2.2.2.2

end Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4DForged2
