/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-! # Negative Control `Forged2` for `Aperanton.CoupledSchurExitAndDressedHeatBath4D` -/

set_option autoImplicit false

namespace Aperanton.CoupledSchurExitAndDressedHeatBath4DForged2

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.UnboundedCold
open Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-- `Forged2`: Attempts to instantiate `faithfulFormB_of_coupledL1Exit_heatBath_gap` on
    `SONGroup 3` (`so3IsCompactConnectedSimpleLieGroup`), which lacks `[SimplyConnectedSpace]`. -/
theorem forged_so3_coupledL1_formB
    {d : ℕ} (F : FaithfulGaugeCarrier (SONGroup 3) d)
    {r₀ M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {β_target : ℝ}
    (hβt : betaUVFloor (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤ β_target)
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
    (hT_tube : ∀ m : ℕ, InCoupledL1SchurTube (SONGroup 3)
      so3IsCompactConnectedSimpleLieGroup r₀ β_target (T_exit m))
    (γ_exit : ℕ → ℝ) (hγ_nn : ∀ m : ℕ, 0 ≤ γ_exit m)
    (hlen_exit : ∀ m : ℕ,
      500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d : ℝ) * |(T_exit m).β_eff| +
            12 * (d : ℝ) * |(T_exit m).c_rect| +
            4 * cKpUV (SONGroup 3) so3IsCompactConnectedSimpleLieGroup) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap_exit : ∀ m : ℕ,
      1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d : ℝ) * |(T_exit m).β_eff| +
            12 * (d : ℝ) * |(T_exit m).c_rect| +
            4 * cKpUV (SONGroup 3) so3IsCompactConnectedSimpleLieGroup) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ_exit m)
    (hpoinc_half : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D M₀) → SONGroup 3) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ_exit m * gibbsVar (probHaar (SONGroup 3))
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar (SONGroup 3))
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f)
    (hpoinc_full : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D M₀) → SONGroup 3) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ_exit m * gibbsVar (probHaar (SONGroup 3))
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar (SONGroup 3))
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
              (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u) f) :
    UnboundedCold (swapDefect4D (SONGroup 3) F.wilsonPlaq) :=
  (faithfulFormB_of_coupledL1Exit_heatBath_gap (SONGroup 3)
    so3IsCompactConnectedSimpleLieGroup F hr₀ hβt hβc hδ_lo hδ_zero as has_len
    T_exit hT_side hT_splaq hT_tube γ_exit hγ_nn hlen_exit hgap_exit
    hpoinc_half hpoinc_full).2.2.2

end Aperanton.CoupledSchurExitAndDressedHeatBath4DForged2
