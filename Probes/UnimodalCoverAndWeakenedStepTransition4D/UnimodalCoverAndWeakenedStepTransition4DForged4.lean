/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UnimodalCoverAndWeakenedStepTransition4D

/-!
# Forged Control 4 for `Aperanton.UnimodalCoverAndWeakenedStepTransition4D`

Attempts to pass `SONGroup 3` (`SO(3)`) into `[SimplyConnectedSpace G]` in
`unimodal_weakenedInterface_unboundedCold_weld`. Must fail with `LEAN_RC=1` and a single `failed to
synthesize instance of type class SimplyConnectedSpace (SONGroup 3)` error with zero `?m`
metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.UnimodalCoverAndWeakenedStepTransition4D

open Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.DressedBlockedTheory4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold
open Aperanton.UnimodalCoverAndWeakenedStepTransition4D

private instance instNeZeroBoxHalfUMST4 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullUMST4 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

theorem forged4_so3_passed_to_simply_connected_unimodal_weld
    {d : ℕ} (F : FaithfulGaugeCarrier (SONGroup 3) d)
    (hum : UnimodalOnCover (MonoidHom.id (SONGroup 3)) F.wilsonPlaq)
    {r₀ M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {r_chart B_Φ C_rect c₁ β_floor β_target B_start γ₀ : ℝ}
    (hr_pos : 0 < r_chart)
    (hr_chart : r_chart ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hBΦ : 0 ≤ B_Φ) (hCr : 0 ≤ C_rect) (hc₁ : 0 < c₁)
    (hwin_width : (3 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_target - β_floor)
    (hβ_fl_nn : 0 ≤ β_floor) (hγ₀_nn : 0 ≤ γ₀)
    (hlen : 500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * (d : ℝ) * β_target + 12 * (d : ℝ) * C_rect + B_Φ) * (M₀ : ℝ) ^ 3) ≤
      (M₀ : ℝ))
    (hgap_scale : 1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * (d : ℝ) * β_target + 12 * (d : ℝ) * C_rect + B_Φ) * (M₀ : ℝ) ^ 3) /
      (M₀ : ℝ) ≤ γ₀)
    (htraj : ∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ (S_seq : ℕ → GradedBridgeReduction4D.SideTheory (SONGroup 3)) (β_seq a_seq : ℕ → ℝ),
        S_seq 0 = GradedBridgeReduction4D.wilsonTheory (SONGroup 3) F.continuous_wilsonPlaq β_bare ∧
        β_seq 0 = β_bare ∧
        (∀ k : ℕ, β_target < β_seq k →
          0 < a_seq k ∧
          S_seq (k + 1) = GradedBridgeReduction4D.blockTheory (SONGroup 3) F.continuous_wilsonPlaq
            (a_seq k) (S_seq k) ∧
          (1 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_seq k - β_seq (k + 1) ∧
          β_seq k - β_seq (k + 1) ≤ (3 / 2 : ℝ) * c₁ * Real.log 2) ∧
        (∀ k : ℕ, (∀ j < k, β_target < β_seq j) →
          WeakenedStepRecordAt (SONGroup 3) F r₀ B_Φ C_rect (1 / 2560) (1 / 5120) M₀ (S_seq k)
            (β_seq k)))
    (hpoinc_win : ∀ (β c_r : ℝ) (Φ : (PatchLinkIdx r₀ → SONGroup 3) → ℝ),
      ExitWindowAt β_floor β_target β → |c_r| ≤ C_rect →
      Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ {f : (Link4D (boxHalf4D M₀) → SONGroup 3) → ℝ} {Kf : ℝ},
          Aperanton.Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ₀ * gibbsVar (probHaar (SONGroup 3))
              (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq β c_r Φ τ u) f ≤
            heatBathDirichlet (probHaar (SONGroup 3))
              (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq β c_r Φ τ u) f) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∀ {f : (Link4D (boxFull4D M₀) → SONGroup 3) → ℝ} {Kf : ℝ},
          Aperanton.Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ₀ * gibbsVar (probHaar (SONGroup 3))
              (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq β c_r Φ τ u) f ≤
            heatBathDirichlet (probHaar (SONGroup 3))
              (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq β c_r Φ τ u) f)) :
    (∀ g : SONGroup 3,
      faithfulOnto F g ∉ expBall (faithfulRange F) (isClosed_faithfulRange F) r_chart →
      ¬ IsLocalMax F.wilsonPlaq g) ∧
    (∀ β_bare : ℝ, max B_start β_floor ≤ β_bare →
      ∃ k_star : ℕ,
        swapDefect4D (SONGroup 3) F.wilsonPlaq β_bare (2 ^ k_star * M₀) ≤ 1 / 80 ∧
        cubicDefect (SONGroup 3) F.rep β_bare (8 * (2 ^ k_star * M₀)) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D (SONGroup 3) F.wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SONGroup 3) F.rep) ∧
    SimplyConnectedSpace (SUNGroup 2) ∧
    SimplyConnectedSpace (SUNGroup 3) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    ¬ UnimodalOnCover (MonoidHom.id (SUNGroup 5))
        (sunFaithfulGaugeCarrier 5 (by decide)).wilsonPlaq :=
  unimodal_weakenedInterface_unboundedCold_weld (SONGroup 3)
    (d := d) F hum (r₀ := r₀) (M₀ := M₀) hr₀
    (r_chart := r_chart) (B_Φ := B_Φ) (C_rect := C_rect) (c₁ := c₁)
    (β_floor := β_floor) (β_target := β_target) (B_start := B_start) (γ₀ := γ₀)
    hr_pos hr_chart hBΦ hCr hc₁ hwin_width hβ_fl_nn hγ₀_nn hlen hgap_scale htraj hpoinc_win

end Aperanton.Probes.UnimodalCoverAndWeakenedStepTransition4D
