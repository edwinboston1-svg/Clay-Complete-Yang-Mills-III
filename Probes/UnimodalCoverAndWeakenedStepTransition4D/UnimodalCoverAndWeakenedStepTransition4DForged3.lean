/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UnimodalCoverAndWeakenedStepTransition4D

/-!
# Forged Control 3 for `Aperanton.UnimodalCoverAndWeakenedStepTransition4D`

Weakens `(hc₁ : 0 < c₁)` to `(hc₁_bad : 0 ≤ c₁)` in `weakenedInterface_firstCrossing_into_exitTube`
(reflecting zero asymptotic-freedom drift `c₁ = 0` as in abelian `U(1)`). Must fail with `LEAN_RC=1`
and a single `Application type mismatch` error with zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.UnimodalCoverAndWeakenedStepTransition4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.UnimodalCoverAndWeakenedStepTransition4D

theorem forged3_zero_oneLoop_slope_in_firstCrossing
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect c₁ β_floor β_target β_bare : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hCr : 0 ≤ C_rect) (hc₁_bad : 0 ≤ c₁)
    (hwin_width : (3 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_target - β_floor)
    (hβ_bare_nn : 0 ≤ β_bare) (hβ_bare_fl : β_floor ≤ β_bare)
    (M₀ : ℕ) [NeZero M₀]
    (S_seq : ℕ → GradedBridgeReduction4D.SideTheory G)
    (β_seq a_seq : ℕ → ℝ)
    (hS0 : S_seq 0 = GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare)
    (hβ0 : β_seq 0 = β_bare)
    (hstep : ∀ k : ℕ, β_target < β_seq k →
      0 < a_seq k ∧
      S_seq (k + 1) =
        GradedBridgeReduction4D.blockTheory G F.continuous_wilsonPlaq (a_seq k) (S_seq k) ∧
      (1 / 2 : ℝ) * c₁ * Real.log 2 ≤ β_seq k - β_seq (k + 1) ∧
      β_seq k - β_seq (k + 1) ≤ (3 / 2 : ℝ) * c₁ * Real.log 2)
    (hrec_at : ∀ k : ℕ, (∀ j < k, β_target < β_seq j) →
      WeakenedStepRecordAt G F r₀ B_Φ C_rect (1 / 2560) (1 / 5120) M₀ (S_seq k) (β_seq k)) :
    ∃ (k_star : ℕ) (T_exit : CoupledL1SchurTheory G r₀ M₀),
      (∀ j < k_star, β_target < β_seq j) ∧
      ExitWindowAt β_floor β_target (β_seq k_star) ∧
      (k_star : ℝ) ≤ max 0 ((β_bare - β_target) / ((1 / 2 : ℝ) * c₁ * Real.log 2)) + 1 ∧
      T_exit.sideTheory = S_seq k_star ∧
      T_exit.s_plaq = F.wilsonPlaq ∧
      T_exit.β_eff = β_seq k_star ∧
      MandatoryCoverWrappingExitTube G r₀ (max (|β_floor|) (|β_target|)) C_rect B_Φ T_exit ∧
      swapDefect4D G F.wilsonPlaq β_bare (2 ^ k_star * M₀) =
        GradedBridgeReduction4D.theoryDefect G T_exit.sideTheory M₀ :=
  weakenedInterface_firstCrossing_into_exitTube G F
    (r₀ := r₀) hr₀ (B_Φ := B_Φ) (C_rect := C_rect) (c₁ := c₁)
    (β_floor := β_floor) (β_target := β_target) (β_bare := β_bare)
    hBΦ hCr hc₁_bad hwin_width hβ_bare_nn hβ_bare_fl M₀ S_seq β_seq a_seq hS0 hβ0 hstep hrec_at

end Aperanton.Probes.UnimodalCoverAndWeakenedStepTransition4D
