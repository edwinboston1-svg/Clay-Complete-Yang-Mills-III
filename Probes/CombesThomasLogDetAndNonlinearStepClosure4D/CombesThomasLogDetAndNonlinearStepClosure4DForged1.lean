/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D

/-!
# Negative Control `Forged1` (Lattice-Measure `linkHaar4D` Control) for
`Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D`

Weakens the `linkHaar4D` `L¹` slack bound `η_l1 ≤ 1 / 5120` to `η_l1 ≤ 1 / 1280` when embedding
`GradedBudgetExitTube` into `InGeneralRangeCoupledExitTube`. Must fail with `LEAN_RC=1` (`errors=1`,
`warnings=0`, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.CombesThomasLogDetAndNonlinearStepClosure4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.KoteckyPreissSymanzikDress4D

local instance instNeZeroBoxHalf_ctld_f1 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

theorem forged1_weakened_linkHaar4D_graded_l1_budget
    (r₀ L : ℕ) [NeZero L] (hr₀ : 2 ≤ r₀)
    (B_Φ β_lo β_hi C_rect η_wrap η_l1 : ℝ)
    (hBΦ : 0 ≤ B_Φ) (hηw_nn : 0 ≤ η_wrap) (hηl1_nn : 0 ≤ η_l1)
    (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) r₀ B_Φ L)
    (hβ_lo : β_lo ≤ T.β_eff) (hβ_hi : T.β_eff ≤ β_hi) (hrect : |T.c_rect| ≤ C_rect)
    (hΦ : ∀ p : PatchLinkIdx r₀ → SUNGroup 3, |T.Φ_loc p| ≤ B_Φ)
    (hRw_h : ∀ U : Link4D (boxHalf4D L) → SUNGroup 3, |T.R_wrap_h U| ≤ η_wrap)
    (hRw_f : ∀ V : Link4D (boxFull4D L) → SUNGroup 3, |T.R_wrap_f V| ≤ 2 * η_wrap)
    (hElf_h : ∫ U, |T.E_lf_h U| ∂(linkHaar4D (SUNGroup 3) (boxHalf4D L)) ≤
      η_l1 * (T.z_half * dressedPartition4D (SUNGroup 3)
        (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq T.β_eff T.c_rect (boxHalf4D L)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U')))
    (hElf_f : ∫ V, |T.E_lf_f V| ∂(linkHaar4D (SUNGroup 3) (boxFull4D L)) ≤
      (2 * η_l1) * (T.z_half ^ 2 * dressedPartition4D (SUNGroup 3)
        (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq T.β_eff T.c_rect (boxFull4D L)
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V')))
    (hηw_le : η_wrap ≤ 1 / 2560)
    (hηl1_bad : η_l1 ≤ 1 / 1280) :
    InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
      r₀ B_Φ β_lo β_hi C_rect T :=
  (bareWilson_and_gradedBudget_to_exitTube (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) r₀ hr₀).2 L T
    (GradedBudgetExitTube.mk (G := SUNGroup 3) (F := sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
      (r₀ := r₀) (B_Φ := B_Φ) (β_lo := β_lo) (β_hi := β_hi) (C_rect := C_rect)
      (η_wrap := η_wrap) (η_l1 := η_l1) (T := T)
      hr₀ hBΦ hηw_nn hηl1_nn hβ_lo hβ_hi hrect hΦ hRw_h hRw_f hElf_h hElf_f)
    hηw_le hηl1_bad

end Aperanton.CombesThomasLogDetAndNonlinearStepClosure4DForged1
