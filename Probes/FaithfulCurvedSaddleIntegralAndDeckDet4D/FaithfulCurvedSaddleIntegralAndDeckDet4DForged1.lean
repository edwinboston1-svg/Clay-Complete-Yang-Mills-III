/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D

/-!
# Negative Forgery 1 for `Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D`

Refuses weakened `linkHaar4D` `L¹` half-box remainder `1 / 1280` where `1 / 5120` is required.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.KoteckyPreissSymanzikDress4D

local instance instNeZeroBoxHalfFCSIForged1 (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxHalf4D M₀ μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

local instance instNeZeroBoxFullFCSIForged1 (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxFull4D M₀ μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

theorem forged1_weakened_linkHaar_half_l1
    (h3 : 2 ≤ 3) (r₀ : ℕ) (B_Φ β_lo β_hi C_rect : ℝ) {M₀ : ℕ} [NeZero M₀]
    (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3 (sunFaithfulGaugeCarrier 3 h3) r₀ B_Φ M₀)
    (hr₀ : 2 ≤ r₀) (hBΦ : 0 ≤ B_Φ)
    (hβ_lo : β_lo ≤ T.β_eff) (hβ_hi : T.β_eff ≤ β_hi) (hrect : |T.c_rect| ≤ C_rect)
    (hΦ_bd : ∀ p : PatchLinkIdx r₀ → SUNGroup 3, |T.Φ_loc p| ≤ B_Φ)
    (hRw_h : ∀ U : Link4D (boxHalf4D M₀) → SUNGroup 3, |T.R_wrap_h U| ≤ 1 / 2560)
    (hRw_f : ∀ V : Link4D (boxFull4D M₀) → SUNGroup 3, |T.R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_bad : ∫ U, |T.E_lf_h U| ∂(linkHaar4D (SUNGroup 3) (boxHalf4D M₀)) ≤
      (1 / 1280 : ℝ) *
        (T.z_half * dressedPartition4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq
          T.β_eff T.c_rect (boxHalf4D M₀)
          (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U')))
    (hElf_f : ∫ V, |T.E_lf_f V| ∂(linkHaar4D (SUNGroup 3) (boxFull4D M₀)) ≤
      (1 / 2560 : ℝ) *
        (T.z_half ^ 2 * dressedPartition4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq
          T.β_eff T.c_rect (boxFull4D M₀)
          (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V'))) :
    InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3)
      r₀ B_Φ β_lo β_hi C_rect T :=
  InGeneralRangeCoupledExitTube.mk (G := SUNGroup 3) (F := sunFaithfulGaugeCarrier 3 h3)
    (r₀ := r₀) (B_Φ := B_Φ) (β_lo := β_lo) (β_hi := β_hi) (C_rect := C_rect) (M₀ := M₀) (T := T)
    hr₀ hBΦ hβ_lo hβ_hi hrect hΦ_bd hRw_h hRw_f hElf_h_bad hElf_f

end Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4DForged1
