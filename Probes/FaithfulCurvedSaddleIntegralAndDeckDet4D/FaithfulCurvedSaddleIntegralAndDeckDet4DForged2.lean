/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D

/-!
# Negative Forgery 2 for `Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D`

Refuses weakened torus side `2 ≤ L_c` where `3 ≤ L_c` is required for non-wrapping deck splitting.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D

local instance instNeZeroBoxHalfFCSIForged2 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L_c μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instNeZeroBoxFullFCSIForged2 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

theorem forged2_self_wrapping_lc_two
    {L_c : ℕ} [NeZero L_c] (hLc_bad : 2 ≤ L_c) (d_G : ℕ)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) :
    0 < multidimGaussZ (β • nonTreeHessMat (boxHalf4D L_c) aBlockUV + m • 1) ∧
    0 < multidimGaussZ (β • nonTreeHessMat (boxFull4D L_c) aBlockUV + m • 1) ∧
    |(d_G : ℝ) *
        (2 * Real.log (multidimGaussZ (β • nonTreeHessMat (boxHalf4D L_c) aBlockUV + m • 1)) -
          Real.log (multidimGaussZ (β • nonTreeHessMat (boxFull4D L_c) aBlockUV + m • 1)))| ≤
      (d_G : ℝ) *
        (3200000 * (β * sharpNonTreeUpperConst aBlockUV + m) /
          (β * sharpNonTreeCoercivityConst aBlockUV + m)) *
        (L_c : ℝ) ^ 4 * Real.exp (-sharpNonTreeCTRate aBlockUV * ((L_c - 1 : ℕ) : ℝ)) := by
  have ha : (0 : ℝ) < aBlockUV := by change (0 : ℝ) < 8; norm_num
  exact sharp_doubled_cover_nonTreeHess_log_det_diff_le (L_c := L_c)
    hLc_bad d_G (a := aBlockUV) (β := β) (m := m) ha hβ hm

end Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4DForged2
