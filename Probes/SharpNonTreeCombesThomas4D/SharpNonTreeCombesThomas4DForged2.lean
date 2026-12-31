/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpNonTreeCombesThomas4D

/-!
# Negative Forgery 2 for `Aperanton.SharpNonTreeCombesThomas4D`

Refuses false frozen-face `[3, 11]` lower bound `3 * ∑ (φ i) ^ 2 ≤ quadFormMat` at `aBlockUV`.
-/

set_option autoImplicit false

namespace Aperanton.SharpNonTreeCombesThomas4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.SharpNonTreeCombesThomas4D

local instance instNeZeroBoxFullSNTCTForged2 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

theorem forged2_false_coercivity_three
    {L_c : ℕ} [NeZero L_c]
    (φ : Site4D (boxFull4D L_c) × CellNonTreeIdx → ℝ) :
    (3 : ℝ) * (∑ i : Site4D (boxFull4D L_c) × CellNonTreeIdx, (φ i) ^ 2) ≤
      quadFormMat (nonTreeHessMat (boxFull4D L_c) aBlockUV) φ := by
  have ha : (0 : ℝ) < aBlockUV := by change (0 : ℝ) < 8; norm_num
  exact quadFormMat_nonTreeHessMat_ge_sharpCoercivity (Nc := boxFull4D L_c) ha φ

end Aperanton.SharpNonTreeCombesThomas4DForged2
