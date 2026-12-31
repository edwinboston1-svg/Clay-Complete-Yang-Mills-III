/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpNonTreeCombesThomas4D

/-!
# Negative Forgery 3 for `Aperanton.SharpNonTreeCombesThomas4D`

Refuses `0 ≤ a` (`a = 0` toron zero-mode) in `scaled_nonTreeHessMat_inv_sharp_decay`.
-/

set_option autoImplicit false

namespace Aperanton.SharpNonTreeCombesThomas4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.SharpNonTreeCombesThomas4D

local instance instNeZeroBoxFullSNTCTForged3 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

theorem forged3_allow_zero_stiffness
    {L_c : ℕ} [NeZero L_c] {a β : ℝ} (ha_nn : 0 ≤ a) (hβ : 0 < β) :
    IsUnit (β • nonTreeHessMat (boxFull4D L_c) a).det ∧
    ∀ i j : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      |((β • nonTreeHessMat (boxFull4D L_c) a)⁻¹) i j| ≤
        (2 / (β * sharpNonTreeCoercivityConst a)) *
          Real.exp (-sharpNonTreeCTRate a * cellInfDist (boxFull4D L_c) i j) :=
  scaled_nonTreeHessMat_inv_sharp_decay (Nc := boxFull4D L_c) ha_nn hβ

end Aperanton.SharpNonTreeCombesThomas4DForged3
