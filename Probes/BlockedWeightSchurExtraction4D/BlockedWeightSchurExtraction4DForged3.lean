/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockedWeightSchurExtraction4D

/-!
# Control `Forged3` for `Aperanton.BlockedWeightSchurExtraction4D`

Keeps the `≤` head and claims the tightened checkerboard Schur bound
`quadFormMat (schurCoarseMat (boxFull4D L_c) aBlockUV) (checkerboardMode4D L_c) ≤ (1 / 3) * ...`
from `(checkerboardMode4D_schur_le_two_thirds_plaq L_c).2.1`, whose proved factor is `2 / 3`.
Lean must refuse with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.BlockedWeightSchurExtraction4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D

local instance instNeZeroBoxFull4D_fg3 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

example (L_c : ℕ) [NeZero L_c] :
    quadFormMat (schurCoarseMat (boxFull4D L_c) aBlockUV) (checkerboardMode4D L_c) ≤
      (1 / 3 : ℝ) * coarsePlaqQuad (boxFull4D L_c) (checkerboardMode4D L_c) :=
  (checkerboardMode4D_schur_le_two_thirds_plaq L_c).2.1

end Aperanton.BlockedWeightSchurExtraction4DForged3
