/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockedWeightSchurExtraction4D

/-!
# Control `Forged4` for `Aperanton.BlockedWeightSchurExtraction4D`

Weakens `(ha : 0 < a)` to `(ha : 0 ≤ a)` in `schurCoarseMat_offDiag_exp_decay` (reflecting the
`a = 0` toron zero modes of `nonTreeHessMat`). Lean must refuse `ha` with a single application
type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.BlockedWeightSchurExtraction4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.BlockedWeightSchurExtraction4D

example {Nc : Fin 4 → ℕ} [inst : ∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 ≤ a)
    {ℓ₁ ℓ₂ : Link4D Nc} (hne : ℓ₁ ≠ ℓ₂) :
    |schurCoarseMat Nc a ℓ₁ ℓ₂| ≤
      (200 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) / nonTreeCoercivityConst a) *
        Real.exp (-nonTreeCTRate a * (torusPairDist4D ℓ₁.1 ℓ₂.1 : ℝ)) :=
  @schurCoarseMat_offDiag_exp_decay Nc inst a ha ℓ₁ ℓ₂ hne

end Aperanton.BlockedWeightSchurExtraction4DForged4
