/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockHessianDecay4D

/-!
# Control `Forged2` for `Aperanton.IntraBlockHessianDecay4D`

The decay of the inverse (`nonTreeHessMat_inv_exp_decay`, row `HD3`, the probe's `K3`) with one
bent piece: `0 ≤ a` is supplied where the theorem asks for `0 < a`. The claim is false at
`a = 0`, where the determinant is zero (`exists_toron_zero_mode_at_a_zero`). Lean must refuse
the argument `ha` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockHessianDecay4DForged2

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D

theorem forged2_decay_of_the_inverse_at_nonnegative_sharpness
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) :
    IsUnit (β • nonTreeHessMat Nc a).det ∧
    ∀ x y : Site4D Nc × CellNonTreeIdx,
      |(β • nonTreeHessMat Nc a)⁻¹ x y| ≤
        (2 / (β * nonTreeCoercivityConst a)) *
          Real.exp (-nonTreeCTRate a * cellInfDist Nc x y) :=
  nonTreeHessMat_inv_exp_decay ha hβ

end Aperanton.IntraBlockHessianDecay4DForged2
