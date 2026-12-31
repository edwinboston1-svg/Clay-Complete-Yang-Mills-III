/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientMonopoleAndTwistDecoupling4D

/-!
# Control `Forged3` for `Aperanton.QuotientMonopoleAndTwistDecoupling4D`

Bends the partition-of-unity hypothesis `∑ z : Z, w p z = 1` of `telescopic_prod_sum_mismatch_le`
to `hw_bad : ∀ p : P, ∑ z : Z, w p z = 2` (if `∑ z, w p z = 2`, the `|P|`-fold product grows as
`2^{|P|}`). Lean must refuse the argument `hw_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientMonopoleAndTwistDecoupling4DForged3

open Aperanton.QuotientMonopoleAndTwistDecoupling4D

theorem forged3_telescopic_mismatch_with_sum_two_instead_of_one
    {P Z : Type*} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (w : P → Z → ℝ)
    (hw_nn : ∀ (p : P) (z : Z), 0 ≤ w p z)
    (hw_bad : ∀ p : P, ∑ z : Z, w p z = 2)
    (S : Finset P) (z₀ : P → Z) {ε : ℝ} (hε : 0 ≤ ε)
    (hw_off : ∀ p ∈ S, ∀ z : Z, z ≠ z₀ p → w p z ≤ ε) :
    (∑ ω ∈ Finset.univ.filter (fun ω : P → Z ↦ ∃ p ∈ S, ω p ≠ z₀ p),
      ∏ p : P, w p (ω p)) ≤
      (S.card : ℝ) * (Fintype.card Z : ℝ) * ε :=
  telescopic_prod_sum_mismatch_le w hw_nn hw_bad S z₀ hε hw_off

end Aperanton.QuotientMonopoleAndTwistDecoupling4DForged3
