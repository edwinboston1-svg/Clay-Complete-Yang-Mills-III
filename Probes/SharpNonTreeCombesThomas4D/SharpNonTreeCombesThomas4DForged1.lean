/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpNonTreeCombesThomas4D

/-!
# Negative Forgery 1 for `Aperanton.SharpNonTreeCombesThomas4D`

Refuses `0 ≤ δ` (`δ = 0`) in `symm_natDist_range_one_inv_exp_decay`.
-/

set_option autoImplicit false

namespace Aperanton.SharpNonTreeCombesThomas4DForged1

open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.SharpNonTreeCombesThomas4D

theorem forged1_zero_delta
    {I : Type*} [Fintype I] [DecidableEq I]
    (dNat : I → I → ℕ)
    (hd_self : ∀ x : I, dNat x x = 0)
    (hd_symm : ∀ x y : I, dNat x y = dNat y x)
    (hd_tri : ∀ x y z : I, dNat x z ≤ dNat x y + dNat y z)
    (H : Matrix I I ℝ) (hH_symm : ∀ i j : I, H i j = H j i)
    {c_lo c_hi δ κ : ℝ} (hc_lo : 0 < c_lo)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ c_lo) (hκ : 0 ≤ κ)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H v)
    (hub : ∀ v : I → ℝ, quadFormMat H v ≤ c_hi * (∑ i : I, (v i) ^ 2))
    (hrange : ∀ i j : I, 1 < dNat i j → H i j = 0)
    (hκ_cond : (Real.cosh κ - 1) * (c_hi - c_lo) ≤ 2 * (c_lo - δ)) :
    IsUnit H.det ∧
    ∀ x y : I, |H⁻¹ x y| ≤ (1 / δ) * Real.exp (-κ * (dNat x y : ℝ)) :=
  symm_natDist_range_one_inv_exp_decay dNat hd_self hd_symm hd_tri H hH_symm
    hc_lo hδ_nn hδ_le hκ hco hub hrange hκ_cond

end Aperanton.SharpNonTreeCombesThomas4DForged1
