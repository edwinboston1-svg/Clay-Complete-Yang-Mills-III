/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedCollarAndLatticeAF4D

set_option autoImplicit false

namespace Aperanton.UVCurvedCollarAndLatticeAF4DForged4

open Matrix Finset
open Aperanton.DressedBlockedTheory4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.UVCurvedCollarAndLatticeAF4D

/-- Forged4: weakens strict coercivity `0 < c_min` to `0 ≤ c_min` (`hc_bad`) in
    `schurBndMat_coercive_and_quadForm_split`. Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_schur_zero_coercivity
    (Q : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) (hQ : Q.IsHermitian)
    {c_min : ℝ} (hc_bad : 0 ≤ c_min)
    (hcoerc : ∀ z : Unit ⊕ Unit → ℝ,
      c_min * (∑ k : Unit ⊕ Unit, (z k) ^ 2) ≤ quadFormMat Q z) :
    IsUnit (blockQuadII Q).det :=
  (schurBndMat_coercive_and_quadForm_split Q hQ (c_min := c_min) hc_bad hcoerc).2.2.1

end Aperanton.UVCurvedCollarAndLatticeAF4DForged4
