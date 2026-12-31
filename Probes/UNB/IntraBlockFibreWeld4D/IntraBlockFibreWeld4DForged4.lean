/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockFibreWeld4D

/-!
# Control `Forged4` for `Aperanton.IntraBlockFibreWeld4D`

The probe's `K4` with one bent piece: the lower bound of the quadratic form is supplied with
`0 ≤ c_min` where `gaussian_multidim_integral_eq_det` asks for `0 < c_min`. The claim is false:
the zero matrix satisfies every other hypothesis at `c_min = 0`, and its determinant is not
positive. Lean must refuse the argument `hc_bad` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockFibreWeld4DForged4

open Matrix Finset
open Aperanton Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D

theorem forged4_positive_determinant_without_a_positive_lower_bound
    (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsHermitian) {c_min : ℝ} (hc_bad : 0 ≤ c_min)
    (hcoerc : ∀ v : Fin n → ℝ, c_min * (∑ i : Fin n, (v i) ^ 2) ≤ quadFormMat Q v) :
    0 < Q.det :=
  (gaussian_multidim_integral_eq_det Q hQ hc_bad hcoerc).1

end Aperanton.IntraBlockFibreWeld4DForged4
