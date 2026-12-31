/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockHessianDecay4D

/-!
# Control `Forged4` for `Aperanton.IntraBlockHessianDecay4D`

The probe's `K2` with one bent piece: the off-diagonal cap at `a = 1` is claimed to be
`13780369`, one more than the third conjunct of `su2_and_e8_nonTreeHess_landmarks` (row `HD7`)
gives. Lean must refuse the projection with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockHessianDecay4DForged4

open Aperanton.IntraBlockHessianDecay4D

theorem forged4_off_diagonal_cap_at_unit_sharpness_off_by_one :
    nonTreeOffDiagCap 1 = 13780369 :=
  (su2_and_e8_nonTreeHess_landmarks (L_c := 3) le_rfl one_pos).2.2.1

end Aperanton.IntraBlockHessianDecay4DForged4
