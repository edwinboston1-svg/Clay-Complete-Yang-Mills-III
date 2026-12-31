/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

/-!
# Control `Forged4` for `Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D`

Claims the unshifted (`Δβ = 0`) `SU(2) → SO(3)` 1-loop tadpole coefficient equals `0` against
`su2_so3_unshifted_quarticTadpole_nonzero_foil` (`-(5 / 16 : ℝ) ≠ 0`).
Lean must refuse the claim with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientDuhamelAndTwoBridgeDischarge4DForged4

open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

theorem forged4_su2_so3_unshifted_tadpole_coeff_claimed_zero :
    (-(5 / 16 : ℝ) = 0) :=
  (su2_so3_unshifted_quarticTadpole_nonzero_foil (β_G := 1) one_pos).1

end Aperanton.QuotientDuhamelAndTwoBridgeDischarge4DForged4
