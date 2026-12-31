/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClassicalSpAndSpinGroups4D

/-!
# Forged Control 3 for `Aperanton.ClassicalSpAndSpinGroups4D`

Weakens `2 ≤ r` to `0 ≤ r` on `spinOddIsCompactConnectedSimpleLieGroup` (genuinely false at `r = 0`
where `Spin(1)` is trivial; must fail with `Application type mismatch` at `hr_bad`).
-/

set_option autoImplicit false

namespace Aperanton.ClassicalSpAndSpinGroups4DForged3

open Aperanton.AllCompactSimpleLieGroups Aperanton.ClayYangMillsDefs
open Aperanton.ClassicalSpAndSpinGroups4D

noncomputable def forged_spinOdd_zero (r : ℕ) (hr_bad : 0 ≤ r) :
    IsCompactConnectedSimpleLieGroup (SpinOddGroup r) :=
  spinOddIsCompactConnectedSimpleLieGroup r hr_bad

end Aperanton.ClassicalSpAndSpinGroups4DForged3
