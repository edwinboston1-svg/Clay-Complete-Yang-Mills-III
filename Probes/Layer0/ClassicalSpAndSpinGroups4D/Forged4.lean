/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClassicalSpAndSpinGroups4D

/-!
# Forged Control 4 for `Aperanton.ClassicalSpAndSpinGroups4D`

Weakens `m ∣ r + 1` to `m ≤ r + 1` on `sunQuotIsCompactConnectedSimpleLieGroup` (genuinely false at
`m = 2, r = 2` on `SU(3)` where `|Z(SU(3))| = 3` has no subgroup of order `2`; must fail with
`Application type mismatch` at `hmdvd_bad`).
-/

set_option autoImplicit false

namespace Aperanton.ClassicalSpAndSpinGroups4DForged4

open Aperanton.AllCompactSimpleLieGroups Aperanton.ClayYangMillsDefs
open Aperanton.ClassicalSpAndSpinGroups4D

noncomputable def forged_sunQuot_nondivisor (r m : ℕ) (hr : 1 ≤ r) (hm2 : 2 ≤ m)
    (hmdvd_bad : m ≤ r + 1) :
    IsCompactConnectedSimpleLieGroup (SUNQuotientGroup r m) :=
  sunQuotIsCompactConnectedSimpleLieGroup r m hr hm2 hmdvd_bad

end Aperanton.ClassicalSpAndSpinGroups4DForged4
