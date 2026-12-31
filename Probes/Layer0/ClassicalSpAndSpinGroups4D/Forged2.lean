/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClassicalSpAndSpinGroups4D

/-!
# Forged Control 2 for `Aperanton.ClassicalSpAndSpinGroups4D`

Weakens `2 ≤ k` to `0 ≤ k` on `spin4k2IsCompactConnectedSimpleLieGroup` (genuinely false at `k = 0`
where `Spin(2) ≅ SO(2)` is abelian; must fail with `Application type mismatch` at `hk_bad`).
-/

set_option autoImplicit false

namespace Aperanton.ClassicalSpAndSpinGroups4DForged2

open Aperanton.AllCompactSimpleLieGroups Aperanton.ClayYangMillsDefs
open Aperanton.ClassicalSpAndSpinGroups4D

noncomputable def forged_spin4k2_zero (k : ℕ) (hk_bad : 0 ≤ k) :
    IsCompactConnectedSimpleLieGroup (Spin4k2Group k) :=
  spin4k2IsCompactConnectedSimpleLieGroup k hk_bad

end Aperanton.ClassicalSpAndSpinGroups4DForged2
