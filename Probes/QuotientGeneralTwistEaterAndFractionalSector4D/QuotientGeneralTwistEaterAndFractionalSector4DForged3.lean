/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D

/-!
# Forged Control 3 for `Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D`

Bends `2 ≤ N` to `1 ≤ N` in `sun_fractional_instanton_sector_quantization` (`QGTF3`), where
`|Z| = 1` collapses `-1 / 1 = -1 ∈ ℤ` to an integer topological charge. Lean must refuse with
`LEAN_RC=1`, `errors=1`, `warnings=0`, and zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.QuotientGeneralTwistEaterAndFractionalSector4DForged3

open Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D

theorem forged_qgtf_centerless_fractional_charge (N : ℕ) (hN_bad : 1 ≤ N) : True := by
  have hfn : 2 ≤ N → True := fun hN ↦ by
    have _h := sun_fractional_instanton_sector_quantization N hN
    trivial
  exact hfn hN_bad

end Aperanton.QuotientGeneralTwistEaterAndFractionalSector4DForged3
