/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D

/-!
# Forged Control 4 for `Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D`

Bends the non-triviality hypothesis `z ≠ 1` in
`u1_circle_twist_not_eaten_and_vortexFreeEnergy_linear` (`QGTF4`) to `z = 1` (where the trivial
`U(1)` twist has `Z / Z_tw = 1` and `δ = 0`). Lean must refuse with `LEAN_RC=1`, `errors=1`,
`warnings=0`, and zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.QuotientGeneralTwistEaterAndFractionalSector4DForged4

open Aperanton.Peristrophe
open Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D

theorem forged_qgtf_trivial_u1_twist (z : Circle) (hz_bad : z = 1) : True := by
  have hfn : z ≠ 1 → True := fun hz ↦ by
    have _h := u1_circle_twist_not_eaten_and_vortexFreeEnergy_linear
      (N_lat := cube4 2) hz (by decide : (0 : Fin 4) < 1)
    trivial
  exact hfn hz_bad

end Aperanton.QuotientGeneralTwistEaterAndFractionalSector4DForged4
