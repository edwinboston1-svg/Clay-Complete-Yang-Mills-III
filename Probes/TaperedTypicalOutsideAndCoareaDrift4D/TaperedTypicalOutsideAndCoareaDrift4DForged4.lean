/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

set_option autoImplicit false

namespace Aperanton.TaperedTypicalOutsideAndCoareaDrift4DForged4

open Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

/-- Negative control 4: weakens `(hm2 : 2 ≤ m)` to `(hm_bad : 1 ≤ m)` in the
    `6 * m ^ 2 < 2 * m ^ 3 + 3 * m ^ 2` volume-vs-area clause of
    `massive_yukawa_scale_pin_and_z2_choir_volume_fibre` (false at `m = 1` where `5 < 6`). Must be
    refused by Lean (`LEAN_RC=1`, 1 error). -/
theorem forged_choir_volume_from_m_ge_one {m : ℕ} (hm_bad : 1 ≤ m) :
    6 * m ^ 2 < 2 * m ^ 3 + 3 * m ^ 2 :=
  massive_yukawa_scale_pin_and_z2_choir_volume_fibre.2.2.2.2.2 hm_bad

end Aperanton.TaperedTypicalOutsideAndCoareaDrift4DForged4
