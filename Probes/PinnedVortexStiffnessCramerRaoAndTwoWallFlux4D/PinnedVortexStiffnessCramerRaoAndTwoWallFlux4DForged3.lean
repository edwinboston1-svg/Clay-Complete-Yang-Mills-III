/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

/-!
# Forged Control 3 of `PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D`

Drops the factor `2` in `1 - centerTwistCharRatio p ≤ 2 * casimirStiffness p`
(false at spin `j = 1/2` (`m = 1`), where `1 - (-1) = 2` while `casimirStiffness = 1`).
Expected: `LEAN_RC=1`, `errors=1` (type mismatch at the `52.2` proof term).
-/

set_option autoImplicit false

namespace Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4DForged3

open Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

theorem forged3 {M_max : ℕ} (p : Fin M_max → ℝ)
    (hp0 : ∀ m, 0 ≤ p m) (hp1 : ∑ m, p m = 1) :
    1 - centerTwistCharRatio p ≤ casimirStiffness p - (16 / 3 : ℝ) * posIntWeight p :=
  (su2_spin_stiffness_sharp_52_2_and_so3_foil.1 p hp0 hp1).2.2.1

end Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4DForged3
