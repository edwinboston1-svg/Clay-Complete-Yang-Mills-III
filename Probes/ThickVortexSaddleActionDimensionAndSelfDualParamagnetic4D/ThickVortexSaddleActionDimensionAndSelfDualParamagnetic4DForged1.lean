/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

/-!
Control 1 of ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D:
Applies the `d = 4` `L`-uniform upper bound `latSpreadSaddleDeficit β d L ≤ π^2 * β` at `d = 5`
(where `latSpreadSaddleDeficit β 5 L ≥ 16 * β * L → +∞`).
Expected: `LEAN_RC=1`, `errors=1` (application type mismatch at `hd_bad`).
-/

set_option autoImplicit false

namespace Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4DForged1

open Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

theorem forged1 {β : ℝ} (hβ : 0 ≤ β) {d L : ℕ} (hd_bad : d = 5) (hL : 1 ≤ L) :
    latSpreadSaddleDeficit β d L ≤ Real.pi ^ 2 * β :=
  ((latSpreadSaddleDeficit_two_sided_bracket hβ).2.1 (d := d) (L := L) hd_bad hL).2

end Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4DForged1
