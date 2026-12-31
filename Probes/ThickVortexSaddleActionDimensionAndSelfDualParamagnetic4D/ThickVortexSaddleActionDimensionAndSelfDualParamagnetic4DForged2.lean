/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

/-!
Control 2 of ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D:
Bends `0 < β` to `β ≤ 0` in the `4D U(1)` harmonic spin-wave suppression `u1HarmonicTwistRatio < 1`
(false at `β = 0` where `u1HarmonicTwistRatio 0 L = 1`).
Expected: `LEAN_RC=1`, `errors=1` (application type mismatch at `hβ_bad`).
-/

set_option autoImplicit false

namespace Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4DForged2

open Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

theorem forged2 {β : ℝ} (hβ_bad : β ≤ 0) (L : ℕ) :
    u1HarmonicTwistRatio β L < 1 :=
  u1_harmonic_spinWave_decoupling_and_oneLoop_zero_foil.2.1 (β := β) hβ_bad L

end Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4DForged2
