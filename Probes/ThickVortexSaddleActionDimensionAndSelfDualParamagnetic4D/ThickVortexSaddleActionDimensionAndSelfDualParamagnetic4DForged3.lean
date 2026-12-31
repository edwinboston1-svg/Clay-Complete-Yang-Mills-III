/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

/-!
Control 3 of ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D:
Applies the single-plane negative Hessian mode theorem (`B₂ < B₁`) to `B₁ ≤ B₂` (which includes
the orthogonal self-dual toron `B₁ = B₂ ≥ 0` where `0 ≤ quadForm` for all `v`).
Expected: `LEAN_RC=1`, `errors=1` (application type mismatch at `hB_bad`).
-/

set_option autoImplicit false

namespace Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4DForged3

open Matrix
open Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

theorem forged3 {B₁ B₂ : ℝ} (hB_bad : B₁ ≤ B₂) :
    ∃ v : Fin 4 → ℂ, (star v ⬝ᵥ (spin1CovHessian4D B₁ B₂ *ᵥ v)).re < 0 :=
  selfDualToron_hessian_foil_and_nielsenHughes_pos.2.2.2.1 (B₁ := B₁) (B₂ := B₂) hB_bad

end Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4DForged3
