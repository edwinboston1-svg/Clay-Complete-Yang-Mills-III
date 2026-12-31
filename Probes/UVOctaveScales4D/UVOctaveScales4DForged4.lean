/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVOctaveScales4D

/-!
# Control `Forged4` for `Aperanton.UVOctaveScales4D`

The probe's `K3` with one bent piece: the number of infrared doublings is read along the schedule,
`K s₁`, where the definition reads it at the rung, `K m`. The claim is offered as an unfolding, by
`rfl`, so that Lean compares the definition's body with the bent value. Lean must refuse the `rfl`
with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.UVOctaveScales4DForged4

open Aperanton.TwoLoopRescaledSchedule4D

example (M₀ : ℕ) (K : ℕ → ℕ) (s₁ m : ℕ) :
    UVOctaveScales4D.uvCoarseSide M₀ K s₁ m = twoLoopTorusSide M₀ K s₁ :=
  rfl

end Aperanton.UVOctaveScales4DForged4
