/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVOctaveScales4D

/-!
# Control `Forged1` for `Aperanton.UVOctaveScales4D`

The probe's `K2` with one bent piece: the octave scale at the octave `s₀` is claimed equal to the
one at `s₀ + 1` (they differ by the factor `2`). The claim is offered as an unfolding, by `rfl`,
so that Lean compares what the definition gives at `s₀` with what it gives at `s₀ + 1`. Lean must
refuse the `rfl` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.UVOctaveScales4DForged1

example (ℓ_conf : ℝ) (s₀ : ℕ) :
    UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ = UVOctaveScales4D.uvOctaveScale ℓ_conf (s₀ + 1) :=
  rfl

end Aperanton.UVOctaveScales4DForged1
