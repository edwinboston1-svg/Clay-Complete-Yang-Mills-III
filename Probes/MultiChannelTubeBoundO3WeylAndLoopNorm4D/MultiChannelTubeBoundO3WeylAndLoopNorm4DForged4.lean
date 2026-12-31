/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D

/-!
# Control `Forged4` for `Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D`

`linearIndependent_of_strictly_diag_dominant_gram` with its hypothesis `hdom` asked only of the
vectors that are not `0`.

The bent statement is false: the family `v : Fin 1 → ℂ`, `v 0 = 0`, satisfies the bent hypothesis
for want of a vector to ask it of, and a family that holds the zero vector is not linearly
independent.

Lean must refuse `hdom_bad` with one type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4DForged4

open scoped InnerProductSpace
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D

theorem forged4_dominance_asked_of_nonzero_vectors_alone_in_gram_linear_independence
    (v : Fin 1 → ℂ)
    (hdom_bad : ∀ i : Fin 1,
      v i ≠ 0 → ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ < ‖v i‖ ^ 2) :
    LinearIndependent ℂ v :=
  @linearIndependent_of_strictly_diag_dominant_gram (Fin 1) inferInstance inferInstance
    ℂ inferInstance inferInstance v hdom_bad

end Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4DForged4
