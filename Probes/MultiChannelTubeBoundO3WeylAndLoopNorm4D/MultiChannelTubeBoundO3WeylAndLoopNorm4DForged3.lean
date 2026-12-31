/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D

/-!
# Control `Forged3` for `Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D`

`linearIndependent_of_strictly_diag_dominant_gram` with the strict dominance `<` of its hypothesis
`hdom` bent to `≤`.

The bent statement is false: `v 0 = v 1 = (1 : ℂ)` has `‖⟪v i, v j⟫_ℂ‖ = 1 ≤ 1 = ‖v i‖ ^ 2` and is
not linearly independent. The module states this itself, as
`nonStrict_diag_dominant_gram_counterexample`.

Lean must refuse `hdom_bad` with one type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4DForged3

open scoped InnerProductSpace
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D

theorem forged3_dominance_that_is_not_strict_in_gram_linear_independence
    (v : Fin 2 → ℂ)
    (hdom_bad : ∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ ≤ ‖v i‖ ^ 2) :
    LinearIndependent ℂ v :=
  @linearIndependent_of_strictly_diag_dominant_gram (Fin 2) inferInstance inferInstance
    ℂ inferInstance inferInstance v hdom_bad

end Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4DForged3
