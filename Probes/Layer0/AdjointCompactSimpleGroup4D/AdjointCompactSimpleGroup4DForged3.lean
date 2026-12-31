/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdjointCompactSimpleGroup4D

/-!
# Control `Forged3` for `Aperanton.AdjointCompactSimpleGroup4D`

The functor `adjointIsCompactConnectedSimpleLieGroup` is handed a datum whose `centerOrder` is
`2`, where it asks `Q.centerOrder = 1` (the centre of the adjoint group is trivial, and the
structure's field `hCenter_card` ties the datum to the group through that number alone).
Lean must refuse the argument `hQ2` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.AdjointCompactSimpleGroup4DForged3

open Matrix
open Aperanton Aperanton.AllCompactSimpleLieGroups Aperanton.ClayYangMillsDefs
open Aperanton.AdjointCompactSimpleGroup4D

noncomputable def forged3_adjoint_with_a_datum_of_centre_two
    {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis (Fin 14) ℝ 𝔤)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0)
    (Q : CentralQuotientDatum) (hQ2 : Q.centerOrder = 2) :
    IsCompactConnectedSimpleLieGroup (AdjointCompactGroup b) :=
  adjointIsCompactConnectedSimpleLieGroup b (by decide) (by decide) had_skew hsimple hnonab Q hQ2

end Aperanton.AdjointCompactSimpleGroup4DForged3
