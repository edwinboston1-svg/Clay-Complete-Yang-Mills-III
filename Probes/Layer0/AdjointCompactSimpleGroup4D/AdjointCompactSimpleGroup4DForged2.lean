/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdjointCompactSimpleGroup4D

/-!
# Control `Forged2` for `Aperanton.AdjointCompactSimpleGroup4D`

The functor `adjointIsCompactConnectedSimpleLieGroup` is called on an algebra of dimension `1`,
with `1 ≤ 1` supplied where it asks `2 ≤ d`. The claim is false: the adjoint group of a
one-dimensional algebra is commutative. Lean must refuse the argument `hd1` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.AdjointCompactSimpleGroup4DForged2

open Matrix
open Aperanton Aperanton.AllCompactSimpleLieGroups Aperanton.ClayYangMillsDefs
open Aperanton.AdjointCompactSimpleGroup4D

noncomputable def forged2_adjoint_of_dimension_one
    {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis (Fin 1) ℝ 𝔤)
    (hd1 : 1 ≤ 1) (hd_max : 1 ≤ 500)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0)
    (Q : CentralQuotientDatum) (hQ : Q.centerOrder = 1) :
    IsCompactConnectedSimpleLieGroup (AdjointCompactGroup b) :=
  adjointIsCompactConnectedSimpleLieGroup b hd1 hd_max had_skew hsimple hnonab Q hQ

end Aperanton.AdjointCompactSimpleGroup4DForged2
