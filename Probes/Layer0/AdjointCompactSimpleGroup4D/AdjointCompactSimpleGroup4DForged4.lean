/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdjointCompactSimpleGroup4D

/-!
# Control `Forged4` for `Aperanton.AdjointCompactSimpleGroup4D`

The functor `adjointIsCompactConnectedSimpleLieGroup` is handed "every bracket vanishes" where
it asks for two elements with a nonzero bracket. The claim is false on an abelian algebra.
Lean must refuse the argument `hab` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.AdjointCompactSimpleGroup4DForged4

open Matrix
open Aperanton Aperanton.AllCompactSimpleLieGroups Aperanton.ClayYangMillsDefs
open Aperanton.AdjointCompactSimpleGroup4D

noncomputable def forged4_adjoint_of_an_abelian_algebra
    {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis (Fin 3) ℝ 𝔤)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hab : ∀ x y : 𝔤, ⁅x, y⁆ = 0)
    (Q : CentralQuotientDatum) (hQ : Q.centerOrder = 1) :
    IsCompactConnectedSimpleLieGroup (AdjointCompactGroup b) :=
  adjointIsCompactConnectedSimpleLieGroup b (by decide) (by decide) had_skew hsimple hab Q hQ

end Aperanton.AdjointCompactSimpleGroup4DForged4
