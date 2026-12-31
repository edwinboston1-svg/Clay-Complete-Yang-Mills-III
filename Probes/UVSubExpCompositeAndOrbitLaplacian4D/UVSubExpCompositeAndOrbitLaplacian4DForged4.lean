/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

set_option autoImplicit false

namespace Aperanton.UVSubExpCompositeAndOrbitLaplacian4DForged4

open Matrix Finset
open scoped BigOperators
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

/-- Forged4 (`SU2Group` control): replaces the Faddeev–Popov gauge-fixing equation
    `orbitCovLap4D su2FundRep U ζ = adjCovDiv4D su2FundRep U δA` by `orbitCovLap4D su2FundRep U ζ =
    0` (`hsol_bad`) in `orbitHorizontalProj_contact_minus_variance` on `cube4 2`. Must fail with
    `LEAN_RC=1` and `0` `?m`. -/
theorem forged_horizontal_proj_wrong_rhs
    (U : Link4D (cube4 2) → SU2Group)
    (δA : Link4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (ζ : Site4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hsol_bad : orbitCovLap4D su2FundRep U ζ = 0) :
    adjCovDiv4D su2FundRep U (fun e ↦ δA e - adjCovDiff4D su2FundRep U ζ e) = 0 := by
  have _ : ∀ μ : Fin 4, NeZero (cube4 2 μ) := fun _ ↦ inferInstance
  have hf := orbitHorizontalProj_contact_minus_variance su2FundRep U δA ζ
  have hf1 := fun h ↦ (hf h).1
  exact hf1 hsol_bad

end Aperanton.UVSubExpCompositeAndOrbitLaplacian4DForged4
