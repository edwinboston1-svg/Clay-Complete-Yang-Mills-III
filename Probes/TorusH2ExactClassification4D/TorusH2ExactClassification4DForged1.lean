/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TorusH2ExactClassification4D

/-!
# Control `Forged1` for `Aperanton.TorusH2ExactClassification4D`

The probe's `K2` with one bent piece: the flux period of the ONE plane `(0, 1)` is supplied where
`torus4D_exact_of_closed_of_fluxPeriods_zero` asks for the periods of all six planes. The claim is
false: the flux sheet of another plane is closed, has that period zero, and is not a coboundary.
Lean must refuse the argument `hper01` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.TorusH2ExactClassification4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D torusD1 torusD2 torusFluxPeriod)
open Aperanton.TorusH2ExactClassification4D

theorem forged1_exact_from_the_period_of_one_plane {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (α : Plaquette4D N → Z) (hcl : torusD2 N Z α = 0)
    (hper01 : torusFluxPeriod N Z ⟨(0, 1), by decide⟩ α = 0) :
    ∃ η : Link4D N → Z, α = torusD1 N Z η :=
  torus4D_exact_of_closed_of_fluxPeriods_zero α hcl hper01

end Aperanton.TorusH2ExactClassification4DForged1
