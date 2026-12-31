/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TorusH2ExactClassification4D

/-!
# Control `Forged3` for `Aperanton.TorusH2ExactClassification4D`

The probe's `K2` with one bent piece: `torusD2 N Z α = torusD2 N Z α` is supplied where
`torus4D_exact_of_closed_of_fluxPeriods_zero` asks for `torusD2 N Z α = 0`. The claim is false: a
cochain that is not closed is not a coboundary. Lean must refuse the argument `hcl_bad` with a
type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.TorusH2ExactClassification4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D torusD1 torusD2 torusFluxPeriod)
open Aperanton.TorusH2ExactClassification4D

theorem forged3_exact_without_closedness {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (α : Plaquette4D N → Z)
    (hcl_bad : torusD2 N Z α = torusD2 N Z α)
    (hper : ∀ pl : Plane4D, torusFluxPeriod N Z pl α = 0) :
    ∃ η : Link4D N → Z, α = torusD1 N Z η :=
  torus4D_exact_of_closed_of_fluxPeriods_zero α hcl_bad hper

end Aperanton.TorusH2ExactClassification4DForged3
