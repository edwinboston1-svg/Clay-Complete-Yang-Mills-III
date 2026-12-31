/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D

/-!
# Forged Negative Control for `ConstantPyramidFiltrationPointwiseRungTelescope4D`

Instantiates `stapledBlockKer_zero_sharpness_eq_one` on `SU2Group` (`= 1`) first, then claims the
strictly false vanishing kernel value `= 0`. Rejected with a `Type mismatch` at the claim
(`LEAN_RC=1`).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D

namespace Aperanton.ConstantPyramidFiltrationPointwiseRungTelescopeForged1

theorem forged_stapledBlockKer_zero_sharpness_eq_zero :
    stapledBlockKer SU2Group (Nf := fun _ ↦ 4) (Nc := fun _ ↦ 2)
      (fun _ ↦ (1 : ℝ)) 0 (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
  have htrue : stapledBlockKer SU2Group (Nf := fun _ ↦ 4) (Nc := fun _ ↦ 2)
      (fun _ ↦ (1 : ℝ)) 0 (fun _ ↦ 1) (fun _ ↦ 1) = 1 :=
    stapledBlockKer_zero_sharpness_eq_one SU2Group (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)
  exact htrue

end Aperanton.ConstantPyramidFiltrationPointwiseRungTelescopeForged1
