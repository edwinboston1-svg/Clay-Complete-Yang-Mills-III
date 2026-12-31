/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D

/-!
# Consumer Probe for `ConstantPyramidFiltrationPointwiseRungTelescope4D`
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D

namespace Aperanton.ConstantPyramidFiltrationPointwiseRungTelescopeProbe

noncomputable section

/-- Concrete check of `stapledBlockKer_zero_sharpness_eq_one` and
    `fluctuating_rungTerm_exp_moment_blowup_foil` on `SU2Group`. -/
theorem probe_su2_zero_sharpness_and_blowup_foil :
    stapledBlockKer SU2Group (Nf := fun _ ↦ 4) (Nc := fun _ ↦ 2)
        (fun _ ↦ (1 : ℝ)) 0 (fun _ ↦ 1) (fun _ ↦ 1) = 1 ∧
    (∀ᶠ m : ℕ in atTop,
      Real.exp (((16 : ℝ) ^ m) * ((1 / 16 : ℝ) ^ m)) <
        Real.exp (-(1 : ℝ) * (m : ℝ)) * Real.exp ((16 : ℝ) ^ m * (1 : ℝ))) :=
  ⟨stapledBlockKer_zero_sharpness_eq_one SU2Group (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1),
    fluctuating_rungTerm_exp_moment_blowup_foil zero_lt_one⟩

end

end Aperanton.ConstantPyramidFiltrationPointwiseRungTelescopeProbe

#print axioms Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D.stapledBlockKer_zero_sharpness_eq_one
#print axioms Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D.iterTrajBoltzmann_zero_bot_congr
#print axioms Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D.trajCondExpect_zero_bot_congr
#print axioms Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D.pyrCondExpect_zero_bot_congr
#print axioms Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D.bottleneckSpanBump4D_shift_castSite_congr_off_pyrLinkPred
#print axioms Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D.fluctuating_rungTerm_exp_moment_blowup_foil
#print axioms Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D.constantPyrFiltration
#print axioms Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D.walshRungTermsUVWindow_of_pointwise_pyrExpect_levels
#print axioms Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D.walshRungTermsAlongReadSchedules_of_pointwise_pyrExpect_levels
#print axioms Aperanton.ConstantPyramidFiltrationPointwiseRungTelescopeProbe.probe_su2_zero_sharpness_and_blowup_foil
