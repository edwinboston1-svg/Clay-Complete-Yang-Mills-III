/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSmallFieldMidpointO4Discharge4D

/-!
# Positive KAT and Axiom Probe for Small-Field Midpoint O(4) Discharge

Verifies `kat1_fourCycle_wickEdgeProd_o4Invariant`,
`kat2_sixBySix_allOnes_fourCycle_trace_1296`, and
`kat3_centralDiff_vs_oneSided_and_midpoint_rate`, and audits the axiom footprint of every exported
theorem of the small-field midpoint O(4) discharge module.
-/

set_option autoImplicit false

namespace Aperanton.UVSmallFieldMidpointO4Probe

open Filter Set Topology Matrix
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVSmallFieldMidpointO4Discharge4D

noncomputable section

/-- **K1:** Concrete `k = 4` planar-square 4-cycle edge list `[(0,1), (1,2), (2,3), (3,0)]` check
    of `wickEdgeProdKernelN_o4Invariant_and_contDiffAt`. -/
theorem kat1_fourCycle_wickEdgeProd_o4Invariant
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN 4) :
    let E4 : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 3), (3, 0)]
    wickEdgeProdKernelN 4 E4 (o4EquivN 4 Q x) = wickEdgeProdKernelN 4 E4 x := by
  intro E4
  have hloop : ∀ e ∈ E4, e.1 ≠ e.2 := by decide
  exact (wickEdgeProdKernelN_o4Invariant_and_contDiffAt 4 E4 hloop one_pos).1 Q x

/-- **K2:** Concrete `6 × 6` all-ones four-cycle trace `Tr(J^4) = 1296` and zero-perturbation check
    of `sixBySix_fourCycle_trace_perturb_le`. -/
theorem kat2_sixBySix_allOnes_fourCycle_trace_1296 :
    let J6 : Matrix (Fin 6) (Fin 6) ℝ := fun _ _ ↦ 1
    (J6 * J6 * J6 * J6).trace = 1296 := by
  intro J6
  exact (sixBySix_fourCycle_trace_perturb_le (A := fun _ ↦ J6) (B := fun _ ↦ J6)
    zero_le_one (le_rfl : (0 : ℝ) ≤ 0)
    (fun _ _ _ ↦ by dsimp [J6]; norm_num)
    (fun _ _ _ ↦ by rw [sub_self, Matrix.zero_apply, abs_zero])).1

/-- **K3:** Concrete check of `centralDiff24Face_vs_oneSided_symbol_parity_foil` and
    `smallField_midpoint_propagator_and_beta_rate_tendsto_zero`. -/
theorem kat3_centralDiff_vs_oneSided_and_midpoint_rate :
    (Real.cos ((1 / 5 : ℝ) * 1) - 1) / (1 / 5 : ℝ) < 0 ∧
    Tendsto (fun m : ℕ ↦ (1 : ℝ) * (twoLoopSpacing 1 4 m / (1 / 2)) ^ 2 +
      (1 : ℝ) / (|(m : ℝ)| + 1)) atTop (𝓝 0) :=
  ⟨centralDiff24Face_vs_oneSided_symbol_parity_foil.2,
   (smallField_midpoint_propagator_and_beta_rate_tendsto_zero one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one zero_le_one 4 tendsto_id
      tendsto_natCast_atTop_atTop).2⟩

#print axioms wickEdgeProdKernelN_o4Invariant_and_contDiffAt
#print axioms sixBySix_fourCycle_trace_perturb_le
#print axioms smallField_midpoint_propagator_and_beta_rate_tendsto_zero
#print axioms centralDiff24Face_vs_oneSided_symbol_parity_foil
#print axioms spanningCutSetFiniteModeO4Midpoint_of_smallFieldWick
#print axioms hmid_faithfulTwoLoop_twoLoop_and_lastCold_of_smallFieldWick

end

end Aperanton.UVSmallFieldMidpointO4Probe
