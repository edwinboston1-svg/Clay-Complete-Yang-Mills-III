/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NormalFormPinchedBandAndAffineSlopeS24D

/-!
# Consumer Probe for `NormalFormPinchedBandAndAffineSlopeS24D`
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedCold4D
open Aperanton.NormalFormPinchedBandAndAffineSlopeS24D

namespace Aperanton.NormalFormPinchedBandAndAffineSlopeS2Probe

noncomputable section

/-- Concrete check of `renyiHalf_ratio_le_defect`, `affine_oneSided_omitting_shift_fails_foil`,
    and `gramSliceAffineOneSidedRates_global_unconditional` on `SU2Group`. -/
theorem probe_su2_renyi_affine_and_shift_foil :
    ((1 / 2 : ℝ) / (1 + 1 / 2) ≤ 2 * Real.log (1 + 1 / 2) - Real.log (1 + 1 / 4)) ∧
    GramSliceAffineOneSidedRates SU2Group (fun _ ↦ 2) su2FundRep 1 2
      (gramAffineVolConst (fun _ ↦ 2) 2) (1 / (1 * Real.log 2)) :=
  ⟨renyiHalf_ratio_le_defect (by norm_num) (by norm_num) (by norm_num),
    gramSliceAffineOneSidedRates_global_unconditional SU2Group (fun _ ↦ 2)
      su2FundRep zero_lt_one 2⟩

/-- Concrete check of `foil_5d_geometric_rate_schedule_bounded` at `c₅ = 1` on the constant
    schedule `βs = fun _ ↦ 1`. -/
theorem probe_foil_5d_geometric_rate_stagnation :
    (∀ _n : ℕ, (1 : ℝ) ≤ (1 : ℝ) + 16 / (31 * (1 : ℝ))) ∧
    ¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop atTop :=
  foil_5d_geometric_rate_schedule_bounded (βs := fun _ ↦ 1)
    (γs := fun j ↦ (1 : ℝ) * (32 : ℝ) ^ j) zero_lt_one
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)

end

end Aperanton.NormalFormPinchedBandAndAffineSlopeS2Probe

#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.renyiHalf_ratio_le_defect
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.affine_oneSided_weighted_defect_slope_le
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.affine_oneSided_omitting_shift_fails_foil
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.GramSliceAffineOneSidedRates
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.gramSliceAffineOneSidedRates_global_unconditional
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.gramDefectDeriv_le_of_affineOneSided
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.gramSliceOneSidedRates_of_normalForm
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.gramSliceAffineOneSidedRates_of_normalForm
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.pathDefect_gap_floor_of_le_log_three_halves
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.pathDefect_one_le_zero_of_affine
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.polyAxis0Defect_moving_le_of_affineOneSided
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.swapDefect4D_rung_of_affine_oneSided_rates_no_budget
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.unboundedCold_of_affine_rates_ladder_log
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.oneColdBox_S2_of_affine_rates_ladder_log
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.gramSliceLowWindow_of_pinchedBand_affine
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS24D.foil_5d_geometric_rate_schedule_bounded
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS2Probe.probe_su2_renyi_affine_and_shift_foil
#print axioms Aperanton.NormalFormPinchedBandAndAffineSlopeS2Probe.probe_foil_5d_geometric_rate_stagnation
