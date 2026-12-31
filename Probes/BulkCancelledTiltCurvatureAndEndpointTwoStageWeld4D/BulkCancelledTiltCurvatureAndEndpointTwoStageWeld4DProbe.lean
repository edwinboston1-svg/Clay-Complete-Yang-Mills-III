/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D

/-!
# Consumer Probe and Axiom Audit for Wave-4 Module

Exercises concrete instantiations on 4D SU(2) of the bulk-cancelled tilt second-derivative
identity, the positive-slack 1 / 1200 margin check, and the Casimir-mismatch dyadic increment gap:
* `kat1_su2_tiltSlope_second_deriv_and_slack1200`
* `kat2_su2_rescaled_carrier_casimir_mismatch_gap`
-/

set_option autoImplicit false

namespace Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeldProbe

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D

/-- Concrete instantiation on 4D SU(2) of the bulk-cancelled tilt second-derivative identity and
    the positive-slack `17 / 1600 + 1 / 1200 < 1 / 80 < 1 / 75` margin. -/
theorem kat1_su2_tiltSlope_second_deriv_and_slack1200
    (a β b t : ℝ) (N : ℕ) [NeZero N] :
    HasDerivAt (tiltSlope SU2Group su2GaugeCarrier.wilsonPlaq a β b N)
      (tiltCurvature SU2Group su2GaugeCarrier.wilsonPlaq a β b N t) t ∧
    (17 / 1600 : ℝ) + 1 / 1200 < 1 / 80 ∧
    (1 / 80 : ℝ) < 1 / 75 :=
  ⟨(hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar
      su2GaugeCarrier.continuous_wilsonPlaq a β b N t).2,
    by norm_num,
    cold_threshold_lt_step_bar⟩

/-- Concrete instantiation of the Casimir-mismatch refutation gap between two faithful SU(2)
    carriers whose Casimir ratios differ (`c_R = 1` vs `c_R = 2`). -/
theorem kat2_su2_rescaled_carrier_casimir_mismatch_gap
    (F₁ F₂ : FaithfulGaugeCarrier SU2Group 2) (hc1 : F₁.c_R = 1) (hc2 : F₂.c_R = 2) :
    Tendsto
      (fun b : ℝ ↦ caswellJonesDyadicIncrement F₂ b - caswellJonesDyadicIncrement F₁ b)
      atTop (𝓝 ((11 / (24 * Real.pi ^ 2)) * Real.log 2)) ∧
    ((11 / (24 * Real.pi ^ 2)) * (F₂.c_R - F₁.c_R)) * Real.log 2 ≠ 0 := by
  obtain ⟨_, hne, htend⟩ := casimir_mismatch_dyadicIncrement_gap_eq F₂ F₁
  have hsub : F₂.c_R - F₁.c_R = 1 := by linarith
  have hne_cR : F₂.c_R ≠ F₁.c_R := by linarith
  refine ⟨?_, hne hne_cR⟩
  have hlim : ((11 / (24 * Real.pi ^ 2)) * (F₂.c_R - F₁.c_R)) * Real.log 2 =
      (11 / (24 * Real.pi ^ 2)) * Real.log 2 := by
    rw [hsub, mul_one]
  rwa [hlim] at htend

end Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeldProbe

section AxiomAudit
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeldProbe

#print axioms kat1_su2_tiltSlope_second_deriv_and_slack1200
#print axioms kat2_su2_rescaled_carrier_casimir_mismatch_gap
end AxiomAudit
