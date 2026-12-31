/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D

/-!
# Consumer Probe and Axiom Audit for Wave-2 Module B

Exercises concrete SU(2), QCD SU(3), all-SU(N), and SO(3)-quotient-foil instantiations of the
compact-crossover and all-cover lift theorems:
* `kat1_su3_simplyConnected_dobrushin_and_so3_foil`
* `kat2_uvTwoLoopEntranceThreshold_dominates_anchors`
-/

set_option autoImplicit false

namespace Aperanton.CompactCrossoverColdCarryingAndAllCoverProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D

/-- Concrete verification of simply-connected QCD SU(3) center cardinality 3, Dobrushin cold anchor
    at side 13728, and topological refusal of non-simply-connected SO(3). -/
theorem kat1_su3_simplyConnected_dobrushin_and_so3_foil :
    SimplyConnectedSpace SU3Group ∧
    Nat.card (Subgroup.center SU3Group) = 3 ∧
    dobrushinColdCeiling 3 ≤ lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup 13728 ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  obtain ⟨_, ⟨hsc, hcard, hlc⟩, hnot_so3⟩ :=
    sun_su3_and_all20_universalCover_ground_vs_so3_foil
  exact ⟨hsc, hcard, hlc, hnot_so3⟩

/-- Concrete verification that the explicit UV entrance threshold dominates both
    dobrushinColdCeiling and the Wave-1 quadratic three-loop remainder condition. -/
theorem kat2_uvTwoLoopEntranceThreshold_dominates_anchors
    {d : ℕ} (F_sc : FaithfulGaugeCarrier SU3Group d) :
    let β_uv := uvTwoLoopEntranceThreshold F_sc 3 1
    0 < β_uv ∧
    dobrushinColdCeiling 3 ≤ β_uv ∧
    faithfulOneLoopSlope F_sc ≤ β_uv ∧
    (1 : ℝ) ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ) :=
  uvTwoLoopEntranceThreshold_pos_and_anchor_bounds F_sc 3 1

end Aperanton.CompactCrossoverColdCarryingAndAllCoverProbe

section AxiomAudit
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverProbe

#print axioms kat1_su3_simplyConnected_dobrushin_and_so3_foil
#print axioms kat2_uvTwoLoopEntranceThreshold_dominates_anchors
end AxiomAudit
