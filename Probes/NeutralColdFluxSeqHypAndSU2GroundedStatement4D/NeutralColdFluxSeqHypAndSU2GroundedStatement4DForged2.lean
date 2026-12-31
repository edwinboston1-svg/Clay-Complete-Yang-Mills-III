/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

/-!
# Forged control 2: `N4` with the Layer-2A bundle along a constant schedule

`N4` asks `Layer2AAlongLastColdHyp`: the bundle along the last cold coupling at the dyadic sides.
Here the bundle is given along the constant schedule `1`.
-/

set_option autoImplicit false

namespace Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4DForged2

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LatticeGaugeModel4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

noncomputable section

theorem forged_n4_bundle_on_constant_schedule
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hseq : NeutralColdFluxSeqHyp SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep
      su2SignTwists)
    (hlayer2A_bad : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp su2IsCompactConnectedSimpleLieGroup
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful)
        ℓ_conf M₀ K (fun _ ↦ 1)) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) :=
  groundedYangMills4D_of_neutralColdFluxSeqHyp_and_layer2AAlongLastCold
    su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful hℓ su2SignTwists hseq hlayer2A_bad

end

end Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4DForged2
