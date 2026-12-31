/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

/-!
# Forged control 4: `N5` with a confinement length that may be zero

`N5` asks `0 < ℓ_conf`. Here it is given `0 ≤ ℓ_conf`.
-/

set_option autoImplicit false

namespace Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4DForged4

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

theorem forged_n5_length_nonneg
    {ℓ_conf : ℝ} (hℓ_bad : 0 ≤ ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hseq : NeutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists)
    (hlayer2A : Layer2AAlongLastColdHyp su2IsCompactConnectedSimpleLieGroup
      su2_carrier_faithful ℓ_conf M₀) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) :=
  su2_grounded_of_fluxSeq_and_layer2A hℓ_bad hseq hlayer2A

end

end Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4DForged4
