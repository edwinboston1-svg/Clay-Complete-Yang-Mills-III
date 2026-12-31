/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

/-!
# Forged control 3: `N5` with the neutral sector cold and no flux hypothesis

`N5` asks `NeutralColdFluxSeqHyp`, whose last conjunct is the flux sum tending to `0`. Here that
conjunct is dropped: a hypothesis on the lattice measure, weakened.
-/

set_option autoImplicit false

namespace Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4DForged3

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

theorem forged_n5_no_flux_part
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hseq_bad : ∀ B : ℝ, ∃ (β : ℝ) (L_seq : ℕ → ℕ) (hL_nz : ∀ k : ℕ, NeZero (L_seq k)),
      B ≤ β ∧ 0 ≤ β ∧
      ∀ k : ℕ,
        letI := hL_nz k
        SectorCold (secH SU2Group su2FundRep β (L_seq k) su2SignTwists.τ)
          (secF SU2Group su2FundRep β (L_seq k) su2SignTwists.τ) 0 (1 / 160))
    (hlayer2A : Layer2AAlongLastColdHyp su2IsCompactConnectedSimpleLieGroup
      su2_carrier_faithful ℓ_conf M₀) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) :=
  su2_grounded_of_fluxSeq_and_layer2A hℓ hseq_bad hlayer2A

end

end Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4DForged3
