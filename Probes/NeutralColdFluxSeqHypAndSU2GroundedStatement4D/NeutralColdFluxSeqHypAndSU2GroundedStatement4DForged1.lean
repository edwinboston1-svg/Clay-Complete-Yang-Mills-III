/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

/-!
# Forged control 1: `N2` with a flux sum that tends to infinity

`N2` asks `NeutralColdFluxSeqHyp`: the flux sum of the half boxes tends to `0`. Here it is given
a limit at infinity: a hypothesis on the lattice measure, bent.
-/

set_option autoImplicit false

namespace Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4DForged1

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

theorem forged_n2_fluxSum_diverges
    (h_bad : ∀ B : ℝ, ∃ (β : ℝ) (L_seq : ℕ → ℕ) (hL_nz : ∀ k : ℕ, NeZero (L_seq k)),
      B ≤ β ∧ 0 ≤ β ∧
      (∀ k : ℕ,
        letI := hL_nz k
        SectorCold (secH SU2Group su2FundRep β (L_seq k) su2SignTwists.τ)
          (secF SU2Group su2FundRep β (L_seq k) su2SignTwists.τ) 0 (1 / 160)) ∧
      Tendsto (fun k : ℕ ↦
        letI := hL_nz k
        fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (L_seq k))
          su2SignTwists.τ) atTop atTop) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  unboundedCold_of_neutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists h_bad

end

end Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4DForged1
