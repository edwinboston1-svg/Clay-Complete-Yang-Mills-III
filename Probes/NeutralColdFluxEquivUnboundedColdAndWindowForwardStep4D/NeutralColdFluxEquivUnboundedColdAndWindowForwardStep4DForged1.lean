/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

/-!
# Forged control 1: `G2` with the flux bound reversed

`unboundedCold_of_neutralColdFluxPointHyp` asks a flux sum of the half box AT MOST `1 / 325`.
Here the flux sum is AT LEAST `1 / 325`: a hypothesis on Wilson's measure, bent.
-/
set_option autoImplicit false

namespace Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4DForged1

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

noncomputable section

theorem forged1_unb_from_a_heavy_flux_sum
    (h_bad : ∀ B : ℝ, ∃ (β : ℝ) (L : ℕ) (hL : NeZero L),
      B ≤ β ∧ 0 ≤ β ∧
      (letI := hL
       SectorCold (secH SU2Group su2FundRep β L su2SignTwists.τ)
         (secF SU2Group su2FundRep β L su2SignTwists.τ) 0 (1 / 160)) ∧
      (letI := hL
       1 / 325 ≤
         fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2SignTwists.τ)) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  unboundedCold_of_neutralColdFluxPointHyp SU2Group su2FundRep su2SignTwists h_bad

end

end Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4DForged1
