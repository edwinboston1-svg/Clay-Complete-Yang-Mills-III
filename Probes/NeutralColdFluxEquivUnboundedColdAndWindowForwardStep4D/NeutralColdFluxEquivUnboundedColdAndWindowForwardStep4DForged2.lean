/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

/-!
# Forged control 2: `G4` from hot boxes

`neutralColdFluxSeqHyp_of_unboundedCold` asks `(UNB)`: above every bound a box with defect AT
MOST `1 / 80`. Here it is given, above every bound, a box with defect AT LEAST `1 / 80`: a
hypothesis on Wilson's measure, bent.
-/
set_option autoImplicit false

namespace Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4DForged2

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

noncomputable section

theorem forged2_flux_hypothesis_from_hot_boxes
    (hU_bad : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧
      1 / 80 ≤ swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N) :
    NeutralColdFluxSeqHyp SU2Group su2GaugeCarrier.rep su2SignTwists :=
  neutralColdFluxSeqHyp_of_unboundedCold SU2Group su2GaugeCarrier su2SignTwists hU_bad

end

end Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4DForged2
