/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

/-!
# Forged control 4: `G6` with the step asked only above the bound

`unboundedCold_of_window_forward_step` asks the step of every cold coupling `β ≤ B`. Here it is
asked only of the couplings `B ≤ β`.
-/
set_option autoImplicit false

namespace Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4DForged4

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

noncomputable section

theorem forged4_unb_from_a_step_above_the_bound
    (hstep_bad : ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, B ≤ β →
      (∃ N : ℕ, 0 < N ∧ swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N ≤ 1 / 80) →
      ∃ N' : ℕ, 0 < N' ∧
        swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (β + δ) N' ≤ 1 / 80) :
    UnboundedCold (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) :=
  unboundedCold_of_window_forward_step SU2Group su2GaugeCarrier hstep_bad

end

end Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4DForged4
