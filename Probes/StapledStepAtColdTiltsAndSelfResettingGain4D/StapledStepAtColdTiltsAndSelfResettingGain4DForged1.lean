import Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D

/-! Control 1 of `StapledStepAtColdTiltsAndSelfResettingGain4D`:
TC4 with `≤` in the place of the strict gap under the bar. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D Aperanton.TraceRung
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b ε bar : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (L : ℕ) [NeZero L] (hgap : swapDefect4D G s b L + ε ≤ bar)
    (hbnd : StapledStepBoundAtCold G s a b β ε bar L) :
    swapDefect4D G s β (2 * L) ≤ swapDefect4D G s b L + ε :=
  swapDefect4D_le_of_stapledStepBoundAtCold G hs a hβ hb hε L hgap hbnd
