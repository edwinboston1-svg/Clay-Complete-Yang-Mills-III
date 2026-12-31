import Aperanton.TiltRungLadderCrossoverAndWeakStep4D

/-! Control 2 of `TiltRungLadderCrossoverAndWeakStep4D`:
a rung read backwards: from a rung from `b'` to `b`, a cold coupling at `b'`. Lean must refuse
it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (h : TiltRung G C b' b) : ColdCoupling (swapDefect4D G C.wilsonPlaq) b' :=
  coldCoupling_of_tiltRung G C hb hb' h
