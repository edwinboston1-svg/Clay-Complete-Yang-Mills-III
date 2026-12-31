import Aperanton.TiltRungLadderCrossoverAndWeakStep4D

/-! Control 1 of `TiltRungLadderCrossoverAndWeakStep4D`:
the ladder with no cold base: a proof of `b 0 ≤ b 0` is given in its place. Lean must refuse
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
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (J : ℕ)
    (hX : ∀ j < J, ColdCoupling (swapDefect4D G C.wilsonPlaq) (b j) →
      TiltRung G C (b j) (b (j + 1))) :
    ColdCoupling (swapDefect4D G C.wilsonPlaq) (b J) :=
  coldCoupling_of_tiltLadder G C b hb (le_refl (b 0)) J hX
