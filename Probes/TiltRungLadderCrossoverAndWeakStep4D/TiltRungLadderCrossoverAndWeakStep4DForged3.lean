import Aperanton.TiltRungLadderCrossoverAndWeakStep4D

/-! Control 3 of `TiltRungLadderCrossoverAndWeakStep4D`:
TR4 with the step `0`. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hcold : ColdCoupling (swapDefect4D G C.wilsonPlaq) (b 0)) (J : ℕ)
    (hX : ∀ j < J, ColdCoupling (swapDefect4D G C.wilsonPlaq) (b j) →
      TiltRung G C (b j) (b (j + 1)))
    (hW : ∀ c : ℝ, b J ≤ c → ColdCoupling (swapDefect4D G C.wilsonPlaq) c →
      TiltRung G C c (c + 0)) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_tiltLadder_and_weak_rungs G C b hb hcold J hX (δ := 0)
    (le_refl (0 : ℝ)) hW
