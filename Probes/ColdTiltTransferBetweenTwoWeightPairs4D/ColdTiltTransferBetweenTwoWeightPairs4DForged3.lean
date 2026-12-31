import Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

/-! Control 3 of `ColdTiltTransferBetweenTwoWeightPairs4D`:
CT7 concluding the gain at the step `2 δ` from steps of `δ`. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ} (hβ₁ : 0 ≤ β₁) (hδ : 0 ≤ δ)
    (hstep : ∀ b : ℝ, β₁ ≤ b → ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ M : ℕ, ∃ _ : NeZero M, ∃ as₀ as₁ : List ℝ, ∃ ε : ℝ, 0 ≤ ε ∧
        swapDefect4D G C.wilsonPlaq b (2 ^ as₀.length * M) + ε < 1 / 80 ∧
        PairTiltBoundAtCold G
          (blockAlong G C.continuous_wilsonPlaq as₀
            (wilsonTheory G C.continuous_wilsonPlaq b) M)
          (blockAlong G C.continuous_wilsonPlaq as₁
            (wilsonTheory G C.continuous_wilsonPlaq (b + δ)) M) ε (1 / 80)) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ (2 * δ) :=
  coldGain_of_blocked_pair_tilt_steps G C hβ₁ hδ hstep
