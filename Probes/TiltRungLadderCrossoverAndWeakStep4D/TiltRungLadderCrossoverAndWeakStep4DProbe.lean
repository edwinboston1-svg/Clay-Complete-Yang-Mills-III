import Aperanton.TiltRungLadderCrossoverAndWeakStep4D

/-! Known answers of `TiltRungLadderCrossoverAndWeakStep4D`:
the ladder of no rungs returns its base; the hypothesis of CT7 (root 804) is the hypothesis of
TR2; TR6 at a cold box with no blocking. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D

/-- The ladder of no rungs. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hcold : ColdCoupling (swapDefect4D G C.wilsonPlaq) (b 0)) :
    ColdCoupling (swapDefect4D G C.wilsonPlaq) (b 0) :=
  coldCoupling_of_tiltLadder G C b hb hcold 0 fun j hj ↦ absurd hj (Nat.not_lt_zero j)

/-- The hypothesis of CT7, written out, is the hypothesis of TR2. -/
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
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ :=
  coldGain_of_tiltRungs G C hβ₁ hδ hstep

/-- TR6 at a cold box. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hA : swapDefect4D G s β N ≤ 1 / 80) :
    ∃ L : ℕ, ∃ _ : NeZero L, ∃ as : List ℝ,
      blockAlong G hs as (wilsonTheory G hs β) ∈
        {T : SideTheory G | theoryDefect G T L ≤ 1 / 80} :=
  (coldCoupling_iff_blocked_mem_allCold G hs hβ).mp ⟨N, hN, hA⟩
