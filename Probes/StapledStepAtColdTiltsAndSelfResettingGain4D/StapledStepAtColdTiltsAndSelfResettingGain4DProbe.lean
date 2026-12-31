import Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D

/-! Known answers of `StapledStepAtColdTiltsAndSelfResettingGain4D`:
the library's whole-tilt bound, through TC3 and TC4, returns the conclusion of the library's own
transfer; the two ends of the tilted defect; TC5 at depth 4 with the loss 1/100. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D Aperanton.TraceRung
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D

/-- The library's bound along the whole tilt, through the cold-tilt form, gives the library's
    conclusion. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b ε : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (L : ℕ) [NeZero L] (h : StapledStepBound G s a b β ε L) :
    swapDefect4D G s β (2 * L) ≤ swapDefect4D G s b L + ε :=
  swapDefect4D_le_of_stapledStepBoundAtCold G hs a hβ hb hε L
    (lt_add_one (swapDefect4D G s b L + ε))
    (stapledStepBoundAtCold_of_stapledStepBound G (swapDefect4D G s b L + ε + 1) h)

/-- The tilted defect at the tilt 0 is the coarse defect. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (a β b : ℝ) (L : ℕ) [NeZero L] :
    tiltDefect G s a β b L 0 = swapDefect4D G s b L :=
  tiltDefect_zero G s a β b L

/-- The tilted defect at the tilt 1 is the fine defect on the doubled side. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) (L : ℕ)
    [NeZero L] : tiltDefect G s a β b L 1 = swapDefect4D G s β (2 * L) :=
  tiltDefect_one G hs a hβ hb L

/-- TC5 at depth 4 with the loss 1/100. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ} (hβ₁ : 0 ≤ β₁) (hδ : 0 ≤ δ)
    (hstep : ∀ b : ℝ, β₁ ≤ b → ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 →
      ∃ a : ℝ, StapledStepBoundAtCold G C.wilsonPlaq a b (b + δ) (1 / 100) (1 / 80) N) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ :=
  coldGain_of_stapled_steps_at_cold_tilts G C 4 hβ₁ hδ (by norm_num)
    (by have h := aW_four_le; linarith) hstep
