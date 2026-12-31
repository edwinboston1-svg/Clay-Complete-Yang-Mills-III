import Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D

/-! Control 3 of `StapledStepAtColdTiltsAndSelfResettingGain4D`:
TC5 with `aW k + ε ≤ 1 / 80` in the place of the strict inequality. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D Aperanton.TraceRung
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (k : ℕ) {β₁ δ ε : ℝ} (hβ₁ : 0 ≤ β₁)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hloss : W9Walk.aW k + ε ≤ 1 / 80)
    (hstep : ∀ b : ℝ, β₁ ≤ b → ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW k →
      ∃ a : ℝ, StapledStepBoundAtCold G C.wilsonPlaq a b (b + δ) ε (1 / 80) N) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ :=
  coldGain_of_stapled_steps_at_cold_tilts G C k hβ₁ hδ hε hloss hstep
