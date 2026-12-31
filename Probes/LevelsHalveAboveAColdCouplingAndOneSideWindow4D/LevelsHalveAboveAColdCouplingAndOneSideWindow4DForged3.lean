import Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

/-! Control 3 of `LevelsHalveAboveAColdCouplingAndOneSideWindow4D`:
LC5 with a step that may be zero (`0 ≤ δ` in the place of `0 < δ`). Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hlev : ∀ B : ℝ, ∃ δ : ℝ, 0 ≤ δ ∧ ∀ b : ℝ, β₁ ≤ b → b ≤ B →
      ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ N : ℕ, ∃ _ : NeZero N, swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 ∧
        ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    ColdGainOn (swapDefect4D G C.wilsonPlaq) β₁ :=
  coldGainOn_of_levelsHalve_window G C hβ₁ hlev
