import Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

/-! Control 2 of `LevelsHalveAboveAColdCouplingAndOneSideWindow4D`:
LC3 with no cold coupling: a proof of `β₁ ≤ β₁` is given in its place. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ} (hβ₁ : 0 ≤ β₁) (hδ : 0 < δ)
    (hlev : ∀ b : ℝ, β₁ ≤ b → ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ N : ℕ, ∃ _ : NeZero N, swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 ∧
        ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_levelsHalve_at_one_side G C hβ₁ hδ (le_refl β₁) hlev
