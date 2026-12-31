import Aperanton.ColdGainOneTargetWeakCoupling4D

/-! Control 3 of `ColdGainOneTargetWeakCoupling4D`:
CG5 concluding the gain at the step `2 δ` from `LevelsHalve` over the step `δ`. Lean must refuse
it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.BalabanDefectDescent4D
open Aperanton.ColdGainOneTargetWeakCoupling4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ} (hβ₁ : 0 ≤ β₁) (hδ : 0 ≤ δ)
    (hlev : ∀ b : ℝ, β₁ ≤ b → ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b (b + δ) K) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ (2 * δ) :=
  coldGain_of_levelsHalve G C hβ₁ hδ hlev
