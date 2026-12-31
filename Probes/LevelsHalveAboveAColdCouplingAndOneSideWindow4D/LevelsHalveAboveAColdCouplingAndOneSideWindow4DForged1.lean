import Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

/-! Control 1 of `LevelsHalveAboveAColdCouplingAndOneSideWindow4D`:
LC1 from a box under `1 / 80` in the place of `aW 4`. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (N : ℕ) [NeZero N] (hA : swapDefect4D G C.wilsonPlaq b N ≤ 1 / 80)
    (hlev : ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep b b' K) :
    swapDefect4D G C.wilsonPlaq b' (2 * N) ≤ 1 / 80 :=
  cold_next_of_levelsHalve G C hb hb' N hA hlev
