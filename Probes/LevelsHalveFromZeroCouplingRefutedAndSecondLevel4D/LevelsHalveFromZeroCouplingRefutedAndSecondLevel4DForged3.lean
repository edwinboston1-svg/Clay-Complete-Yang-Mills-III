import Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D

/-! Control 3 of `LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D`:
LZ6 for a schedule that starts at the coupling 1, not at 0. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ) (h1 : βs 0 = 1)
    (hβs : ∀ j, 0 ≤ βs j) (htop : Tendsto βs atTop atTop)
    (hlev : ∀ (j N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep (βs j) (βs (j + 1)) K) : False :=
  levelsHalve_walk_hypothesis_false G C βs h1 hβs htop hlev
