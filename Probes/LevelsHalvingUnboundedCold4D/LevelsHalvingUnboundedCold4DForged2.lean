import Aperanton.LevelsHalvingUnboundedCold4D

/-! Control 2 of `LevelsHalvingUnboundedCold4D`:
LH2 without the anchor `βs 0 = 0`: the theorem is applied to every argument but that one. Lean
must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D
open Aperanton.LevelsHalvingUnboundedCold4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    (hβs : ∀ j, 0 ≤ βs j) (htop : Tendsto βs atTop atTop)
    (hlev : ∀ (j N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, LevelsHalve G (slice4 N) C.rep (βs j) (βs (j + 1)) K) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_levelsHalve_walk G C βs hβs htop hlev
