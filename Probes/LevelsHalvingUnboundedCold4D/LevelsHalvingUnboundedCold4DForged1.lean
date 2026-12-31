import Aperanton.LevelsHalvingUnboundedCold4D

/-! Control 1 of `LevelsHalvingUnboundedCold4D`:
LH1 concluding the comparison at the SAME time `n` on both sides. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D
open Aperanton.LevelsHalvingUnboundedCold4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d) {β₀ β₁ : ℝ}
    (h : LevelsHalve G M R β₀ β₁ K) (n : ℕ) :
    normTrace G M R β₁ K n ≤ normTrace G M R β₀ K n :=
  normTrace_double_le_of_levelsHalve G M R h n
