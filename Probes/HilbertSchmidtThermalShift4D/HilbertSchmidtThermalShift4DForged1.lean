import Aperanton.HilbertSchmidtThermalShift4D

/-! Control 1 of `HilbertSchmidtThermalShift4D`: the coupling bent in the mean on the circle `2L`. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.HilbertSchmidtThermalShift4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (w : ℕ) (hw : ∀ i, (sl i).1.length = w) (b c L : ℕ) [NeZero L] [NeZero (2 * L)]
    [NeZero (3 * L)] (hL : 2 * (b + (w + 1) + c) = L)
    (β' : ℝ) :
    (meanE G R β' (2 * L) Ms sl a (3 * (w + 1) + 4 * b + 4 * c) -
        meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c)) ^ 2 ≤
      (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (3 * L) Ms) /
          wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) ^ 2 - 1) *
        (pairE G R β L Ms sl a (2 * b) (2 * c) -
          meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) ^ 2) :=
  wilson_hilbertSchmidt_shift G R hβ Ms sl a w hw b c L hL
