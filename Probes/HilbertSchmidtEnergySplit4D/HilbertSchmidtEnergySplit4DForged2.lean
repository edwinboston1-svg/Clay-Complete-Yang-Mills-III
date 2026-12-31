import Aperanton.HilbertSchmidtEnergySplit4D

/-! Control 2 of `HilbertSchmidtEnergySplit4D`:
ES4 with the coupling bent in the mean on the circle `L + 2j`. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.HilbertSchmidtEnergySplit4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (β' : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (w : ℕ) (hw : ∀ i, (sl i).1.length = w) (b c L j : ℕ) [NeZero L] [NeZero (2 * L)]
    [NeZero (3 * L)] [NeZero (L + 2 * j)] [NeZero (2 * L + 2 * j)] [NeZero (L + 4 * j)]
    (hL : 2 * (b + (w + 1) + c) = L) (t : ℝ) :
    (meanE G R β (2 * L) Ms sl a (3 * (w + 1) + 4 * b + 4 * c) -
        meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) +
        t * (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
            wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L + 2 * j) Ms) /
            (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) *
              wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms)) - 1)) ^ 2 ≤
      (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (3 * L) Ms) /
          wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) ^ 2 - 1) *
        (pairE G R β L Ms sl a (2 * b) (2 * c) -
          meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c) ^ 2 +
          2 * t * (meanE G R β' (L + 2 * j) Ms sl a ((w + 1) + 2 * b + 2 * c + 2 * j) -
            meanE G R β L Ms sl a ((w + 1) + 2 * b + 2 * c)) +
          t ^ 2 * (wilsonPartition4D G (charPlaq G R) β (cons4 (L + 4 * j) Ms) *
            wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) /
            wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms) ^ 2 - 1)) :=
  wilson_hilbertSchmidt_energy_shift G R hβ Ms sl a w hw b c L j hL t
