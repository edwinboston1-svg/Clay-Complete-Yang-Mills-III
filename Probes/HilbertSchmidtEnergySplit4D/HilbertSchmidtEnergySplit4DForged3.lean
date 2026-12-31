import Aperanton.HilbertSchmidtEnergySplit4D

/-! Control 3 of `HilbertSchmidtEnergySplit4D`:
ES5 handed `t ≤ 0` in the place of `0 ≤ t`. -/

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
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] [NeZero (3 * (2 * N))]
    (b c j : ℕ) [NeZero (2 * N + 2 * j)] [NeZero (2 * (2 * N) + 2 * j)]
    [NeZero (2 * N + 4 * j)] (hN : b + 2 + c = N) {t : ℝ} (ht : t ≤ 0) :
    β * defectSlope (charPlaq G R) β (2 * N) ≤
      4 * (N : ℝ) * (t * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1) +
        Real.sqrt ((wilsonPartition4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) *
            wilsonPartition4D G (charPlaq G R) β (cons4 (3 * (2 * N)) (slice4 N)) /
            wilsonPartition4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N)) ^ 2 - 1) *
          (pairE G R β (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) (2 * b) (2 * c) -
            meanE G R β (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * b + 2 * c) ^ 2 +
            2 * t * (meanE G R β (2 * N + 2 * j) (slice4 N) layerSlab (fun _ ↦ 1)
                ((1 + 1) + 2 * b + 2 * c + 2 * j) -
              meanE G R β (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * b + 2 * c)) +
            t ^ 2 * (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * N + 4 * j) (slice4 N)) *
              wilsonPartition4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) /
              wilsonPartition4D G (charPlaq G R) β (cons4 (2 * N + 2 * j) (slice4 N)) ^ 2 -
              1)))) :=
  mul_defectSlope_le_energy_split G R hβ N b c j hN ht
