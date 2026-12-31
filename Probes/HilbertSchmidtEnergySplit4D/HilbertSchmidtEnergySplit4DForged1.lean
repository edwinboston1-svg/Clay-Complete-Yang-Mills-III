import Aperanton.HilbertSchmidtEnergySplit4D

/-! Control 1 of `HilbertSchmidtEnergySplit4D`:
ES2 with an odd time extent `2a + 1`. -/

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
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (a b n m k : ℕ) [NeZero n] [NeZero m] [NeZero k]
    (hn : 2 * a + 1 = n) (hm : 2 * b = m) (hk : n + m = k) :
    wilsonPartition4D G (charPlaq G R) β (cons4 k Ms) ≤
      wilsonPartition4D G (charPlaq G R) β (cons4 n Ms) *
        wilsonPartition4D G (charPlaq G R) β (cons4 m Ms) :=
  wilsonPartition4D_even_add_le G R hβ Ms a b n m k hn hm hk
