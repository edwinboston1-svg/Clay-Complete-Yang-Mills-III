import Aperanton.HilbertSchmidtWeightedSlabAndBandWeld4D

/-! Control 2 of `HilbertSchmidtWeightedSlabAndBandWeld4D`:
WS4 with the coupling bent in the defect. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.HilbertSchmidtWeightedSlabAndBandWeld4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (β' : ℝ)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] [NeZero (3 * (2 * N))]
    (q : ℕ) (α : Fin q → ℝ) (b c : ℕ) (hN : b + (q + 1) + c = N) :
    ((∑ i, α i) * (β * defectSlope (charPlaq G R) β (2 * N))) ^ 2 ≤
      (4 * (N : ℝ)) ^ 2 * (Real.exp (swapDefect4D G (charPlaq G R) β' (2 * N)) - 1) *
        (pairE G R β (2 * N) (slice4 N) (shiftSlab q) (fun p ↦ α p.1) (2 * b) (2 * c) -
          meanE G R β (2 * N) (slice4 N) (shiftSlab q) (fun p ↦ α p.1)
            ((q + 1) + 2 * b + 2 * c) ^ 2) :=
  sq_sum_mul_defectSlope_le G R hβ N q α b c hN
