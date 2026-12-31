import Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D

/-! Control 3 of `HilbertSchmidtSlopeAndTwoPointWeld4D`:
HSS4 with a free factor on the right side. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] [NeZero (3 * (2 * N))] (b c : ℕ) (hN : b + 2 + c = N)
    (θ : ℝ) :
    (β * defectSlope (charPlaq G R) β (2 * N)) ^ 2 ≤
      θ * (4 * (N : ℝ)) ^ 2 * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1) *
        (pairE G R β (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) (2 * b) (2 * c) -
          meanE G R β (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * b + 2 * c) ^ 2) :=
  sq_mul_defectSlope_le G R hβ N b c hN
