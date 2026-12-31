import Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D

/-! Known answers of `HilbertSchmidtSlopeAndTwoPointWeld4D`:
HSS1 at `h = 0`; HSS4 at the side `4` with no gap; HSS0 and HSS3 at the layer. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D

/-- HSS1 at `h = 0`. -/
example {I : Type*} [Fintype I] [DecidableEq I] (T : Matrix I I ℝ) (hT : Tᵀ = T) :
    (T ^ (6 * 0)).trace ≤ (T ^ (2 * 0)).trace * (T ^ (4 * 0)).trace :=
  trace_pow_six_le T hT 0

/-- HSS4 at `N = 2`, `b = c = 0`: the side `4`, the circles `4` and `8`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) :
    (β * defectSlope (charPlaq G R) β (2 * 2)) ^ 2 ≤
      (4 * ((2 : ℕ) : ℝ)) ^ 2 * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * 2)) - 1) *
        (pairE G R β (2 * 2) (slice4 2) layerSlab (fun _ ↦ 1) (2 * 0) (2 * 0) -
          meanE G R β (2 * 2) (slice4 2) layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * 0 + 2 * 0) ^ 2) :=
  sq_mul_defectSlope_le G R hβ 2 0 0 rfl

/-- HSS0 at the layer: the reflected covariance of one layer is nonnegative. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (b c L : ℕ) [NeZero L] (hL : 2 * (b + (1 + 1) + c) = L) :
    meanE G R β L Ms layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * b + 2 * c) ^ 2 ≤
      pairE G R β L Ms layerSlab (fun _ ↦ 1) (2 * b) (2 * c) :=
  wilson_reflected_cov_nonneg G R hβ Ms layerSlab (fun _ ↦ 1) 1 layerSlab_length b c L hL

/-- HSS3 on the torus of time extent `m + 2`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (m : ℕ) [NeZero (m + 2)] :
    β * ymExpect4D G (charPlaq G R) β (cons4 (m + 2) Ms) (plaqSum (charPlaq G R)) =
      ((m + 2 : ℕ) : ℝ) * meanE G R β (m + 2) Ms layerSlab (fun _ ↦ 1) m -
        β * ((d : ℝ) + 1) * (Fintype.card (Plaquette4D (cons4 (m + 2) Ms)) : ℝ) :=
  mul_expect_plaqSum_eq_layer G R hβ Ms m (m + 2) rfl
