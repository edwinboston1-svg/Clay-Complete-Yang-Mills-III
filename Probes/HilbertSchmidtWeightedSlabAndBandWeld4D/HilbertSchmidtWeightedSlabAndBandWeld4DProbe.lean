import Aperanton.HilbertSchmidtWeightedSlabAndBandWeld4D

/-! Known answers of `HilbertSchmidtWeightedSlabAndBandWeld4D`:
WS4 at one layer and the side `4`; WS4 with the weights `2` and `-1` at the side `6`;
WS3 on a pile of three layers; the slab form of two layers at the side `6`. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.HilbertSchmidtWeightedSlabAndBandWeld4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D

/-- WS4 at `q = 1`, `N = 2`, `b = c = 0`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (α : Fin 1 → ℝ) :
    ((∑ i, α i) * (β * defectSlope (charPlaq G R) β (2 * 2))) ^ 2 ≤
      (4 * ((2 : ℕ) : ℝ)) ^ 2 * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * 2)) - 1) *
        (pairE G R β (2 * 2) (slice4 2) (shiftSlab 1) (fun p ↦ α p.1) (2 * 0) (2 * 0) -
          meanE G R β (2 * 2) (slice4 2) (shiftSlab 1) (fun p ↦ α p.1)
            ((1 + 1) + 2 * 0 + 2 * 0) ^ 2) :=
  sq_sum_mul_defectSlope_le G R hβ 2 1 α 0 0 rfl

/-- WS4 at `q = 2` with the weights `2` and `-1`, `N = 3`, `b = c = 0`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) :
    ((∑ i, (![2, -1] : Fin 2 → ℝ) i) * (β * defectSlope (charPlaq G R) β (2 * 3))) ^ 2 ≤
      (4 * ((3 : ℕ) : ℝ)) ^ 2 * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * 3)) - 1) *
        (pairE G R β (2 * 3) (slice4 3) (shiftSlab 2)
            (fun p ↦ (![2, -1] : Fin 2 → ℝ) p.1) (2 * 0) (2 * 0) -
          meanE G R β (2 * 3) (slice4 3) (shiftSlab 2) (fun p ↦ (![2, -1] : Fin 2 → ℝ) p.1)
            ((2 + 1) + 2 * 0 + 2 * 0) ^ 2) :=
  sq_sum_mul_defectSlope_le G R hβ 3 2 ![2, -1] 0 0 rfl

/-- WS3 on a pile of three layers. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (α : Fin 3 → ℝ) (m s n : ℕ) [NeZero n] (hm : m + (3 + 1) = n) (hs : s + 2 = n) :
    meanE G R β n Ms (shiftSlab 3) (fun p ↦ α p.1) m =
      (∑ i, α i) * meanE G R β n Ms layerSlab (fun _ ↦ 1) s :=
  meanE_shiftSlab G R hβ Ms 3 α m s n hm hs

/-- The slab form of two whole layers at `N = 3`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) :
    (((2 : ℕ) : ℝ) * (β * defectSlope (charPlaq G R) β (2 * 3))) ^ 2 ≤
      (4 * ((3 : ℕ) : ℝ)) ^ 2 * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * 3)) - 1) *
        (pairE G R β (2 * 3) (slice4 3) (shiftSlab 2) (fun _ ↦ 1) (2 * 0) (2 * 0) -
          meanE G R β (2 * 3) (slice4 3) (shiftSlab 2) (fun _ ↦ 1)
            ((2 + 1) + 2 * 0 + 2 * 0) ^ 2) :=
  sq_card_mul_defectSlope_le_slab G R hβ 3 2 0 0 rfl
