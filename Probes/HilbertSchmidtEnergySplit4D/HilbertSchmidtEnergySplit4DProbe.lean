import Aperanton.HilbertSchmidtEnergySplit4D

/-! Known answers of `HilbertSchmidtEnergySplit4D`:
ES1 at `a = b = 0`; ES2 at the time extents `2`, `2`, `4`; the ratio of ES2 against the
defect; ES5 at the side `4` with no gap. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.HilbertSchmidtEnergySplit4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D

/-- ES1 at `a = b = 0`. -/
example {I : Type*} [Fintype I] [DecidableEq I] (T : Matrix I I ℝ) (hT : Tᵀ = T) :
    (T ^ (2 * 0 + 2 * 0)).trace ≤ (T ^ (2 * 0)).trace * (T ^ (2 * 0)).trace :=
  trace_pow_even_add_le T hT 0 0

/-- ES2 at `a = b = 1`: `Z(4) ≤ Z(2) Z(2)`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    wilsonPartition4D G (charPlaq G R) β (cons4 4 Ms) ≤
      wilsonPartition4D G (charPlaq G R) β (cons4 2 Ms) *
        wilsonPartition4D G (charPlaq G R) β (cons4 2 Ms) :=
  wilsonPartition4D_even_add_le G R hβ Ms 1 1 2 2 4 rfl rfl rfl

/-- ES2, second half, at a free even extent. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (h j L : ℕ) [NeZero L] [NeZero (2 * L)] [NeZero (L + 2 * j)] [NeZero (2 * L + 2 * j)]
    (hL : 2 * h = L) :
    wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) *
        wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L + 2 * j) Ms) /
        (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 (L + 2 * j) Ms)) ≤
      Real.exp (exactAxis0Defect G R β L Ms) :=
  energy_ratio_le_exp_defect G R hβ Ms h j L hL

/-- ES5 at `N = 2`, `b = c = 0`: the side `4`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (j : ℕ)
    [NeZero (2 * 2 + 2 * j)] [NeZero (2 * (2 * 2) + 2 * j)] [NeZero (2 * 2 + 4 * j)]
    {t : ℝ} (ht : 0 ≤ t) :
    β * defectSlope (charPlaq G R) β (2 * 2) ≤
      4 * ((2 : ℕ) : ℝ) * (t * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * 2)) - 1) +
        Real.sqrt ((wilsonPartition4D G (charPlaq G R) β (cons4 (2 * 2) (slice4 2)) *
            wilsonPartition4D G (charPlaq G R) β (cons4 (3 * (2 * 2)) (slice4 2)) /
            wilsonPartition4D G (charPlaq G R) β (cons4 (2 * (2 * 2)) (slice4 2)) ^ 2 - 1) *
          (pairE G R β (2 * 2) (slice4 2) layerSlab (fun _ ↦ 1) (2 * 0) (2 * 0) -
            meanE G R β (2 * 2) (slice4 2) layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * 0 + 2 * 0) ^ 2 +
            2 * t * (meanE G R β (2 * 2 + 2 * j) (slice4 2) layerSlab (fun _ ↦ 1)
                ((1 + 1) + 2 * 0 + 2 * 0 + 2 * j) -
              meanE G R β (2 * 2) (slice4 2) layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * 0 + 2 * 0)) +
            t ^ 2 * (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * 2 + 4 * j) (slice4 2)) *
              wilsonPartition4D G (charPlaq G R) β (cons4 (2 * 2) (slice4 2)) /
              wilsonPartition4D G (charPlaq G R) β (cons4 (2 * 2 + 2 * j) (slice4 2)) ^ 2 -
              1)))) :=
  mul_defectSlope_le_energy_split G R hβ 2 0 0 j rfl ht
