import Aperanton.CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D

/-!
# Known answers of `CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D`

K1: at `N = 4`, an even side, the exponent `(N - 4) / N` is `0`: for every reading `r ≤ 1/86`
of the box of the side `4` at `β > 0` the absolute value of the curvature of the comparison of
the side `8` is at most `589824 * 4 ^ 7 * (44 * 4 + 35) * (2d + 1) ^ 2`.
K2: the bound of the absolute value gives back the bound from above of the module before.
K3: on the circle of four stops, `b = c = 0`: the square of the mean of a mirror layer is at
most the mean of the product of the two layers at opposite stops.
K4: on a stretch of length zero the statement on the slope reads `|0| ≤ 0`: the difference of
the slope at one coupling with itself is at most `0`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.PlaquetteWordTrace4D Aperanton.WordVarianceCluster4D
open Aperanton.HilbertSchmidtThermalShift4D Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.SlabPolynomialCluster4D
open Aperanton.TraceRung (slice4)
open Aperanton.Klitys (defectSlope defectCurvature)
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
open Aperanton.CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D

/-- K1. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    [NeZero (4 : ℕ)] [NeZero (2 * 4 : ℕ)] [NeZero (2 * (2 * 4) : ℕ)] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β 4 ≤ r) (hr86 : r ≤ 1 / 86) :
    |defectCurvature (charPlaq G R) β (2 * 4)| ≤
      589824 * (4 : ℝ) ^ 7 * (44 * 4 + 35) * (2 * (d : ℝ) + 1) ^ 2 := by
  have h := abs_defectCurvature_le_of_le G R hβ 4 (le_refl 4) ⟨2, rfl⟩ hr hr86
  have e4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [e4] at h
  have e : ((4 : ℝ) - 4) / 4 = 0 := by norm_num
  rw [e, Real.rpow_zero, mul_one] at h
  exact h

/-- K2. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] (hN : 4 ≤ N) (hNe : Even N)
    {r : ℝ} (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr86 : r ≤ 1 / 86) :
    defectCurvature (charPlaq G R) β (2 * N) ≤
      589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (2 * (d : ℝ) + 1) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) :=
  (le_abs_self _).trans (abs_defectCurvature_le_of_le G R hβ N hN hNe hr hr86)

/-- K3. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) [NeZero (4 : ℕ)] :
    layMean G R β 4 Ms ^ 2 ≤ layPair G R β 4 Ms ((2 * 0 + 2 : ℕ) : ZMod 4) :=
  sq_layMean_le_layPair G R hβ 0 0 4 (by norm_num)

/-- K4. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] (hN : 4 ≤ N) (hNe : Even N)
    {r : ℝ} (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr86 : r ≤ 1 / 86) :
    |defectSlope (charPlaq G R) β (2 * N) - defectSlope (charPlaq G R) β (2 * N)| ≤ 0 := by
  have h := abs_defectSlope_sub_le_of_le G R hβ (le_refl β) N hN hNe (r := r)
    (fun u hu ↦ by
      have hu' : u = β := le_antisymm hu.2 hu.1
      rw [hu']
      exact hr) hr86
  exact h.trans (le_of_eq (by ring))
