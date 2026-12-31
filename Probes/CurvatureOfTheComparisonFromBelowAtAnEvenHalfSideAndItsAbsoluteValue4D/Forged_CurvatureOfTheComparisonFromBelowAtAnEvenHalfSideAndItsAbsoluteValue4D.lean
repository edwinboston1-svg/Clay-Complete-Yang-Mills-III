import Aperanton.CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D

/-!
# A forged claim on `CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D`

The bound of the absolute value of the curvature of the comparison with no hypothesis that the
side `N` is even. The proof of the bound from below takes the covariance of the two layers at
opposite stops of the circle of `2N` stops to be nonnegative, a statement on a reflected pair
with an even number of free slices on each side, which is `N - 2` here. Staked before the run:
the kernel refuses it with one error, an application type mismatch at the argument in the place
of `Even N`, where `4 ≤ N` is given.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.Klitys (defectCurvature)
open Aperanton.CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] (hN : 4 ≤ N)
    {r : ℝ} (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr86 : r ≤ 1 / 86) :
    |defectCurvature (charPlaq G R) β (2 * N)| ≤
      589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (2 * (d : ℝ) + 1) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) :=
  abs_defectCurvature_le_of_le G R hβ N hN hN hr hr86
