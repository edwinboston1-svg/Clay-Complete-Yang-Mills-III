/-
  Known answers of root 1568,
  TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D.
  KA1: the scalar inequality at `y = 0`, where it is an equality.
  KA2: the bound of `shc` at `y = 2`.
  KA3: `sinh 1 ≤ 1 · cosh 1`.
  KA4: the transverse coordinate is at most two in absolute value.
  KA5: the variance bound at no tilt.
-/
import Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

namespace Aperanton.KantorovichRowProbe43

/-- KA1. -/
theorem ka1 : shc (0 : ℝ) ^ 2 * (3 - (0 : ℝ) ^ 2) ≤ 3 :=
  shc_sq_mul_le 0

/-- KA2. -/
theorem ka2 : shc 2 * (6 - (2 : ℝ) ^ 2) ≤ 6 :=
  shc_mul_le 2

/-- KA3. -/
theorem ka3 : Real.sinh 1 ≤ 1 * Real.cosh 1 :=
  sinh_le_mul_cosh zero_le_one

/-- KA4. -/
theorem ka4 (u k : SU2Group) : |tco u k| ≤ 2 :=
  abs_tco_le u k

/-- KA5. -/
theorem ka5 {u : SU2Group} (hu : χ u = 0) :
    (∫ k, Real.exp (0 * tco u k) ∂μH) * (∫ k, tco u k * tco u k * Real.exp (0 * tco u k) ∂μH) -
        (∫ k, tco u k * Real.exp (0 * tco u k) ∂μH) ^ 2 ≤
      4 / 3 * (∫ k, Real.exp (0 * tco u k) ∂μH) ^ 2 :=
  class_var_le hu 0

end Aperanton.KantorovichRowProbe43

#print axioms Aperanton.KantorovichRowProbe43.ka1
#print axioms Aperanton.KantorovichRowProbe43.ka2
#print axioms Aperanton.KantorovichRowProbe43.ka3
#print axioms Aperanton.KantorovichRowProbe43.ka4
#print axioms Aperanton.KantorovichRowProbe43.ka5
