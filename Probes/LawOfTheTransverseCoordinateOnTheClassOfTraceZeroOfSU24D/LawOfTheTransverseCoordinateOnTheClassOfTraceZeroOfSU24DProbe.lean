/-
  Known answers of root 1567,
  LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D.
  KA1: the sine of the class angle at trace zero.
  KA2: the law at `s = 0`: total mass one.
  KA3: the trace is at most two in absolute value.
  KA4: the law at `s = 1`.
-/
import Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

namespace Aperanton.KantorovichRowProbe42

/-- KA1. -/
theorem ka1 : hsin 0 = 1 :=
  hsin_zero

/-- KA2. -/
theorem ka2 {u : SU2Group} (hu : χ u = 0) :
    ∫ k, Real.exp (0 * χ (u * (k * tracelessRef * k⁻¹))) ∂μH = 1 := by
  have h := class_law hu 0
  rwa [mul_zero, shc_zero] at h

/-- KA3. -/
theorem ka3 (g : SU2Group) : |χ g| ≤ 2 :=
  abs_chi_le g

/-- KA4. -/
theorem ka4 {u : SU2Group} (hu : χ u = 0) :
    ∫ k, Real.exp (1 * χ (u * (k * tracelessRef * k⁻¹))) ∂μH = shc 2 := by
  have h := class_law hu 1
  rwa [mul_one] at h

end Aperanton.KantorovichRowProbe42

#print axioms Aperanton.KantorovichRowProbe42.ka1
#print axioms Aperanton.KantorovichRowProbe42.ka2
#print axioms Aperanton.KantorovichRowProbe42.ka3
#print axioms Aperanton.KantorovichRowProbe42.ka4
