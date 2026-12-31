/-
  A forged claim against root 1567, LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the exponential moment of the
  transverse coordinate on the class of trace zero is `shc (3 s)`. The module holds the value
  `shc (2 s)`. The compile is to end with LEAN_RC=1 and one error, a type mismatch at the term
  of the claim.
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

theorem forged_class_law {u : SU2Group} (hu : χ u = 0) (s : ℝ) :
    ∫ k, Real.exp (s * χ (u * (k * tracelessRef * k⁻¹))) ∂μH = shc (3 * s) :=
  class_law hu s
