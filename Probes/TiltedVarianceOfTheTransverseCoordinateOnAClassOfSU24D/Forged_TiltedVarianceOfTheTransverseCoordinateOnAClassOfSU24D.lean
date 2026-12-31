/-
  A forged claim against root 1568, TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the tilted variance of the
  transverse coordinate on the class is at most `5/4`. The module holds the bound `4/3`, which
  is the variance at no tilt. The compile is to end with LEAN_RC=1 and one error, a type
  mismatch at the term of the claim.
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

theorem forged_class_var_le {u : SU2Group} (hu : χ u = 0) (x : ℝ) :
    (∫ k, Real.exp (x * tco u k) ∂μH) *
          (∫ k, tco u k * tco u k * Real.exp (x * tco u k) ∂μH) -
        (∫ k, tco u k * Real.exp (x * tco u k) ∂μH) ^ 2 ≤
      5 / 4 * (∫ k, Real.exp (x * tco u k) ∂μH) ^ 2 :=
  class_var_le hu x
