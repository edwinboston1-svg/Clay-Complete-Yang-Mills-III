/-
  A forged claim against root 1532,
  OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D. STAKED 2026-12-19 BEFORE THE
  RUN: the claim below says that the Haar integral of `exp (c · sc)` is at least `1 + c² / 7`.
  The module holds the lower bound `1 + c² / 8`. The compile is to end with LEAN_RC=1 and one
  error, a type mismatch at the term of the claim.
-/
import Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D (sqrt_qn_smul_rho)
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

theorem forged_integral_exp_sc_ge (c : ℝ) : 1 + c ^ 2 / 7 ≤ ∫ g, Real.exp (c * sc g) ∂μH :=
  integral_exp_sc_ge c
