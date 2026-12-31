/-
  A forged claim against root 1548,
  CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D. STAKED 2026-12-19 BEFORE
  THE RUN: the claim below says that the covariance of the arc excess with the coordinate is
  bounded with half the chord slope `lamK kp / 2` of the kernel. The module holds the bound with
  the chord slope `lamK kp`. The compile is to end with LEAN_RC=1 and one error, a type mismatch
  at the term of the claim.
-/
import Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

variable {B₀ : Matrix (Fin 2) (Fin 2) ℂ}

theorem forged_X_le_exact (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ} (hkp : 0 ≤ kp) :
    (∫ g, dens B₀ kp g ∂μH) * (∫ g, fhat (χ g) * sc g * dens B₀ kp g ∂μH) -
        (∫ g, fhat (χ g) * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
      kp * xpoly (shc (2 * Real.sqrt (qn B₀)) - 1) (lamK kp / 2) / Real.pi :=
  X_le_exact hB hB1 hkp
