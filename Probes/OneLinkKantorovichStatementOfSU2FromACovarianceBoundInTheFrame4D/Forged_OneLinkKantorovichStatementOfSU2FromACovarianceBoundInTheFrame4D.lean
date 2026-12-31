/-
  A forged claim against root 1539,
  OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D. STAKED 2026-12-19 BEFORE THE
  RUN: the claim below says that `TiltKR K R` follows from the covariance bound in the frame for
  the tilts of norm at most `R / 2`, that is from `FrameCov K R`. The module holds the
  hypothesis `FrameCov K (2 R)`, the bound for the tilts of norm at most `R`. The compile is to
  end with LEAN_RC=1 and one error, a type mismatch at the argument `hFC` (the bound at `R`
  where the one at `2 R` is asked).
-/
import Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D
open Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group
local notation "negOne" => ClayYangMillsDefs.su2NegOne

theorem forged_tiltKR_of_frameCov {K R : ℝ} (hK0 : 0 ≤ K) (hFC : FrameCov K R) : TiltKR K R :=
  tiltKR_of_frameCov hK0 hFC
