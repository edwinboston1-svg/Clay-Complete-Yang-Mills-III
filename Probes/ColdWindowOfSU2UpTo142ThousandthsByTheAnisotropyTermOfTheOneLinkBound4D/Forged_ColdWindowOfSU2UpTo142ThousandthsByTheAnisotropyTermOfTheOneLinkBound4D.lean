/-
  A forged claim against root 1542,
  ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D. STAKED 2026-12-19
  BEFORE THE RUN: the claim below says that the cold window of SU(2) reaches the coupling
  `143/1000`. The module holds the window up to `142/1000` and no larger coupling. The compile
  is to end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D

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
open Aperanton.FluxSurfaceGasTable
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D (su2ColdWindowUpTo_of_tiltKR)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D
open Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group
local notation "negOne" => ClayYangMillsDefs.su2NegOne

theorem forged_su2ColdWindowUpTo_142_thousandths : SU2ColdWindowUpTo (143 / 1000) :=
  su2ColdWindowUpTo_142_thousandths
