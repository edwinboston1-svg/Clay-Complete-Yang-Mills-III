/-
  A forged claim against root 1547,
  HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that the Haar moment of the arc excess against
  `sc⁴ - 1/8` is `107 / (2521 π)`. The module holds the value `107 / (2520 π)`. The compile is
  to end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

theorem forged_haar_moment4 : ∫ g, fhat (χ g) * (sc g ^ 4 - 1 / 8) ∂μH = 107 / (2521 * Real.pi) :=
  haar_moment4
