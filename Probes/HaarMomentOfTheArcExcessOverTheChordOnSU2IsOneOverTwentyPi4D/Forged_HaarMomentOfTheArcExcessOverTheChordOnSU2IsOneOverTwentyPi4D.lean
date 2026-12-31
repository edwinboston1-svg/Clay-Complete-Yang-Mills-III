/-
  A forged claim against root 1530,
  HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D. STAKED 2026-12-19 BEFORE THE
  RUN: the claim below says that the Haar moment of the arc excess against `sc² - 1/4` is `1 /
  (19 π)`. The module holds the value `1 / (20 π)`. The compile is to end with LEAN_RC=1 and one
  error, a type mismatch at the term of the claim.
-/
import Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

theorem forged_haar_moment : ∫ g, fhat (χ g) * (sc g ^ 2 - 1 / 4) ∂μH = 1 / (19 * Real.pi) :=
  haar_moment
