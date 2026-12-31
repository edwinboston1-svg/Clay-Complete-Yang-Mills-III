/-
  Known answers of root 1547,
  HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D.
  KA1: the fourth moment of the coordinate.
  KA2: the sixth moment of the coordinate.
  KA3: the Haar moment against the fourth power is positive.
  KA4: the Haar moment against the sixth power.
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

namespace Aperanton.KantorovichRowProbe32

/-- KA1. -/
theorem ka1 : ∫ g, sc g ^ 4 ∂μH = 1 / 8 :=
  integral_sc_pow4

/-- KA2. -/
theorem ka2 : ∫ g, sc g ^ 6 ∂μH = 5 / 64 :=
  integral_sc_pow6

/-- KA3. -/
theorem ka3 : 0 < ∫ g, fhat (χ g) * (sc g ^ 4 - 1 / 8) ∂μH := by
  rw [haar_moment4]
  have h := Real.pi_pos
  positivity

/-- KA4. -/
theorem ka4 : ∫ g, fhat (χ g) * (sc g ^ 6 - 5 / 64) ∂μH = 233 / (6720 * Real.pi) :=
  haar_moment6

end Aperanton.KantorovichRowProbe32

#print axioms Aperanton.KantorovichRowProbe32.ka1
#print axioms Aperanton.KantorovichRowProbe32.ka2
#print axioms Aperanton.KantorovichRowProbe32.ka3
#print axioms Aperanton.KantorovichRowProbe32.ka4
