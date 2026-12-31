/-
  Known answers of root 1530,
  HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D.
  KA1: the Haar moment is `1 / (20 π)`.
  KA2: the Haar mean of the squared coordinate is `1/4`.
  KA3: the arc excess vanishes at the trace `0`.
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

namespace Aperanton.KantorovichRowProbe10

/-- KA1. -/
theorem ka1 : ∫ g, fhat (χ g) * (sc g ^ 2 - 1 / 4) ∂μH = 1 / (20 * Real.pi) :=
  haar_moment

/-- KA2. -/
theorem ka2 : ∫ g, sc g ^ 2 ∂μH = 1 / 4 :=
  integral_sc_sq

/-- KA3. -/
theorem ka3 : fhat 0 = 0 := by
  simp [fhat]

end Aperanton.KantorovichRowProbe10

#print axioms Aperanton.KantorovichRowProbe10.ka1
#print axioms Aperanton.KantorovichRowProbe10.ka2
#print axioms Aperanton.KantorovichRowProbe10.ka3
