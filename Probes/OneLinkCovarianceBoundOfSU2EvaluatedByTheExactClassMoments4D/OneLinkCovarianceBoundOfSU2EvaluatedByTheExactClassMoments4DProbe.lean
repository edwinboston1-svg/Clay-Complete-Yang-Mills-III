/-
  Known answers of root 1532,
  OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D.
  KA1: the character of the identity is `2`.
  KA2: the lower bound of the Haar integral of `exp (c · sc)` at `c = 0`.
  KA3: `1 + 1/2 ≤ cosh 1`.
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

namespace Aperanton.KantorovichRowProbe12

/-- KA1. -/
theorem ka1 : χ (1 : SU2Group) = 2 :=
  chi_one

/-- KA2. -/
theorem ka2 : (1 : ℝ) + 0 ^ 2 / 8 ≤ ∫ g, Real.exp (0 * sc g) ∂μH :=
  integral_exp_sc_ge 0

/-- KA3. -/
theorem ka3 : (1 : ℝ) + 1 ^ 2 / 2 ≤ Real.cosh 1 :=
  one_add_sq_div_two_le_cosh 1

end Aperanton.KantorovichRowProbe12

#print axioms Aperanton.KantorovichRowProbe12.ka1
#print axioms Aperanton.KantorovichRowProbe12.ka2
#print axioms Aperanton.KantorovichRowProbe12.ka3
