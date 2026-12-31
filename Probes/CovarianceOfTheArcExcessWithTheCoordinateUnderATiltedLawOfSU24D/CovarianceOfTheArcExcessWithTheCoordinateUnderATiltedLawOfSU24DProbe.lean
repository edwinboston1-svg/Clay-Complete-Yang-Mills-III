/-
  Known answers of root 1531,
  CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D.
  KA1: `sinh 1 ≤ 1 · shc 1`.
  KA2: the arc excess is an even function of the trace.
  KA3: the character changes sign under the reflection.
-/
import Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

namespace Aperanton.KantorovichRowProbe11

/-- KA1. -/
theorem ka1 : Real.sinh 1 ≤ 1 * shc 1 :=
  sinh_le_mul_shc (by norm_num) le_rfl

/-- KA2. -/
theorem ka2 (t : ℝ) : fhat (-t) = fhat t :=
  fhat_neg t

/-- KA3. -/
theorem ka3 (g : SU2Group) : χ (reflNeg g) = -χ g :=
  chi_refl' g

end Aperanton.KantorovichRowProbe11

#print axioms Aperanton.KantorovichRowProbe11.ka1
#print axioms Aperanton.KantorovichRowProbe11.ka2
#print axioms Aperanton.KantorovichRowProbe11.ka3
