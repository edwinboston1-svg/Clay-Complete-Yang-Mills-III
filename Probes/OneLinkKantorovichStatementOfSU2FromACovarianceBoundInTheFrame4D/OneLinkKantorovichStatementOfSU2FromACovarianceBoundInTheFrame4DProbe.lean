/-
  Known answers of root 1539,
  OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D.
  KA1: `FrameCov` at a constant gives `FrameCov` at every larger constant.
  KA2: `FrameCov` for the tilts up to a norm gives `FrameCov` for the tilts up to every smaller
       norm.
  KA3: `tiltKR_of_frameCov` at the radius `1`.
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

namespace Aperanton.KantorovichRowProbe23

/-- KA1. -/
theorem ka1 {K K' κmax : ℝ} (h : FrameCov K κmax) (hK : K ≤ K') : FrameCov K' κmax :=
  fun B₀ hB hB1 kp hkp hs ψ hψm hlip ↦
    (h B₀ hB hB1 kp hkp hs ψ hψm hlip).trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))

/-- KA2. -/
theorem ka2 {K κmax κ' : ℝ} (h : FrameCov K κmax) (hκ : κ' ≤ κmax) : FrameCov K κ' :=
  fun B₀ hB hB1 kp hkp hs ψ hψm hlip ↦ h B₀ hB hB1 kp hkp (hs.trans hκ) ψ hψm hlip

/-- KA3. -/
theorem ka3 {K : ℝ} (hK0 : 0 ≤ K) (h : FrameCov K 2) : TiltKR K 1 :=
  tiltKR_of_frameCov hK0 (by rwa [mul_one])

end Aperanton.KantorovichRowProbe23

#print axioms Aperanton.KantorovichRowProbe23.ka1
#print axioms Aperanton.KantorovichRowProbe23.ka2
#print axioms Aperanton.KantorovichRowProbe23.ka3
