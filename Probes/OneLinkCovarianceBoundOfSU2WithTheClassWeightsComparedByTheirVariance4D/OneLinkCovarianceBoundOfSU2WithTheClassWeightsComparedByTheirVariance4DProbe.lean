/-
  Known answers of root 1570,
  OneLinkCovarianceBoundOfSU2WithTheClassWeightsComparedByTheirVariance4D.
  KA1: the transverse variance of `frame_bound_var` lies in `(0, 1/4]`, for every `t`.
-/
import Aperanton.OneLinkCovarianceBoundOfSU2WithTheClassWeightsComparedByTheirVariance4D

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
open Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D (vq_lower_sharp)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D (ab_cube_le)
open Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D (vq_lower_next)
open Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D (integral_exp_sc_ge4)
open Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D (excT)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheClassWeightsComparedByTheirVariance4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

namespace Aperanton.KantorovichRowProbe45

/-- KA1. -/
theorem ka1 {B₀ : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ}
    (hkp : 0 ≤ kp) (t : ℝ) : ∃ κ v : ℝ, 0 ≤ κ ∧ 0 < v ∧ v ≤ 1 / 4 := by
  obtain ⟨κ, a, b, v, hκ0, -, -, -, -, -, -, hv0, hv4, -, -, -, -, -⟩ :=
    frame_bound_var hB hB1 hkp t
  exact ⟨κ, v, hκ0, hv0, hv4⟩

end Aperanton.KantorovichRowProbe45

#print axioms Aperanton.KantorovichRowProbe45.ka1
