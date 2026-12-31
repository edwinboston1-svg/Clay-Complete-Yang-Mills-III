/-
  Known answers of root 1549,
  OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D.
  KA1: three terms of the series of `cosh` at `z = 1`.
  KA2: the normalisation of an exponential tilt of the coordinate is at least one.
  KA3: the transverse variance of `frame_bound_exact` satisfies the lower bound of the next
       Turán level.
-/
import Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D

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
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

namespace Aperanton.KantorovichRowProbe34

/-- KA1. -/
theorem ka1 : 1 + (1 : ℝ) ^ 2 / 2 + (1 : ℝ) ^ 4 / 24 ≤ Real.cosh 1 :=
  one_add_sq_add_quart_le_cosh 1

/-- KA2. -/
theorem ka2 (c : ℝ) : 1 ≤ ∫ g, Real.exp (c * sc g) ∂μH := by
  have h := integral_exp_sc_ge4 c
  have h2 : 0 ≤ c ^ 2 := by positivity
  have h4 : 0 ≤ c ^ 4 := by positivity
  linarith

/-- KA3. -/
theorem ka3 {B₀ : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ}
    (hkp : 0 ≤ kp) :
    ∃ κ v : ℝ, 0 < v ∧ 1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v := by
  obtain ⟨κ, a, b, v, -, -, -, -, -, -, -, hv0, -, -, hvn, -, -, -⟩ :=
    frame_bound_exact hB hB1 hkp
  exact ⟨κ, v, hv0, hvn⟩

end Aperanton.KantorovichRowProbe34

#print axioms Aperanton.KantorovichRowProbe34.ka1
#print axioms Aperanton.KantorovichRowProbe34.ka2
#print axioms Aperanton.KantorovichRowProbe34.ka3
