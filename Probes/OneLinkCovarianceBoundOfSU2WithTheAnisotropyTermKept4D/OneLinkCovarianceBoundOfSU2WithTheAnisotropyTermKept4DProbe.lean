/-
  Known answers of root 1538,
  OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D.
  KA1: `ab_cube_le` at `a = 3/5`, `b = 4/5`.
  KA2: `ab_cube_le` at `a = 1`, `b = 0`.
  KA3: the transverse variance of `frame_bound_kept` lies between the two curves `(κ² + 4) v² +
       3 v = 1` and `(2/3) κ² v² + 4 v = 1`.
-/
import Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D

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
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

namespace Aperanton.KantorovichRowProbe22

/-- KA1. -/
theorem ka1 :
    (3 / 5 : ℝ) * (4 / 5) ^ 3 ≤
      3 / 5 * (3 / 5 - 3 / 2 * (4 / 5) * ((3 / 5) ^ 2 - (4 / 5) ^ 2)) :=
  ab_cube_le (by norm_num) (by norm_num) (by norm_num)

/-- KA2. -/
theorem ka2 : (1 : ℝ) * 0 ^ 3 ≤ 1 * (1 - 3 / 2 * 0 * (1 ^ 2 - 0 ^ 2)) :=
  ab_cube_le (by norm_num) (by norm_num) (by norm_num)

/-- KA3. -/
theorem ka3 {B₀ : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ}
    (hkp : 0 ≤ kp) :
    ∃ κ v : ℝ, 0 < v ∧ v ≤ 1 / 4 ∧ 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v ∧
      2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1 := by
  obtain ⟨κ, a, b, v, -, -, -, -, -, -, -, hv0, hv4, hvlo, hvan, -, -⟩ :=
    frame_bound_kept hB hB1 hkp
  exact ⟨κ, v, hv0, hv4, hvlo, hvan⟩

end Aperanton.KantorovichRowProbe22

#print axioms Aperanton.KantorovichRowProbe22.ka1
#print axioms Aperanton.KantorovichRowProbe22.ka2
#print axioms Aperanton.KantorovichRowProbe22.ka3
