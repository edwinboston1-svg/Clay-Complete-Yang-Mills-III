/-
  Known answers of root 1534,
  OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D.
  KA1: the one-link Kantorovich statement at `(307/1000, 78/100)`.
  KA2: the window of root 1508, up to `2413/20000`, lies inside the window of this module.
  KA3: root 1305's `exists_cold_box_of_window` with this window: a cold box at the coupling
       `13/100`.
  KA4: root 1305's `anchor_of_window` with this window: a side whose last cold coupling is at
       least `13/100`.
  KA5: the Kantorovich row at `k = 307/1000`, `β = 13/100` is below `994/1000`.
  KA6: `(11 · 4 / (24 π²)) · log 2 < 13/100`: the one-loop shift of the coupling of SU(2) over
       one doubling of the side lies below the end of the window.
-/
import Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D (su2ColdWindowUpTo_of_tiltKR)
open Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D
open Aperanton.ClayYangMillsDefs (su2IsCompactConnectedSimpleLieGroup)
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D (dyadicLastColdSchedule)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group
local notation "negOne" => ClayYangMillsDefs.su2NegOne

namespace Aperanton.KantorovichRowProbe14

/-- KA1. -/
theorem ka1 : TiltKR (307 / 1000) (78 / 100) :=
  tiltKR_holds

/-- KA2. -/
theorem ka2 : SU2ColdWindowUpTo (2413 / 20000) :=
  su2ColdWindowUpTo_thirteen_hundredths.anti (by norm_num)

/-- KA3. -/
theorem ka3 : ∃ N : ℕ, 0 < N ∧ swapDefect4D SU2Group χ (13 / 100) N ≤ 1 / 80 :=
  exists_cold_box_of_window (by norm_num) su2ColdWindowUpTo_thirteen_hundredths

/-- KA4. -/
theorem ka4 : ∃ N : ℕ, 0 < N ∧
    (13 / 100 : ℝ) ≤ dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0 :=
  anchor_of_window (by norm_num) le_rfl su2ColdWindowUpTo_thirteen_hundredths

/-- KA5. -/
theorem ka5 :
    150 * (2 * (307 / 1000 : ℝ) * (13 / 100)) ^ 2 /
      (1 - 6 * (2 * (307 / 1000 : ℝ) * (13 / 100)) ^ 2) < 994 / 1000 := by
  norm_num

/-- KA6. -/
theorem ka6 : 11 * 4 / (24 * Real.pi ^ 2) * Real.log 2 < 13 / 100 := by
  have hπ : (31415 / 10000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d4
    linarith
  have hl : Real.log 2 < 6931471808 / 10000000000 := by
    have h := Real.log_two_lt_d9
    linarith
  have hπ2 : (31415 / 10000 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hπ (by norm_num) (by norm_num)
  have hden : (0 : ℝ) < 24 * Real.pi ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
  linarith

end Aperanton.KantorovichRowProbe14

#print axioms Aperanton.KantorovichRowProbe14.ka1
#print axioms Aperanton.KantorovichRowProbe14.ka2
#print axioms Aperanton.KantorovichRowProbe14.ka3
#print axioms Aperanton.KantorovichRowProbe14.ka4
#print axioms Aperanton.KantorovichRowProbe14.ka5
#print axioms Aperanton.KantorovichRowProbe14.ka6
