/-
  Known answers of root 1542,
  ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D.
  KA1: the one-link Kantorovich statement at `(2819/10000, 852/1000)`.
  KA2: the same constant at the radius `78/100` of the first set, where that set holds
       `307/1000`.
  KA3: the window up to `13/100` of the first set lies inside the window of this module.
  KA4: root 1305's `exists_cold_box_of_window` with this window: a cold box at the coupling
       `142/1000`.
  KA5: root 1305's `anchor_of_window` with this window: a side whose last cold coupling is at
       least `142/1000`.
  KA6: the Kantorovich row at `k = 2819/10000`, `β = 142/1000` is below `9999/10000`.
  KA7: the Kantorovich row at `k = 2819/10000`, `β = 14/100` is below `971/1000`.
  KA8: the Kantorovich row at `k = 2819/10000`, `β = 13/100` is below `833/1000`.
-/
import Aperanton.ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D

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
open Aperanton.FluxSurfaceGasTable
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D (su2ColdWindowUpTo_of_tiltKR)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D
open Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D
open Aperanton.ClayYangMillsDefs (su2IsCompactConnectedSimpleLieGroup)
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D (dyadicLastColdSchedule)
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D (tiltKR_mono)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group
local notation "negOne" => ClayYangMillsDefs.su2NegOne

namespace Aperanton.KantorovichRowProbe26

/-- KA1. -/
theorem ka1 : TiltKR (2819 / 10000) (852 / 1000) :=
  tiltKR_holds_kept

/-- KA2. -/
theorem ka2 : TiltKR (2819 / 10000) (78 / 100) :=
  tiltKR_mono tiltKR_holds_kept (by norm_num)

/-- KA3. -/
theorem ka3 : SU2ColdWindowUpTo (13 / 100) :=
  su2ColdWindowUpTo_142_thousandths.anti (by norm_num)

/-- KA4. -/
theorem ka4 : ∃ N : ℕ, 0 < N ∧ swapDefect4D SU2Group χ (142 / 1000) N ≤ 1 / 80 :=
  exists_cold_box_of_window (by norm_num) su2ColdWindowUpTo_142_thousandths

/-- KA5. -/
theorem ka5 : ∃ N : ℕ, 0 < N ∧
    (142 / 1000 : ℝ) ≤ dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0 :=
  anchor_of_window (by norm_num) le_rfl su2ColdWindowUpTo_142_thousandths

/-- KA6. -/
theorem ka6 :
    150 * (2 * (2819 / 10000 : ℝ) * (142 / 1000)) ^ 2 /
      (1 - 6 * (2 * (2819 / 10000 : ℝ) * (142 / 1000)) ^ 2) < 9999 / 10000 := by
  norm_num

/-- KA7. -/
theorem ka7 :
    150 * (2 * (2819 / 10000 : ℝ) * (14 / 100)) ^ 2 /
      (1 - 6 * (2 * (2819 / 10000 : ℝ) * (14 / 100)) ^ 2) < 971 / 1000 := by
  norm_num

/-- KA8. -/
theorem ka8 :
    150 * (2 * (2819 / 10000 : ℝ) * (13 / 100)) ^ 2 /
      (1 - 6 * (2 * (2819 / 10000 : ℝ) * (13 / 100)) ^ 2) < 833 / 1000 := by
  norm_num

end Aperanton.KantorovichRowProbe26

#print axioms Aperanton.KantorovichRowProbe26.ka1
#print axioms Aperanton.KantorovichRowProbe26.ka2
#print axioms Aperanton.KantorovichRowProbe26.ka3
#print axioms Aperanton.KantorovichRowProbe26.ka4
#print axioms Aperanton.KantorovichRowProbe26.ka5
#print axioms Aperanton.KantorovichRowProbe26.ka6
#print axioms Aperanton.KantorovichRowProbe26.ka7
#print axioms Aperanton.KantorovichRowProbe26.ka8
