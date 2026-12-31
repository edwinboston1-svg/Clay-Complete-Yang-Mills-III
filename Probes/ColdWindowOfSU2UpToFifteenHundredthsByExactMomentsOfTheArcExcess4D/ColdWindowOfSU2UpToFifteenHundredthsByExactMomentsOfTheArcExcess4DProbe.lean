/-
  Known answers of root 1553,
  ColdWindowOfSU2UpToFifteenHundredthsByExactMomentsOfTheArcExcess4D.
  KA1: the one-link Kantorovich statement at `(667/2500, 9/10)`.
  KA2: the same constant at the radius `852/1000` of root 1542, where that root holds
       `2819/10000`.
  KA3: the window up to `142/1000` of root 1542 lies inside the window of this module.
  KA4: root 1305's `exists_cold_box_of_window` with this window: a cold box at the coupling
       `15/100`.
  KA5: root 1305's `anchor_of_window` with this window: a side whose last cold coupling is at
       least `15/100`.
  KA6: the Kantorovich row at `k = 667/2500`, `β = 15/100` is below `4997/5000`.
  KA7: the Kantorovich row at `k = 667/2500`, `β = 142/1000` is below `223/250`.
-/
import Aperanton.ColdWindowOfSU2UpToFifteenHundredthsByExactMomentsOfTheArcExcess4D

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
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (xpoly lamK)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (lamK_nonneg)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D (frame_bound_exact)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D
open Aperanton.ColdWindowOfSU2UpToFifteenHundredthsByExactMomentsOfTheArcExcess4D
open Aperanton.ClayYangMillsDefs (su2IsCompactConnectedSimpleLieGroup)
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D (dyadicLastColdSchedule)
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D (tiltKR_mono)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

namespace Aperanton.KantorovichRowProbe38

/-- KA1. -/
theorem ka1 : TiltKR (667 / 2500) (9 / 10) :=
  tiltKR_holds_exact

/-- KA2. -/
theorem ka2 : TiltKR (667 / 2500) (852 / 1000) :=
  tiltKR_mono tiltKR_holds_exact (by norm_num)

/-- KA3. -/
theorem ka3 : SU2ColdWindowUpTo (142 / 1000) :=
  su2ColdWindowUpTo_fifteen_hundredths.anti (by norm_num)

/-- KA4. -/
theorem ka4 : ∃ N : ℕ, 0 < N ∧ swapDefect4D SU2Group χ (15 / 100) N ≤ 1 / 80 :=
  exists_cold_box_of_window (by norm_num) su2ColdWindowUpTo_fifteen_hundredths

/-- KA5. -/
theorem ka5 : ∃ N : ℕ, 0 < N ∧
    (15 / 100 : ℝ) ≤ dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0 :=
  anchor_of_window (by norm_num) le_rfl su2ColdWindowUpTo_fifteen_hundredths

/-- KA6. -/
theorem ka6 :
    150 * (2 * (667 / 2500 : ℝ) * (15 / 100)) ^ 2 /
      (1 - 6 * (2 * (667 / 2500 : ℝ) * (15 / 100)) ^ 2) < 4997 / 5000 := by
  norm_num

/-- KA7. -/
theorem ka7 :
    150 * (2 * (667 / 2500 : ℝ) * (142 / 1000)) ^ 2 /
      (1 - 6 * (2 * (667 / 2500 : ℝ) * (142 / 1000)) ^ 2) < 223 / 250 := by
  norm_num

end Aperanton.KantorovichRowProbe38

#print axioms Aperanton.KantorovichRowProbe38.ka1
#print axioms Aperanton.KantorovichRowProbe38.ka2
#print axioms Aperanton.KantorovichRowProbe38.ka3
#print axioms Aperanton.KantorovichRowProbe38.ka4
#print axioms Aperanton.KantorovichRowProbe38.ka5
#print axioms Aperanton.KantorovichRowProbe38.ka6
#print axioms Aperanton.KantorovichRowProbe38.ka7
