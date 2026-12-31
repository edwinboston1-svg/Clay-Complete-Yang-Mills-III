/-
  Known answers of root 1576,
  ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D.
  KA1: the one-link Kantorovich statement at `(2549/10000, 471/500)`.
  KA2: the window up to `15/100` of root 1553 lies inside the window of this module.
  KA3: root 1305's `exists_cold_box_of_window` with this window: a cold box at the coupling
       `157/1000`.
  KA4: root 1305's `anchor_of_window` with this window: a side whose last cold coupling is at
       least `157/1000`.
  KA5: the Kantorovich row at `k = 2549/10000`, `β = 157/1000` is below `1999/2000`.
-/
import Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D (su2ColdWindowUpTo_of_tiltKR)
open Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (xpoly lamK)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (lamK_nonneg)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D (frame_cov_le_var)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheClassWeightsComparedByTheirVariance4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D (Tfun5)
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D
open Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D
open Aperanton.ClayYangMillsDefs (su2IsCompactConnectedSimpleLieGroup)
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D (dyadicLastColdSchedule)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

namespace Aperanton.KantorovichRowProbe51

/-- KA1. -/
theorem ka1 : TiltKR (2549 / 10000) (471 / 500) :=
  tiltKR_holds_var

/-- KA2. -/
theorem ka2 : SU2ColdWindowUpTo (15 / 100) :=
  su2ColdWindowUpTo_157_thousandths.anti (by norm_num)

/-- KA3. -/
theorem ka3 : ∃ N : ℕ, 0 < N ∧ swapDefect4D SU2Group χ (157 / 1000) N ≤ 1 / 80 :=
  exists_cold_box_of_window (by norm_num) su2ColdWindowUpTo_157_thousandths

/-- KA4. -/
theorem ka4 : ∃ N : ℕ, 0 < N ∧
    (157 / 1000 : ℝ) ≤ dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0 :=
  anchor_of_window (by norm_num) le_rfl su2ColdWindowUpTo_157_thousandths

/-- KA5. -/
theorem ka5 :
    150 * (2 * (2549 / 10000 : ℝ) * (157 / 1000)) ^ 2 /
      (1 - 6 * (2 * (2549 / 10000 : ℝ) * (157 / 1000)) ^ 2) < 1999 / 2000 := by
  norm_num

end Aperanton.KantorovichRowProbe51

#print axioms Aperanton.KantorovichRowProbe51.ka1
#print axioms Aperanton.KantorovichRowProbe51.ka2
#print axioms Aperanton.KantorovichRowProbe51.ka3
#print axioms Aperanton.KantorovichRowProbe51.ka4
#print axioms Aperanton.KantorovichRowProbe51.ka5
