/-
  Known answers of root 1583,
  ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D.
  KA1: the one-link Kantorovich statement at `(2549/10000, 561/500)`.
  KA2: the window up to `157/1000` lies inside the window of this module.
  KA3: the threshold of the record, `73/400`, is at most `187/1000`.
  KA4: root 1305's `exists_cold_box_of_window` with this window: a cold box at the coupling
       `187/1000`.
  KA5: root 1305's `anchor_of_fluxSurfaceGasWindowStatement` with the statement `FS5`: a side
       whose last cold coupling is at least `73/400`.
  KA6: the condition of the row at `k = 2549/10000`, `β = 187/1000`.
  KA7: on the strip `471/250 ≤ κ ≤ 248/125` the bound is below `1/3`.
-/
import Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D (shc_le_of_exp_le)
open Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
open Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D
open Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D

namespace Aperanton.KantorovichRowProbe67

/-- KA1. -/
theorem ka1 : TiltKR (2549 / 10000) (561 / 500) :=
  tiltKR_holds_wide

/-- KA2. -/
theorem ka2 : SU2ColdWindowUpTo (157 / 1000) :=
  su2ColdWindowUpTo_187_thousandths.anti (by norm_num)

/-- KA3. -/
theorem ka3 : recordThreshold ≤ (187 / 1000 : ℝ) := by
  norm_num [recordThreshold]

/-- KA4. -/
theorem ka4 : ∃ N : ℕ, 0 < N ∧
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) (187 / 1000) N ≤ 1 / 80 :=
  exists_cold_box_of_window (by norm_num) su2ColdWindowUpTo_187_thousandths

/-- KA5. -/
theorem ka5 : ∃ N : ℕ, 0 < N ∧
    recordThreshold ≤ dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0 :=
  anchor_of_fluxSurfaceGasWindowStatement fluxSurfaceGasWindowStatement_holds le_rfl

/-- KA6. -/
theorem ka6 : 110 * (2 * (2549 / 10000 : ℝ) * (187 / 1000)) ^ 2 < 1 := by
  norm_num

/-- KA7. -/
theorem ka7 {κ a b v : ℝ} (hκ1 : (471 / 250 : ℝ) ≤ κ) (hκ2 : κ ≤ (248 / 125 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v < 1 / 3 :=
  lt_of_le_of_lt (strip_30 hκ1 hκ2 ha0 ha1 h) (by norm_num)

end Aperanton.KantorovichRowProbe67

#print axioms Aperanton.KantorovichRowProbe67.ka1
#print axioms Aperanton.KantorovichRowProbe67.ka2
#print axioms Aperanton.KantorovichRowProbe67.ka3
#print axioms Aperanton.KantorovichRowProbe67.ka4
#print axioms Aperanton.KantorovichRowProbe67.ka5
#print axioms Aperanton.KantorovichRowProbe67.ka6
#print axioms Aperanton.KantorovichRowProbe67.ka7
