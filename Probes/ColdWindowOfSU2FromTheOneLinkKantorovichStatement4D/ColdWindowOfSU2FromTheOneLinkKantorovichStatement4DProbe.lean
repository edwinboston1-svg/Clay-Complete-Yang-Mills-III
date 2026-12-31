/-
  Known answers of root 1525,
  ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D.
  KA1: at `γ = 2 · (307/1000) · (13/100)` the row `150 γ² / (1 - 6 γ²)` is below one, by
       `row_lt_one`.
  KA2: the same row is below `994/1000`.
  KA3: `TiltKR k 1` gives `TiltKR k (78/100)`.
-/
import Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D

set_option linter.style.header false

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.SwapDefectEnlargement Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D

local notation "χ" => charPlaq SU2Group su2FundRep

namespace Aperanton.KantorovichRowProbe05

/-- KA1. -/
theorem ka1 :
    150 * (2 * (307 / 1000 : ℝ) * (13 / 100)) ^ 2 /
      (1 - 6 * (2 * (307 / 1000 : ℝ) * (13 / 100)) ^ 2) < 1 :=
  row_lt_one (by norm_num)

/-- KA2. -/
theorem ka2 :
    150 * (2 * (307 / 1000 : ℝ) * (13 / 100)) ^ 2 /
      (1 - 6 * (2 * (307 / 1000 : ℝ) * (13 / 100)) ^ 2) < 994 / 1000 := by
  norm_num

/-- KA3. -/
theorem ka3 {k : ℝ} (h : TiltKR k 1) : TiltKR k (78 / 100) :=
  tiltKR_mono h (by norm_num)

end Aperanton.KantorovichRowProbe05

#print axioms Aperanton.KantorovichRowProbe05.ka1
#print axioms Aperanton.KantorovichRowProbe05.ka2
#print axioms Aperanton.KantorovichRowProbe05.ka3
