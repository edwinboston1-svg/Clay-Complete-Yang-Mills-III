/-
  Known answers of root 1582,
  ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D.
  KA1: the row at `γ = 95/1000` is below one.
  KA2: the row at `γ = 1/20` is at most the row at `γ = 1/10`.
  KA3: the window up to `1/10` from the one-link statement at a constant `k ≤ 4/10`.
-/
import Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D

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
open Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D
open Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D
open Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D

local notation "χ" => charPlaq SU2Group su2FundRep

namespace Aperanton.KantorovichRowProbe66

/-- KA1. -/
theorem ka1 : 104 * (95 / 1000 : ℝ) ^ 2 / (1 - 6 * (95 / 1000 : ℝ) ^ 2) < 1 :=
  row_lt_one_fixed (by norm_num)

/-- KA2. -/
theorem ka2 : 104 * (1 / 20 : ℝ) ^ 2 / (1 - 6 * (1 / 20 : ℝ) ^ 2) ≤
    104 * (1 / 10 : ℝ) ^ 2 / (1 - 6 * (1 / 10 : ℝ) ^ 2) :=
  row_le_of_le_fixed (by norm_num) (by norm_num) (by norm_num)

/-- KA3. -/
theorem ka3 {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 4 / 10) (hK : TiltKR k (6 * (1 / 10))) :
    SU2ColdWindowUpTo (1 / 10) :=
  su2ColdWindowUpTo_of_tiltKR_fixed (by norm_num) hk hK
    (by
      have h := mul_le_mul hk' hk' hk (by norm_num : (0 : ℝ) ≤ 4 / 10)
      nlinarith)

end Aperanton.KantorovichRowProbe66

#print axioms Aperanton.KantorovichRowProbe66.ka1
#print axioms Aperanton.KantorovichRowProbe66.ka2
#print axioms Aperanton.KantorovichRowProbe66.ka3
