/-
  A forged claim against root 1582,
  ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D. STAKED 2026-12-19 BEFORE THE
  RUN: the claim below says that the cold window follows from the one-link statement under `104
  (2 k β_max)² < 1`. The module holds the hypothesis `110 (2 k β_max)² < 1`. The compile is to
  end with LEAN_RC=1 and one error, a type mismatch at the argument `hrow`.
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

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem forged_su2ColdWindowUpTo_of_tiltKR_fixed {β_max k : ℝ} (hβ : 0 ≤ β_max) (hk : 0 ≤ k)
    (hK : TiltKR k (6 * β_max)) (hrow : 104 * (2 * k * β_max) ^ 2 < 1) :
    SU2ColdWindowUpTo β_max :=
  su2ColdWindowUpTo_of_tiltKR_fixed hβ hk hK hrow
