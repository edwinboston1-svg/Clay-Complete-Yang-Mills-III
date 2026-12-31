/-
  A forged claim against root 1525, ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that the window follows from `TiltKR k (6
  β_max)` and `150 (2 k β_max)² < 1`. The module holds the hypothesis `156 (2 k β_max)² < 1`.
  The compile is to end with LEAN_RC=1 and one error, a type mismatch at the argument `hrow`
  (the hypothesis with `150` where the one with `156` is asked).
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

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem forged_su2ColdWindowUpTo_of_tiltKR {β_max k : ℝ} (hβ : 0 ≤ β_max) (hk : 0 ≤ k)
    (hK : TiltKR k (6 * β_max)) (hrow : 150 * (2 * k * β_max) ^ 2 < 1) :
    SU2ColdWindowUpTo β_max :=
  su2ColdWindowUpTo_of_tiltKR hβ hk hK hrow
