import Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

/- FORGED CONTROL. A false claim that must be rejected: the entrance threshold of the two-loop
   range is at most the Dobrushin ceiling, so that the window of the middle range is empty (the
   module proves that the ceiling is strictly below the threshold). -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (d_rep : ℕ) (C_rem : ℝ) :
    uvTwoLoopEntranceThreshold F_sc d_rep C_rem ≤ dobrushinColdCeiling d_rep :=
  (dobrushinColdCeiling_lt_uvTwoLoopEntranceThreshold F_sc d_rep C_rem).le
