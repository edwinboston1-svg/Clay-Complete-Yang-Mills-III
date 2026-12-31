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

/- PROBE 1 (a known answer: the dial value 0 is cold). The swap defect at `β = 0` is `0` at
   every box, so `0` is a cold dial value, and the statement holds on every window whose top is
   negative. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_anchor : ℝ) {β_uv : ℝ} (h : β_uv < 0) :
    CompactWindowColdGainHyp L β_anchor β_uv :=
  compactWindowColdGain_of_cold_above L β_anchor h
    ⟨1, one_pos, by rw [swapDefect4D_beta_zero]; norm_num⟩

/- PROBE 2 (a window that is not empty and on which the statement holds): the window from `-1`
   to `-1/2`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    CompactWindowColdGainHyp L (-1) (-1 / 2) ∧ ¬ ((-1 / 2 : ℝ) ≤ -1) :=
  ⟨compactWindowColdGain_of_cold_above L (-1) (b_star := 0) (by norm_num)
      ⟨1, one_pos, by rw [swapDefect4D_beta_zero]; norm_num⟩, by norm_num⟩

/- PROBE 3 (the other way at the anchor `0`): from the statement on `[0, β_uv)`, some dial value
   at or above `β_uv` is cold. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_uv : ℝ)
    (hgain : CompactWindowColdGainHyp L 0 β_uv) :
    ∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b :=
  exists_cold_ge_of_compactWindowColdGain L
    ⟨1, one_pos, by rw [swapDefect4D_beta_zero]; norm_num⟩ β_uv hgain

/- PROBE 4 (the claim of the control is false): the entrance threshold is at least `1`, above
   the Dobrushin ceiling, which is at most `1/24`. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (d_rep : ℕ) (C_rem : ℝ) :
    ¬ (uvTwoLoopEntranceThreshold F_sc d_rep C_rem ≤ dobrushinColdCeiling d_rep) :=
  not_le.mpr (dobrushinColdCeiling_lt_uvTwoLoopEntranceThreshold F_sc d_rep C_rem)
