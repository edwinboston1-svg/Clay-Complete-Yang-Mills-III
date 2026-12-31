/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D

/-!
# Consumer Probe for `CoarseTimeSlabLocalityAndBandGapHarmonicS24D`

Instantiates `CTSB1` to `CTSB3` on `SU2Group`, checking coarse-time slab factorization of
`stapledBlockKer` on `cube4 6 -> cube4 3`, Foil 1A unfiltered `η 0 = true` leak,
the `SU(2)` cold-slice spectral-gap floor `log (75 / 2) / (2 N)`, and the harmonic-ladder `S2`
discharge, and prints the kernel axioms of every exported declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D
open Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D

namespace Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS2Probe

noncomputable section

/-- Concrete `SU(2)` check of `stapledBlockKer_eq_prod_coarseTimeSlabs` and Foil 1A
    `unfiltered_eta_zero_true_reads_next_slab_foil` on `cube4 6 -> cube4 3` using
    `(-1 : Matrix.specialUnitaryGroup (Fin 2) ℂ)` (`centerNegSU2 ≠ 1`). -/
theorem probe_su2_coarseTimeSlabs_and_foil1A
    (U : Link4D (cube4 6) → SU2Group) (V : Link4D (cube4 3) → SU2Group) :
    let L := su2IsCompactConnectedSimpleLieGroup
    stapledBlockKer SU2Group (Nf := cube4 6) (Nc := cube4 3) L.carrier.wilsonPlaq 1 U V =
      (∏ t_c : ZMod 3, coarseTimeSlabKer SU2Group L.carrier.wilsonPlaq 1 U V t_c) ∧
    (∀ t_c : ZMod 3, 0 < coarseTimeSlabKer SU2Group L.carrier.wilsonPlaq 1 U V t_c) ∧
    (∃ g₀ : SU2Group, g₀ ≠ 1 ∧
      ∀ η ∈ faceOffsets4D 0, ∀ σ : Equiv.Perm (Fin 4),
        stapledPathHolonomy (Nc := cube4 3)
          (Function.update (fun _ : Link4D (cube4 6) ↦ (1 : SU2Group))
            ((fun μ ↦ if μ = 0 then 2 else 0), (0 : Fin 4)) g₀)
          ((fun _ ↦ 0), 0) η σ = 1) := by
  intro L
  obtain ⟨hprod, hpos, _⟩ :=
    stapledBlockKer_eq_prod_coarseTimeSlabs SU2Group L.carrier.continuous_wilsonPlaq 1 U V
  let g₀ : SU2Group := su2OfPair (-1) 0 (by simp)
  have hg₀ : g₀ ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun
      (congrArg (fun u : SU2Group ↦ (u.1 : Matrix (Fin 2) (Fin 2) ℂ)) h) 0) 0
    simp [g₀, su2OfPair] at h00
    norm_num at h00
  have hf := unfiltered_eta_zero_true_reads_next_slab_foil hg₀
  exact ⟨hprod, hpos, ⟨g₀, hg₀, hf.1⟩⟩

/-- Concrete `SU(2)` check of `gramSlice_cold_excited_gap_floor` at `N = 2, β = 1`. -/
theorem probe_su2_cold_gap_floor (K : ℕ)
    {i₀ : SliceMode (slice4 2) su2IsCompactConnectedSimpleLieGroup.repDim K}
    (hi₀ : gramEig SU2Group (slice4 2)
      su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 K i₀ =
      gramTopEig SU2Group (slice4 2)
        su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 K)
    (hcold : polyAxis0Defect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep
      1 K (2 * 2) (slice4 2) ≤ 1 / 75) :
    ∀ i ∈ gramExcitedPosModes SU2Group (slice4 2)
        su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 K i₀,
      Real.log (75 / 2) / (2 * (2 : ℝ)) ≤
        Real.log (gramTopEig SU2Group (slice4 2)
          su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 K /
          gramEig SU2Group (slice4 2)
            su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 K i) :=
  gramSlice_cold_excited_gap_floor SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.rep zero_le_one K 2 hi₀ hcold

/-- Concrete `SU(2)` check of `oneColdBox_S2_of_harmonicLadder_logRates`. -/
theorem probe_su2_harmonicLadder_S2
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hlad : HarmonicLadderLogRatesHyp SU2Group su2IsCompactConnectedSimpleLieGroup) :
    ∃ N₁ : ℕ, 0 < N₁ ∧
      uvTwoLoopEntranceThreshold F_sc su2IsCompactConnectedSimpleLieGroup.repDim 1 ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N₁ :=
  (oneColdBox_S2_of_harmonicLadder_logRates SU2Group su2IsCompactConnectedSimpleLieGroup F_sc
    (by norm_num : 0 < 13728) 1 10 hlad).2.1

end

end Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS2Probe

#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.fwdTransPath_congr_of_eta_zero_false
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.fwdTransPath_congr_of_two_times
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.stapledLinkAct_spatial_slab_congr
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.stapledLinkKer_spatial_slab_congr
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.stapledLinkAct_temporal_slab_congr
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.stapledLinkKer_temporal_slab_congr
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.coarseTimeSlabKer
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.stapledBlockKer_eq_prod_coarseTimeSlabs
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.unfiltered_eta_zero_true_reads_next_slab_foil
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.log_one_add_excitedNormSum_le_tracePowDefect
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.nearDegenerate_mode_refutes_cold_tracePowDefect
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.gramSlice_cold_excited_gap_floor
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.gramSliceOneSidedRates_of_cold_additive_excess
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.HarmonicLadderLogRatesHyp
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D.oneColdBox_S2_of_harmonicLadder_logRates
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS2Probe.probe_su2_coarseTimeSlabs_and_foil1A
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS2Probe.probe_su2_cold_gap_floor
#print axioms Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS2Probe.probe_su2_harmonicLadder_S2
