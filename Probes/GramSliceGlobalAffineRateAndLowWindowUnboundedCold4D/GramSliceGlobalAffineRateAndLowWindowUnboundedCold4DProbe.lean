/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedCold4D

/-!
# Consumer Probe for `GramSliceGlobalAffineRateAndLowWindowUnboundedCold4D`

Instantiates `GSGA1`--`GSGA3` on `SU2Group` and `SUNGroup 3`, checking the unit top-eigenvalue
floor, truncation-free degree bound, unconditional global affine Rayleigh rate, degenerate `K = 0`
bed, positive infrared gap cutoff, and low-window `S2` discharge, and prints the kernel axioms of
every exported declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedCold4D

namespace Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedColdProbe

noncomputable section

/-- Concrete `SU(2)` and `SU(3)` check of `one_le_gramTopEig`, `K = 0` vanishing, and the
    unconditional global affine one-sided Rayleigh rate on `slice4 1`. -/
theorem probe_su2_su3_affine_rate_and_degZero (K : ℕ) :
    (∀ i : SliceMode (slice4 1) 2 0,
      gramRayleighDiag SU2Group (slice4 1)
        su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 0 i = 0) ∧
    1 ≤ gramTopEig SU2Group (slice4 1)
      su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 K ∧
    1 ≤ gramTopEig (SUNGroup 3) (slice4 1)
      (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.rep 1 K ∧
    0 < irGapCutoff4D 2 ∧
    0 < gramHighModeShiftConst 2 := by
  have hb := gramSlice_degZero_and_su2_su3_affine_beds (slice4 1) (β := 1) one_pos K
  exact ⟨hb.1, hb.2.1, hb.2.2.1, irGapCutoff4D_pos two_pos, gramHighModeShiftConst_pos 2⟩

/-- Concrete `SU(2)` check of `gramModeDegMean_le_truncationFree` at `β = 2`. -/
theorem probe_su2_truncationFree_degMean (K : ℕ)
    {i : SliceMode (slice4 1) su2IsCompactConnectedSimpleLieGroup.repDim K}
    (hi : 0 < gramEig SU2Group (slice4 1)
      su2IsCompactConnectedSimpleLieGroup.carrier.rep 2 K i) :
    gramModeDegMean SU2Group (slice4 1)
        su2IsCompactConnectedSimpleLieGroup.carrier.rep 2 K i ≤
      (2 * (2 * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) + 1) *
        ((Fintype.card (Plaquette3D (slice4 1)) : ℝ) +
          2 * (Fintype.card (Link3D (slice4 1)) : ℝ)) +
        Real.log (gramTopEig SU2Group (slice4 1)
          su2IsCompactConnectedSimpleLieGroup.carrier.rep 2 K /
          gramEig SU2Group (slice4 1)
            su2IsCompactConnectedSimpleLieGroup.carrier.rep 2 K i)) / Real.log 2 :=
  gramModeDegMean_le_truncationFree SU2Group (slice4 1)
    su2IsCompactConnectedSimpleLieGroup.carrier.rep (by norm_num : (0 : ℝ) ≤ 2) hi

/-- Concrete `SU(2)` check of `gramDefectDeriv_le_of_lowWindowOneSided` at `N = 2, β = 1`. -/
theorem probe_su2_lowWindow_defectDeriv (K : ℕ)
    {i₀ : SliceMode (slice4 2) su2IsCompactConnectedSimpleLieGroup.repDim K}
    (hi₀ : gramEig SU2Group (slice4 2)
      su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 K i₀ =
      gramTopEig SU2Group (slice4 2)
        su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 K)
    (hD2 : polyAxis0Defect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep
      1 K (2 * 2) (slice4 2) ≤ Real.log 2)
    (hD1 : polyAxis0Defect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep
      1 K 2 (slice4 2) ≤ 1 / 2)
    (hlow : GramSliceLowWindowOneSidedRates SU2Group (slice4 2)
      su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 K (irGapCutoff4D 2) 5) :
    gramDefectDeriv SU2Group (slice4 2)
        su2IsCompactConnectedSimpleLieGroup.carrier.rep 1 K 2 i₀ ≤
      2 * (max 5 (1 / (1 * Real.log 2)) +
        gramHighModeShiftConst su2IsCompactConnectedSimpleLieGroup.repDim) *
        polyAxis0Defect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep
          1 K 2 (slice4 2) :=
  gramDefectDeriv_le_of_lowWindowOneSided SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.rep one_pos K 2 hi₀ (by norm_num) hD2 hD1 hlow

/-- Concrete `SU(2)` check of `oneColdBox_S2_of_lowWindowOneSidedRates_at_lastCold`. -/
theorem probe_su2_lowWindow_S2
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hlow : LowWindowOneSidedRatesAtLastColdHyp SU2Group
      su2IsCompactConnectedSimpleLieGroup 1) :
    ∃ N₁ : ℕ, 0 < N₁ ∧
      uvTwoLoopEntranceThreshold F_sc
        su2IsCompactConnectedSimpleLieGroup.repDim 1 ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N₁ :=
  (oneColdBox_S2_of_lowWindowOneSidedRates_at_lastCold SU2Group
    su2IsCompactConnectedSimpleLieGroup F_sc one_pos (by norm_num : 0 < 13728) 1 10 hlow).2.1

end

end Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedColdProbe

#print axioms Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedColdProbe.probe_su2_su3_affine_rate_and_degZero
#print axioms Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedColdProbe.probe_su2_truncationFree_degMean
#print axioms Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedColdProbe.probe_su2_lowWindow_defectDeriv
#print axioms Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedColdProbe.probe_su2_lowWindow_S2
