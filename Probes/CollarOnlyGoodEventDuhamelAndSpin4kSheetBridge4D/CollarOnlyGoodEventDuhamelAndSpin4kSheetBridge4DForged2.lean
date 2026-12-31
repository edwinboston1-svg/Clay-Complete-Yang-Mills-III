/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

/-!
# Forged Control 2 for `CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D`

Weakens `hα : 0 < α` to `hα : 0 ≤ α` in `spin8_semiSpin8_sheetTamed_and_separatedShell_weld`
(`COGS4a`) strict `sheetTamedCoverPlaq` peak. Must fail with `errors = 1, warnings = 0, mvars = 0`
(paired with verbatim `unbent_forged2` and refuted in `Probe` `K4` at `α = 0`).
-/

set_option autoImplicit false

namespace Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4DForged2

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D Aperanton.PlaquetteChessboard4D
open Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

theorem forged2_spin8_semiSpin8_strict_peak_at_nonneg_alpha
    {β_G α : ℝ} (hβG : 0 < β_G) (hα : 0 ≤ α) :
    ∃ z_minus : Spin4kGroup 2, z_minus ≠ 1 ∧ semiSpin4kCover 2 z_minus = 1 ∧
      @sheetTamedCoverPlaq (Spin4kGroup 2) (SemiSpin4kGroup 2) _ _ _ 16
        (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2)
        (semiSpin4kCover_ker_finite le_rfl).fintype
        (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
        β_G α z_minus <
      @sheetTamedCoverPlaq (Spin4kGroup 2) (SemiSpin4kGroup 2) _ _ _ 16
        (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2)
        (semiSpin4kCover_ker_finite le_rfl).fintype
        (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
        β_G α 1 := by
  obtain ⟨z_m, hne, hker, _, hlt⟩ :=
    spin8_semiSpin8_sheetTamed_and_separatedShell_weld.2.2.2.2.2.1
  exact ⟨z_m, hne, hker, hlt (β_G := β_G) (α := α) hβG hα⟩

end Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4DForged2
