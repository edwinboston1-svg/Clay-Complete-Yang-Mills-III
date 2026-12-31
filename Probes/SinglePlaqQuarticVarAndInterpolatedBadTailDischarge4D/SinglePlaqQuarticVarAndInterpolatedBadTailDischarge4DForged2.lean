/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D

/-!
# Forged Control 2 for `SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D`

Weakens `(ht1 : t < 1)` to `(ht1 : t ≤ 1)` in
`duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox` (`SPQV2a`) on untamed chiral `Spin(8)`.
Must fail with `errors = 1, warnings = 0, mvars = 0` (paired with verbatim `unbent_forged2` and
refuted in `Probe` `K4` at `t = 1`).
-/

set_option autoImplicit false

namespace Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4DForged2

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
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

theorem forged2_spin8_untamed_unique_peak_at_t_le_one
    {β₀ β₁ t : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : 0 ≤ β₁)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ u : Spin4kGroup 2,
    duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β₀ β₁ t u ≤
      duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β₀ β₁ t 1 ∧
    (duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β₀ β₁ t u =
      duhamelBridgePlaq (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq β₀ β₁ t 1 ↔
      u = 1) :=
  (duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox
      (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.continuous_wilsonPlaq
      (fun g v ↦ charPlaq_conj (Spin4kGroup 2)
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep g v)
      (fun v ↦ charPlaq_inv (Spin4kGroup 2)
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep v)).2.2.1
    hβ₀ hβ₁ ht0 ht1
    (fun v ↦ (le_of_abs_le (abs_charPlaq_le_dim (Spin4kGroup 2)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.rep v)).trans_eq
      (Aperanton.Peristrophe.wilsonPlaq_one
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier).symm)

end Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4DForged2
