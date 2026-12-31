import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged9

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

-- Control (written 2026-12-02). It bends the hypothesis `hcold_sc` of the Clay row
-- `centralCover_clusterFree_clayComplete4D_of_collarDuhamel` (`B2DC3d`) at the identity cover
-- of the kernel's SU(2): the cold boxes of the schedule are given at the level `1 / 8`, where
-- the row asks `1 / 80`. It must be refused at that hypothesis. Its unbent copy is
-- `unbent_forged9` of the second positive text of this folder (the side `M₀` of the cold boxes
-- named in the call and the argument `@hlayer3B_cf`, as there).
theorem forged_clayComplete_collarDuhamel_with_weaker_cold_boxes
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU2Group F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 8)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU2Group F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su2IsCompactConnectedSimpleLieGroup F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hcol_3A : CollarDuhamelLayer3AHyp F_sc su2IsCompactConnectedSimpleLieGroup
      (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
      continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
      (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
      (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
      ℓ_conf)
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
      (iFinKerG := (identityKerFin SU2Group).fintype)
      su2IsCompactConnectedSimpleLieGroup F_sc (MonoidHom.id SU2Group)
      su2IsCompactConnectedSimpleLieGroup ℓ_conf
      (hasenfratzOneLoopShift F_sc su2IsCompactConnectedSimpleLieGroup
        (carrierOnto su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup))) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU2Group d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F_faith) :=
  centralCover_clusterFree_clayComplete4D_of_collarDuhamel (M₀ := M₀)
    su2IsCompactConnectedSimpleLieGroup F_sc su2IsCompactConnectedSimpleLieGroup
    (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
    continuous_id Measure.map_id
    (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
    (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
    (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
    (fun _ ↦ rfl) hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span hcol_3A @hlayer3B_cf

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged9
