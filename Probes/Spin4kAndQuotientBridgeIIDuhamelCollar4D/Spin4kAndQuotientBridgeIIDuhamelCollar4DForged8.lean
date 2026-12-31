import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged8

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

-- Control (written 2026-12-02). It bends the hypothesis `hcol_hyp` of
-- `minimalLayer3A_of_collarDuhamel` (`B2DC3a`) at the identity cover of the kernel's SU(2): the
-- bundle `CollarDuhamelLayer3AHyp` is given only under the guard `1 ≤ ℓ_conf`, where the row
-- asks it outright. It must be refused at that hypothesis. Its unbent copy is `unbent_forged8`
-- of the second positive text of this folder.
theorem forged_minimal_bundle_from_collar_bundle_under_a_guard
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc) (ℓ_conf : ℝ)
    (hcol_hyp : 1 ≤ ℓ_conf →
      CollarDuhamelLayer3AHyp F_sc su2IsCompactConnectedSimpleLieGroup
        (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
        continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
        (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
        ℓ_conf) :
    MinimalLayer3AGoodEventHyp F_sc su2IsCompactConnectedSimpleLieGroup
      (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
      continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
      (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
      (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
      ℓ_conf :=
  (minimalLayer3A_of_collarDuhamel F_sc su2IsCompactConnectedSimpleLieGroup
    (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
    continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
    (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
    (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
    ℓ_conf :
      CollarDuhamelLayer3AHyp F_sc su2IsCompactConnectedSimpleLieGroup
        (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
        continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
        (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
        ℓ_conf →
      MinimalLayer3AGoodEventHyp F_sc su2IsCompactConnectedSimpleLieGroup
        (MonoidHom.id SU2Group) (carrierOnto su2IsCompactConnectedSimpleLieGroup)
        continuous_id (carrierOntoCont su2IsCompactConnectedSimpleLieGroup)
        (carrierOntoSurj su2IsCompactConnectedSimpleLieGroup)
        (identityKerFin SU2Group) (carrierOntoKerFin su2IsCompactConnectedSimpleLieGroup)
        ℓ_conf)
    hcol_hyp

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged8
