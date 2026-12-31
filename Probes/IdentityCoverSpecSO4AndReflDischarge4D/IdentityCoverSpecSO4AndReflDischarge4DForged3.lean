/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverSpecSO4AndReflDischarge4D

/-!
# Control `Forged3` for `Aperanton.IdentityCoverSpecSO4AndReflDischarge4D`

`dim_filtration_unbounded_of_strictly_diag_dominant_gram` (`IC-S3d`) with strict `<` relaxed to
`≤` in the Gram diagonal dominance hypothesis `hgram`.

The bent statement is refuted in `probe3_nonstrict_gram_countermodel` (`ch := 0` on `H = ℂ`
satisfies `0 ≤ 0` for all `D`, while `LinearIndependent ℂ (0 : Fin 1 → _)` is false).

Lean must refuse `hgram_bad` with exactly one error.

## What this file does not prove

- Negative control file intended to fail typechecking with `errors=1`.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverSpecSO4AndReflDischarge4DForged3

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D

noncomputable section

theorem forged3_nonstrict_gram_in_dim_filtration_unbounded
    (ch : FullChannelIdx4D → SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ)
    (hgram_bad : ∀ D : ℕ,
      ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ),
        (∀ i : Fin D,
          ⟪(0 : ℂ), ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀⟫_ℂ = 0) ∧
        (∀ i : Fin D,
          ∑ j ∈ Finset.univ.erase i,
            ‖⟪ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
              ch (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ ≤
            ‖ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
        (∀ i : Fin D,
          ∑ j ∈ Finset.univ.erase i,
            ‖⟪ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
              ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ <
            ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2)) :
    ∀ D : ℕ,
      ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
        (f : Fin D → SchwartzMap Spacetime4 ℂ),
        (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
        (∀ i : Fin D,
          IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep (p i)) ∧
        (∀ i : Fin D,
          D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
        (∀ i : Fin D, ⟪(0 : ℂ), ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
        LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
        LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
        LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)) :=
  @dim_filtration_unbounded_of_strictly_diag_dominant_gram SU2Group
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance su2IsCompactConnectedSimpleLieGroup ℂ inferInstance inferInstance
    (0 : ℂ) ch hgram_bad

end

end Aperanton.IdentityCoverSpecSO4AndReflDischarge4DForged3
