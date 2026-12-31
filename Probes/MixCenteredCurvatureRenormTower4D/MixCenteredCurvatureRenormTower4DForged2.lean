import Aperanton.MixCenteredCurvatureRenormTower4D

/-!
# Forged control 2 of `MixCenteredCurvatureRenormTower4D` (one index symmetry of the mixing)

`MXC4` with the first index symmetry of the mixing bent in sign.

Must be rejected, with one type mismatch at `hMix_bad`.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.L1Translates (trS)
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime
open Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D

namespace Aperanton.Probes.MixCenteredCurvatureRenormTower4D.Forged2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
  (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
  (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)

theorem forged2_mix_sign
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux)
    (hZ_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base.Z_curvQuad j i k l m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad i j l k m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad k l i j m = base.Z_curvQuad i j k l m)
    (hMix_bad : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base.curvQuadMix j i k l m b a c d' = -base.curvQuadMix i j k l m a b c d' ∧
      base.curvQuadMix i j l k m a b d' c = base.curvQuadMix i j k l m a b c d' ∧
      base.curvQuadMix k l i j m c d' a b = base.curvQuadMix i j k l m a b c d') :
    ∀ (i j k l : Fin 4) (m : ℕ),
      (mcMixCenteredRenormTower4D C N_lat β_lat base).c_curvQuad_sub j i k l m =
        -(mcMixCenteredRenormTower4D C N_lat β_lat base).c_curvQuad_sub i j k l m :=
  fun i j k l m ↦ ((mcMixCenteredRenormTower_mix_and_sub_symmetries C R_aux N_lat β_lat base
    hZ_symm hMix_bad).2.2.2.1 i j k l m).1

end Aperanton.Probes.MixCenteredCurvatureRenormTower4D.Forged2
