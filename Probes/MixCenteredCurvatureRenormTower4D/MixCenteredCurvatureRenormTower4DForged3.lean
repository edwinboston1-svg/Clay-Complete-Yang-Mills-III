import Aperanton.MixCenteredCurvatureRenormTower4D

/-!
# Forged control 3 of `MixCenteredCurvatureRenormTower4D` (zero mixing at one index only)

The second part of `MXC2` with its hypothesis asked only where the first two indices coincide.

Must be rejected, with one type mismatch at `hMix_zero_bad`.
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

namespace Aperanton.Probes.MixCenteredCurvatureRenormTower4D.Forged3

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
  (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
  (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)

theorem forged3_zero_at_one_index
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux)
    (hMix_zero_bad : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      i = j → base.curvQuadMix i j k l m a b c d' = 0)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
    (U : Link4D (cube4 (N_lat m)) → G) :
    latticeChannelObs4D C R_aux N_lat φ_0pp
        (mcMixCenteredRenormTower4D C N_lat β_lat base) α m x U =
      latticeChannelObs4D C R_aux N_lat φ_0pp
        (mcFullyCenteredRenormTower4D C N_lat β_lat base) α m x U :=
  mcMixCentered_latticeChannelObs_eq_of_mix_zero C R_aux N_lat β_lat base hMix_zero_bad
    φ_0pp α m x U

end Aperanton.Probes.MixCenteredCurvatureRenormTower4D.Forged3
