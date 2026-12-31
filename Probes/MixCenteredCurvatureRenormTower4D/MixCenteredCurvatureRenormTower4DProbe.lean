import Aperanton.MixCenteredCurvatureRenormTower4D

/-!
# Probe of `MixCenteredCurvatureRenormTower4D`
  (the rows named; `MXC3` applied; `MXC4` applied at zero mixing)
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

namespace Aperanton.Probes.MixCenteredCurvatureRenormTower4D.Probe

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
  (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
  (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)

/-- Every row of the module is named. -/
theorem rows_named : True := by
  let _ := @mcMixCenteredRenormTower4D.{0}
  have _ := @mcMixCentered_latticeChannelObs_eq_of_not_curvQuad.{0}
  have _ := @mcMixCentered_latticeChannelObs_eq_of_mix_zero.{0}
  have _ := @mcMixCenteredRenormTower_primary_expect_eq_zero.{0}
  have _ := @mcMixCenteredRenormTower_mix_and_sub_symmetries.{0}
  have _ := @mcMixCenteredRenormTower_curvQuad_sub_and_vac_orthog.{0}
  trivial

/-- A base tower with zero mixing has symmetric mixing: `MXC4` applies to it with no hypothesis
    on the mixing, and the subtraction of the new tower has the first index symmetry. -/
theorem zero_mixing_is_symmetric
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux)
    (hZ_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base.Z_curvQuad j i k l m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad i j l k m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad k l i j m = base.Z_curvQuad i j k l m)
    (hMix_zero : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base.curvQuadMix i j k l m a b c d' = 0) :
    ∀ (i j k l : Fin 4) (m : ℕ),
      (mcMixCenteredRenormTower4D C N_lat β_lat base).c_curvQuad_sub j i k l m =
        -(mcMixCenteredRenormTower4D C N_lat β_lat base).c_curvQuad_sub i j k l m :=
  fun i j k l m ↦ ((mcMixCenteredRenormTower_mix_and_sub_symmetries C R_aux N_lat β_lat base
    hZ_symm (fun i j k l m a b c d' ↦ by simp [hMix_zero])).2.2.2.1 i j k l m).1

/-- Under the new tower every tag has expectation zero, for every base tower. -/
theorem tags_centred
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (hφ_mean0 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (φ_0pp m x) = 0)
    (t : CurvatureChannelTag4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))) :
    ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (latticeChannelObs4D C R_aux N_lat φ_0pp (mcMixCenteredRenormTower4D C N_lat β_lat base)
        (embedTag4D t) m x) = 0 :=
  (mcMixCenteredRenormTower_primary_expect_eq_zero C R_aux N_lat β_lat base φ_0pp hφ_cont
    hφ_mean0).1 t m x

end Aperanton.Probes.MixCenteredCurvatureRenormTower4D.Probe
