/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D

/-!
# Forged Witness 1 for `Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D`

Bends the strict Combes–Thomas mass-gap hypothesis `hm_CT : 0 < m_CT` in
`collar_subGaussian_moments_of_combesThomas_and_tail_on_canonicalTower` to `hm_CT : 0 ≤ m_CT`
(allowing `m_CT = 0`; see `countermodel_p5a_massless_combesThomas` and `unbent_forged1` in
`Probe.lean`). Must fail kernel elaboration with `LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D.Forged1

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace ComplexConjugate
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
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.AdjointCompactSimpleGroup4D Aperanton.ExceptionalCompactLieGroups4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientTwoBridgeCorrelator4D Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D

noncomputable section

theorem forged_weakened_combesThomas_nonneg
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf m_CT : ℝ} (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hm_CT : 0 ≤ m_CT)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (C_CT C_lf_1 : FullChannelIdx4D → ℝ)
    (G_loc : FullChannelIdx4D → ∀ m : ℕ, ℕ →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hG_meas : ∀ α m R, MeasurableSet (G_loc α m R))
    (α : FullChannelIdx4D) {δ : ℝ} (hδ_pos : 0 < δ)
    (hev_ct_tail : ∀ᶠ m : ℕ in atTop,
      (∀ U ∈ G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)),
        ∀ (j : Fin (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))),
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ p ∈ collarBoundaryPlaqs (twoLoopTorusSide M₁ K m)
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0,
          |duhamelSinglePlaqCollarCov G F_sc.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0
            (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV α m 0) 1 U p t| ≤
            C_CT α * Real.exp
              (-(m_CT *
                ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1 + 2 : ℕ) : ℝ)))) ∧
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((G_loc α m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
        C_lf_1 α *
          Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
    0 < icsmCombesThomasMomConst (C_CT α) m_CT (canonicalReflWiredPUV α) :=
  (collar_subGaussian_moments_of_combesThomas_and_tail_on_canonicalTower
    (d_sc := d_sc) (d_F := d_F) (ℓ_conf := ℓ_conf) (γ_lf := γ_lf) (m_CT := m_CT) (δ := δ)
    F_sc L F_faith hℓ hγ_lf hm_CT M₁ β_cross δβ β_sc K C_CT C_lf_1 G_loc hG_meas
    α hδ_pos hev_ct_tail).1

end

end Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D.Forged1
