/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D

/-!
# Forged Witness 3 for `Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D`

Bends the even-degree (`deg4D α % 2 = 0`) Taylor Wilson-matching hypothesis `hwmatch` in
`canonicalTower_gball_ope_of_evenTaylor_and_cellLip` to constant-only (`deg4D α = 0`) matching
(dropping quadratic and quartic even OPE terms; see
`countermodel_p5c_even_quadratic_vs_constant_jet` and `unbent_forged3` in `Probe.lean`). Must
fail kernel elaboration with `LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D.Forged3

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

theorem forged_constant_only_jet_ope
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf r_base : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (c_id : ℂ) (a b : CurvatureChannelTag4D) (K_ord m_idx : ℕ)
    (wilsonC_ab : Fin K_ord → ℂ)
    (x₀ z u_L u_R : Spacetime4) {ρ : ℝ}
    (hz_pos : 0 < euclidNorm4 z) (hz_le : euclidNorm4 z ≤ min 1 r_base)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9))
    (S_jet : Finset (Fin 4 → ℕ)) (c_jet : (Fin 4 → ℕ) → ℂ)
    (W : Link4D (cube4 (twoLoopTorusSide M₁ K m_idx)) → G)
    (C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip : ℝ)
    (hpar : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W (-z) -
      symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W z‖ ≤ |ε_par|)
    (htay_pos : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W z -
      ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (htay_neg : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W (-z) -
      ∑ α ∈ S_jet, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (hwmatch :
      ‖(∑ α ∈ S_jet.filter (fun α ↦ deg4D α = 0), c_jet α * (monom4D α z : ℂ)) -
        (c_id + ∑ k_idx : Fin K_ord, wilsonC_ab k_idx *
          ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
            (twoLoopTorusSide M₁ K m_idx)
            (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
            (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
              (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
            (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx
              (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)))
            W : ℝ) : ℂ))‖ ≤
      max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch|)
    (hlip : ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
          (twoLoopTorusSide M₁ K m_idx)
          (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D a) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D b) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          c_id K_ord wilsonC_ab
          (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ /
              twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W -
        mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
          (twoLoopTorusSide M₁ K m_idx)
          (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D a) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (embedTag4D b) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
          c_id K_ord wilsonC_ab
          (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
              (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W‖ ≤
      max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip|) :
    ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        c_id K_ord wilsonC_ab
        (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ /
            twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W‖ ≤
      max 0 (max 0 C_tay + max 0 C_wmatch + max 0 C_lip) *
        (euclidNorm4 z) ^ (E_ope.M K_ord) +
        |(|ε_tay| + |ε_par| + |ε_wmatch| + |ε_lip|)| :=
  canonicalTower_gball_ope_of_evenTaylor_and_cellLip
    (G := G) (d_sc := d_sc) (d_F := d_F) (ℓ_conf := ℓ_conf) (r_base := r_base) (ρ := ρ)
    F_sc L F_faith hℓ M₁ β_cross δβ β_sc K E_ope opeBasis c_id a b K_ord m_idx wilsonC_ab
    x₀ z u_L u_R hz_pos hz_le hρ_cap S_jet c_jet W
    C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip
    hpar htay_pos htay_neg hwmatch hlip

end

end Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D.Forged3
