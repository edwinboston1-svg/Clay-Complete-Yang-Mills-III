/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TowerStatementAtTheClassLawWithGrowingCurvatureMultipliers4D
import Aperanton.FreeBaseTowerReductionWithGrowingCurvatureMultipliersAtABaseExponent4D

/-!
# The tower statement with growing curvature multipliers at a base exponent

Namespace `Aperanton.TowerStatementWithGrowthAtABaseExponent4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The tower statement of root 937 (`FreeBaseTowerClassLayer3BAtScheduleLimitHyp`), its form at
the class law with growth of root 2550, the package at a base exponent and the reduction at
it, and the two welds through which the end theorems of the library reach the tower statement
(`primitiveAtLatticeLimit_of_freeBaseTowerClass` of root 937, `mixed_of_one_free_tower` of
root 1505).

## What it proves

* `FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp`,
  `FreeBaseTowerClassWithGrowthAtBaseAtLatticeLimitHyp`: the tower statement of root 2550 with
  ONE change: the base tower comes with a number `p₀` and has the package
  `IsReflWiredRenormPackageWithGrowthAtBase4D` at `p₀`. The thirteen dynamical conjuncts are
  unchanged, with the exponents `p_uv` of the channels free at the curvature tags.
* `withGrowthAtBase_of_withGrowth`, `withGrowthAtBase_of_typed`: the statement of root 2550,
  and so the statement of root 937, gives this one.
* `primitiveAtLatticeLimit_of_freeBaseTowerClassWithGrowthAtBase`,
  `mixed_of_one_free_tower_with_growth_at_base`: the two welds at this statement.

## Why

At the statement of root 2550 the exponent of the curvature channels in the bound of the
annulus conditionals is held at the exponent of the figure-eight loops by the package, and
at that exponent the bound does not admit the tower with four kinds at the factor of the
fourth kind that the first member of conjunct 43 asks (argued,
`proofplan_1219/hb/tower_1224/CLAUSES.md`, section 17; no kernel statement). Here the
exponent of the curvature channels is free.

## The controls

`withGrowthAtBase_of_withGrowth` takes `p₀` the exponent of the curvature channels and changes
nothing else, so this statement is implied by the two earlier ones and an end theorem at it is
at least as strong.

## How it is made

The text from the statement on is the text of root 2550, changed by
`proofplan_1219/hb/rg/gen_j.cjs` with exact changes, each checked for its count; the
implications from the two earlier statements are written new.

## The field it works towards

The argument `hfb` of the end theorems, retyped: the tower statement at a class of towers
that holds the tower with four kinds of root 2553 with the curvature channels at the exponent
5. The thirteen dynamical conjuncts for that tower are not in this module. It concludes no
clause of the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.TowerStatementWithGrowthAtABaseExponent4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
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
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Filter Topology MeasureTheory Finset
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
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D
open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.TowerStatementWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D

noncomputable section

/-- **The tower statement with growth at a base exponent.** The statement
`FreeBaseTowerClassWithGrowthAtScheduleLimitHyp` of root 2550 with ONE change: the base tower
`b` comes with a number `p₀` and has the package `IsReflWiredRenormPackageWithGrowthAtBase4D`
at `p₀`, where root 2550 asks the package `IsReflWiredRenormPackageWithGrowth4D`, which ties
`p₀` to the exponent of the curvature channels. The thirteen dynamical conjuncts are
unchanged. -/
def FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    ∃ (b : CurvatureRenormTower4D) (z_tr : ℝ) (p_uv : FullChannelIdx4D → ℕ) (g : ℕ → ℝ)
      (p₀ : ℕ)
      (γ_lf M_mgf r_UV : ℝ)
      (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
      (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
      (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
      (q_norm : ℕ) (r_base : ℝ) (E_ope : OPERemainderExponent4D)
      (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → FullChannelIdx4D)
      (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
      (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → Spacetime4 → ℂ)
      (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
      (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
      (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ),
      z_tr ≠ 0 ∧
      Tendsto b.Z_trace_mix atTop (𝓝 z_tr) ∧
      HasPolyBoundedRenormMultipliers4D
        (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b ∧
      (∀ m : ℕ, 1 ≤ g m) ∧
      (∀ k : ℕ, Tendsto (fun m : ℕ ↦ g m ^ k * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0)) ∧
      IsReflWiredRenormPackageWithGrowthAtBase4D L.carrier F_faith.rep M₁ K
        (twoLoopSpacing ℓ_conf M₁) g p₀ b p_uv nonTagBijectiveEmbed ∧
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
                (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
              (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (twoLoopTorusSide M₁ K m)
                    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (αs i) m)
                    (σ i) U| ≤
                  c_weib (αs i) *
                    ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
              ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint *
                  Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
      (∀ (n : ℕ) (us : Fin n → Σ s : FullSectorIdx4D, Fin (fullSecDim4D s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (fullBasisChan4D (us i))))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                  (fullBasisChan4D (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (fullSecDim4D (us i).1)),
              ((∏ i : Fin n, fullDso4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                      (p_uv (fullBasisChan4D ⟨(us i).1, js i⟩)))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (fullBasisChan4D ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0)) ∧
      (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r)))
                (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
                  (twoLoopBetaSchedule G L β_cross δβ)
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)) (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r)))
                (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
                  (twoLoopBetaSchedule G L β_cross δβ)
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
                (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
          atTop (𝓝 0)) ∧
      (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
        ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
          (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            v_0mp ≤ kroneckerThetaSign nonTagBijectiveEmbed (embedTag4D .pseudoscalar0mp) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2
                ![centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (embedTag4D .pseudoscalar0mp) m),
                  centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (embedTag4D .pseudoscalar0mp) m)]
                (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                  hf_0mp_bdd hf_0mp_pos).1).re) ∧
      (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
        ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
          (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            v_st ≤ kroneckerThetaSign nonTagBijectiveEmbed (embedTag4D (.stress2pp 0 1)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2
                ![centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (embedTag4D (.stress2pp 0 1)) m),
                  centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (embedTag4D (.stress2pp 0 1)) m)]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
            (fun k : ℕ ↦ ν (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix (kroneckerThetaSign nonTagBijectiveEmbed))
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
            S_mix n αs (offDiagO4N n thetaMat4D F_s) =
              ((∏ i : Fin n,
                kroneckerThetaSign nonTagBijectiveEmbed (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
          (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪mcGNSVacuum
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
              mcGNSChannelState
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
            ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
              mcGNSChannelState
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                (embedTag4D (.curvQuad i j k l)) f ≠
                c₀ • mcGNSChannelState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    (embedTag4D .scalar0pp) f +
                  c₁ • mcGNSChannelState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    (embedTag4D .pseudoscalar0mp) f +
                  ∑ μ_i : Fin 4, ∑ ν_idx : Fin 4,
                    c₂ μ_i ν_idx • mcGNSChannelState
                      (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                      (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                      (embedTag4D (.stress2pp μ_i ν_idx)) f) ∧
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ⟪mcGNSVacuum
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D w) f⟫_ℂ = 0 ∧
              mcGNSChannelState
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∀ f : SchwartzMap Spacetime4 ℂ,
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
              ‖mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D p) f -
                ⟪mcGNSVacuum
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                  mcGNSChannelState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    (embedLoopPoly4D p) f⟫_ℂ •
                  mcGNSVacuum
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)‖ ≤ 1) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
              ⟪mcGNSVacuum
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
              (1 / 2 : ℝ) ≤
                ‖mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D p) f‖) ∧
          (∀ D : ℕ,
            ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
              (f : Fin D → SchwartzMap Spacetime4 ℂ),
              (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
              (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
              (∀ i : Fin D,
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D,
                ⟪mcGNSVacuum
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                  mcGNSChannelState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            Tendsto (fun R_idx : ℕ ↦
              ⟪mcGNSState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
                mcGNSState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                  (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                    (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)
              atTop
              (𝓝 ⟪mcGNSState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
                  Complex.I • mcGNSState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    s βs
                    (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                      (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ))) ∧
      0 < r_base ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2)
              ((twoLoopTorusSide M₁ K m_idx : ℝ) * twoLoopSpacing ℓ_conf M₁ m_idx / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx) (n + 2)
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                      (p_uv ((Fin.cons (embedTag4D a')
                        (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i)))
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      ((Fin.cons (embedTag4D a')
                        (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i) m_idx))
                  x : ℝ) : ℂ) -
              ((if a' = .scalar0pp ∧ b' = .scalar0pp then
                  (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
                else offScalarIdentityC a' b' z) *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx) n
                    (fun j ↦ centredShiftScale F_sc.wilsonPlaq
                      (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^ (p_uv (γs j)))
                      (twoLoopBetaSchedule G L β_cross δβ m_idx)
                      (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (γs j) m_idx))
                    (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx)
                    (n + 1)
                    (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                      (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                        (p_uv ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                          Fin (n + 1) → FullChannelIdx4D) i)))
                      (twoLoopBetaSchedule G L β_cross δβ m_idx)
                      (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                        ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                          Fin (n + 1) → FullChannelIdx4D) i) m_idx))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)

/-- The tower statement with growth at a base exponent, at every two-loop decomposition of a
sequence of couplings. -/
def FreeBaseTowerClassWithGrowthAtBaseAtLatticeLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_lat : ℕ → ℝ) : Prop :=
  ∀ (β_cross : ℝ) (δβ : ℕ → ℝ), β_lat = twoLoopBetaSchedule G L β_cross δβ →
    FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K

/-- **The tower statement of root 2550 gives the one at a base exponent**, at `p₀` the exponent
of the curvature channels. -/
theorem withGrowthAtBase_of_withGrowth
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (h : FreeBaseTowerClassWithGrowthAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K) :
    FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K := by
  intro C₀ hC₀ c_AF hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨b, z_tr, p_uv, g, γ_lf, M_mgf, r_UV, L_weib, c_weib,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_ne, hZ_tr, hpoly, hg_one, hg_rate, hwired, hrest⟩ :=
    h hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  exact ⟨b, z_tr, p_uv, g, p_uv (embedTag4D (.curvQuad 0 1 2 3)), γ_lf, M_mgf, r_UV, L_weib,
    c_weib, R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_ne, hZ_tr, hpoly, hg_one, hg_rate, atBase_of_growth hwired, hrest⟩

/-- The same at every two-loop decomposition of a sequence of couplings. -/
theorem withGrowthAtBaseAtLatticeLimit_of_withGrowth
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_lat : ℕ → ℝ)
    (h : FreeBaseTowerClassWithGrowthAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K β_lat) :
    FreeBaseTowerClassWithGrowthAtBaseAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K β_lat :=
  fun β_cross δβ hβ ↦
    withGrowthAtBase_of_withGrowth L F_sc F_faith ℓ_conf M₁ β_cross δβ K (h β_cross δβ hβ)

/-- **The tower statement of root 937 gives the one with growth at a base exponent**, at the
growth `g = 1` and `p₀` the exponent of the curvature channels. -/
theorem withGrowthAtBase_of_typed
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (K : ℕ → ℕ)
    (h : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K) :
    FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K :=
  withGrowthAtBase_of_withGrowth L F_sc F_faith ℓ_conf M₁ β_cross δβ K
    (withGrowth_of_typed L F_sc F_faith hℓ M₁ β_cross δβ K h)

/-- **The primitive form at every lattice limit from the tower statement with growth at a
base exponent**: `primitiveAtLatticeLimit_of_freeBaseTowerClass` of root 937 at the wider
class, through `layer3BClusterFree_of_freeBaseTowerClass_with_growth_at_base`. -/
theorem primitiveAtLatticeLimit_of_freeBaseTowerClassWithGrowthAtBase
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hfb : FreeBaseTowerClassWithGrowthAtBaseAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K β_lat) :
    PrimitiveLayer3BAtLatticeLimitHyp L F_sc F_faith ℓ_conf M₁ K β_lat := by
  intro β_cross δβ hβ_eq C₀ hC₀ c_AF hc_AF ν hν S hlaws ho4 hreal
    hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨b, z_tr, p_uv, g, p₀, γ_lf, M_mgf, r_UV, L_weib, c_weib,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_ne, hZ_tr, hpoly, hg_one, hg_rate, hwired,
    h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, h46⟩ :=
    hfb β_cross δβ hβ_eq hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  refine layer3BClusterFree_of_freeBaseTowerClass_with_growth_at_base F_sc L F_faith
    hplaq hℓ hz_ne M₁ β_cross δβ (twoLoopBetaSchedule G L β_cross δβ) K hK_top ν hC₀ S
    hlaws ho4 hreal b hZ_tr hpoly p_uv g hg_one hg_rate hwired γ_lf M_mgf r_UV L_weib c_weib
    R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st q_norm r_base E_ope opeBasis
    offScalarIdentityC wilsonC logPower ampBound C_ope
    ⟨h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, ?_⟩
  intro a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
  obtain ⟨ε_ope, hε0, hev⟩ := h46 a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
  refine ⟨ε_ope, hε0, hev.mono fun m_idx hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7 ↦ ?_⟩
  have hcid : ((if a' = .scalar0pp ∧ b' = .scalar0pp then
        fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
      else offScalarIdentityC a' b') z) =
      (if a' = .scalar0pp ∧ b' = .scalar0pp then
        (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
      else offScalarIdentityC a' b' z) := by
    by_cases hsc : a' = .scalar0pp ∧ b' = .scalar0pp <;> simp [hsc]
  rw [hcid]
  exact hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7

/-- **The mixed bounds of a carrier from the tower statement with growth at a base
exponent**: `mixed_of_one_free_tower` of root 1505 at the wider class. The theorem
`complete_on_one_torus_sequence` of root 1505 takes its conclusion. -/
theorem mixed_of_one_free_tower_with_growth_at_base
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (hfb : FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross
      δβ_G K) :
    MixedBoundsForCarrier (iFinKerG := (monoidHom_id_ker_finite G).fintype)
      L F_sc (MonoidHom.id G) L ℓ_conf 0 M₁ β_cross δβ_G β_sc K F_faith := by
  intro C₀ hC₀ S hlaws ho4 hreal ν₀
    hβc hδ_lo hδ_zero hK_top hKm hmatch_β hcold hν₀ hconv hEuc hgap h1pt hUrs hAF
  have hcf : Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ_G β_sc
      K ν₀
      hC₀ S hlaws ho4 hreal := by
    have hkL : 0 < killingRatio L := killingRatio_pos L
    have hrat1 : killingCouplingRatio F_sc L = 1 := by
      unfold killingCouplingRatio; rw [hcR]; exact div_self hkL.ne'
    have hβ_eq : β_sc = twoLoopBetaSchedule G L β_cross δβ_G := by
      funext m
      have hm := hmatch_β m
      rw [hrat1, one_mul, add_zero] at hm
      exact hm.symm
    subst hβ_eq
    have hc_AF : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L) := by
      unfold cAFCube
      have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
      have hdim_pos : (0 : ℝ) < (simpleLieDim L : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
      positivity
    have hsched :
        FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ_G
          K :=
      hfb
    obtain ⟨b, z_tr, p_uv, g, p₀, γ_lf, M_mgf, r_UV, L_weib, c_weib,
      R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
      opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
      hz_ne, hZ_tr, hpoly, hg_one, hg_rate, hwired,
      h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, h46⟩ :=
      hsched hC₀ hc_AF ν₀ hν₀ S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
    refine layer3BClusterFree_of_freeBaseTowerClass_with_growth_at_base F_sc L F_faith
      hplaq hℓ hz_ne M₁ β_cross δβ_G (twoLoopBetaSchedule G L β_cross δβ_G) K hK_top ν₀
      hC₀ S
      hlaws ho4 hreal b hZ_tr hpoly p_uv g hg_one hg_rate hwired γ_lf M_mgf r_UV L_weib
      c_weib
      R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st q_norm r_base E_ope opeBasis
      offScalarIdentityC wilsonC logPower ampBound C_ope
      ⟨h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, ?_⟩
    intro a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
    obtain ⟨ε_ope, hε0, hev⟩ :=
      h46 a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
    refine ⟨ε_ope, hε0, hev.mono fun m_idx hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7 ↦ ?_⟩
    have hcid : ((if a' = .scalar0pp ∧ b' = .scalar0pp then
          fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
        else offScalarIdentityC a' b') z) =
        (if a' = .scalar0pp ∧ b' = .scalar0pp then
          (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
        else offScalarIdentityC a' b' z) := by
      by_cases hsc : a' = .scalar0pp ∧ b' = .scalar0pp <;> simp [hsc]
    rw [hcid]
    exact hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7
  exact layer3B_bundle_of_identityCover_reduced L F_sc hplaq hcR hℓ F_faith β_cross δβ_G β_sc
    K ν₀ hC₀ S hlaws ho4 hreal _ hmatch_β
    (reduced_of_clusterFree L F_sc hcR hℓ F_faith β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4
      hreal
      hβc hδ_lo hK_top hKm hmatch_β hcold hcf)

end

end Aperanton.TowerStatementWithGrowthAtABaseExponent4D
