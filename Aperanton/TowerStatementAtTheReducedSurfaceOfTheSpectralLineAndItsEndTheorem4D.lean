/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurfaceOfTheSpectralLine4D
import Aperanton.ReducedBundleOfTheSpectralLineFromAFreeBaseTowerWithGrowthAtABaseExponent4D
import Aperanton.TowerStatementWithGrowingCurvatureMultipliersAtABaseExponent4D

/-!
# The tower statement at the reduced surface of the spectral line, and its end theorem

Namespace `Aperanton.TowerStatementAtTheReducedSurface4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The end theorem with the reduced bundle along one schedule
(`complete_of_cold_schedule_annulus_orders_and_reduced_tower`, root 2631); the reduced bundle
from a free base tower of the class with growth at a base exponent, at rank zero
(`specSO4Reduced_of_freeBaseTowerClass_with_growth_at_base`); the premises of the tower
statement of root 2561 and its laws of the class.

## What it proves

1. `FreeBaseTowerClassReducedAtScheduleLimitHyp`, a definition: THE TOWER STATEMENT AT THE
   REDUCED SURFACE. Along a two-loop schedule, at every subsequence and every limit family of
   the lattice Schwinger functions of the rescaled cube field with the premises of root 2561:
   there are a base tower with polynomially bounded multipliers, a non-zero limit of its trace
   mixing and the reflection-wired package with growth at a base exponent, an exponent map, and
   the fifteen dynamical conjuncts at the couplings of the schedule.
2. `reducedTowerBounds_of_one_free_tower`: 1 gives the hypothesis
   `ReducedTowerBoundsAtSchedule` of root 2631, for a carrier with the plaquette function and
   the Killing ratio of the group.
3. `complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement`: THE END THEOREM. For
   a simply connected compact simple group with a faithful carrier and any faithful carrier
   `F_faith`: from one cold schedule, the second premise with moment bounds and 1 along the
   schedule, on the tori of any `K` with `m ≤ K m`, the three structures exist.

## The fifteen dynamical conjuncts

The three constants of the bound of the annulus conditionals and the signs of its factors;
that bound at `n` sites; the rotation conjunct; the Ward conjunct; the floors of the reflected
pairs of the pseudoscalar channel, of the stress channel `(0, 1)` and of the difference of the
curvature channels `(0, 1, 2, 3)` and `(0, 2, 3, 1)`, at the lattice and eventually along the
schedule; the bound `c_p_uv * (dimension + 1)` of the exponents of the loop channels; at every
limit of the mixed functions of the centred tower: for every proper word and for every
non-trivial loop monomial a test function at which the state of its channel is not zero, the
linearly independent families of every dimension, the charge relation of the stress channel
at `1 ≤ r` and `1 ≤ s`; the radius and the two bounds of the expansion.

## The row

Root 2561 holds the tower statement with the members on the channel states of every limit in
the forms of root 669, and root 2562 the end theorems that take it. In 1 those members stand
in the forms of root 693: every loop channel and every proper word enter through a state that
is not zero, and the member on the curvature channels is a floor at the lattice, of the kind
of the floors of the pseudoscalar and stress pairs.

## The constant at the values its hypotheses force

No new constant.

## The controls

The premises and the six laws of the class in 1 are those of root 2561, word for word; the
fifteen conjuncts are those of the theorem at rank zero of the module of the reduced bundle,
word for word, at the couplings `twoLoopBetaSchedule G L β_cross δβ` (generator
`proofplan_1219/hb/red1/mk_ng.cjs`, every cut checked by its first and last words), so 2 hands
them to that theorem as they stand.

## The field it works towards

The third premise of the end theorems (`hfb`): the statement that a proof of the composite
fields of one group has to meet is 1.

## Domain of the theorems

A simply connected compact connected simple Lie group `G : Type` at its identity cover.
-/

set_option autoImplicit false

namespace Aperanton.TowerStatementAtTheReducedSurface4D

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
open Aperanton.ReducedBundleFromAFreeBaseTowerWithGrowthAtABaseExponent4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D

noncomputable section

section Statement

/-- **THE TOWER STATEMENT AT THE REDUCED SURFACE OF THE SPECTRAL LINE.** The statement
`FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp` of root 2561 with its members on the
channel states of every limit in the forms of root 693. Along a two-loop schedule, at every
subsequence `ν₀` and every limit family `S` with the premises of root 2561: there are a base
tower `b` with polynomially bounded multipliers, a non-zero limit of its trace mixing and the
reflection-wired package with growth at a base exponent, an exponent map `p_uv`, and the
fifteen dynamical conjuncts of `specSO4Reduced_of_freeBaseTowerClass_with_growth_at_base` at
the couplings of the schedule: the bound of the annulus conditionals, the rotation conjunct,
the Ward conjunct, the floors of the reflected pairs of the pseudoscalar channel, of the
stress channel `(0, 1)` and of the difference of the curvature channels `(0, 1, 2, 3)` and
`(0, 2, 3, 1)`, the bound `c_p_uv * (dimension + 1)` of the exponents of the loop channels, a
state that is not zero for every proper word and for every non-trivial loop monomial, the
linearly independent families, the charge relation at `1 ≤ r` and `1 ≤ s`, and the three
conjuncts of the expansion. -/
def FreeBaseTowerClassReducedAtScheduleLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν₀ : ℕ → ℕ), StrictMono ν₀ →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k))) (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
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
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k))) (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
              (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    ∃ (b : CurvatureRenormTower4D) (z_tr : ℝ) (p_uv : FullChannelIdx4D → ℕ) (g : ℕ → ℝ)
      (p₀ : ℕ)
      (γ_lf M_mgf r_UV : ℝ)
      (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
      (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
      (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
      (R_w t_w v_w : ℝ) (f_w : SchwartzMap Spacetime4 ℂ)
      (c_p_uv : ℕ) (r_base : ℝ) (E_ope : OPERemainderExponent4D)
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
        (twoLoopSpacing ℓ_conf M₁) g p₀ b p_uv nonTagBijectiveEmbed ∧ (
      let β_sc : ℕ → ℝ := twoLoopBetaSchedule G L β_cross δβ
      letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let c_amp : FullChannelIdx4D → ℝ := fun _ ↦ 1
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign nonTagBijectiveEmbed
      let SectorIdx := FullSectorIdx4D
      let secDim := fullSecDim4D
      let basisChan := fullBasisChan4D
      let D_so4 := fullDso4
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 M_m) → G))
              (Y : Fin n → (Link4D (cube4 M_m) → G) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 M_m)) ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                  M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
      (∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (c_amp (basisChan (us i)) * a_m⁻¹ ^ (p_uv (basisChan (us i))))
                (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
              ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (c_amp (basisChan ⟨(us i).1, js i⟩) *
                      a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                    (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0)) ∧
      (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr a_m m ν_dir)) G_s.1)
          atTop (𝓝 0)) ∧
      (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
        ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
          (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (c_amp (embedTag4D .pseudoscalar0mp) *
                a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
            v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_m, φ_m]
                (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                  hf_0mp_bdd hf_0mp_pos).1).re) ∧
      (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
        ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
          (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (c_amp (embedTag4D (.stress2pp 0 1)) *
                a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
            v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∃ (hR_w : 0 < R_w) (ht_w : 0 < t_w), 0 < v_w ∧
        ∃ (hf_w_bdd : ∀ v : Spacetime4, f_w v ≠ 0 → euclidNormSq4 v ≤ R_w ^ 2)
          (hf_w_pos : ∀ v : Spacetime4, f_w v ≠ 0 → t_w ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ₁ := centredShiftScale F_sc.wilsonPlaq
              (c_amp (embedTag4D (.curvQuad 0 1 2 3)) *
                a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 1 2 3))))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
            let φ₂ := centredShiftScale F_sc.wilsonPlaq
              (c_amp (embedTag4D (.curvQuad 0 2 3 1)) *
                a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 2 3 1))))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)
            let φ_diff : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
              fun x U ↦ φ₁ x U - φ₂ x U
            v_w ≤ θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_diff, φ_diff]
                (reflPairOffDiag R_w hR_w t_w ht_w f_w
                  hf_w_bdd hf_w_pos).1).re) ∧
      (∀ p : ClosedLoopPoly4D,
        p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1)) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix θ_sign)
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
            S_mix n αs (offDiagO4N n thetaMat4D F_s) =
              ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
          let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
            (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
            (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
          let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
          let ch := mcGNSChannelState W_sys hpos_sys
          let Ω_f := mcGNSVacuum W_sys hpos_sys
          let ms := mcGNSState W_sys hpos_sys
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ch (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
              ch (embedLoopPoly4D p) f₀ ≠ 0) ∧
          (∀ D : ℕ,
            ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
              (f : Fin D → SchwartzMap Spacetime4 ℂ),
              (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
              (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
              (∀ i : Fin D,
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
            ∀ (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
            let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
            Tendsto (fun R_idx : ℕ ↦
              ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
              atTop
              (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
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
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
              (Link4D (cube4 M_m) → G) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a' = .scalar0pp ∧ b' = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a' b'
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a')
                    (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m
                    (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|))

/-- **THE REDUCED BUNDLE ALONG THE SCHEDULE FROM THE TOWER STATEMENT AT THE REDUCED SURFACE.** The
statement above gives the hypothesis `ReducedTowerBoundsAtSchedule` of the end theorem, for a
carrier `F_sc` with the plaquette function and the Killing ratio of the group, at the
couplings `β_sc` that the schedule of the group gives. -/
theorem reducedTowerBounds_of_one_free_tower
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
    (hfb : FreeBaseTowerClassReducedAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ_G
      K) :
    ReducedTowerBoundsAtSchedule L F_sc ℓ_conf M₁ β_cross δβ_G β_sc K F_faith := by
  intro C₀ hC₀ S hlaws ho4 hreal ν₀
    hβc hδ_lo hδ_zero hK_top hKm hmatch_β hcold hν₀ hconv hEuc hgap h1pt hUrs hAF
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
  obtain ⟨b, z_tr, p_uv, g, p₀, γ_lf, M_mgf, r_UV, L_weib, c_weib,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w, c_p_uv, r_base,
    E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_ne, hZ_tr, hpoly, hg_one, hg_rate, hwired, hrem⟩ :=
    hfb hC₀ hc_AF ν₀ hν₀ S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  exact specSO4Reduced_of_freeBaseTowerClass_with_growth_at_base F_sc L F_faith
    hplaq hℓ hz_ne M₁ β_cross δβ_G (twoLoopBetaSchedule G L β_cross δβ_G) K hK_top ν₀
    hC₀ S hlaws ho4 hreal b hZ_tr hpoly p_uv g hg_one hg_rate hwired γ_lf M_mgf r_UV L_weib
    c_weib R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st R_w t_w v_w f_w c_p_uv r_base E_ope
    opeBasis offScalarIdentityC wilsonC logPower ampBound C_ope hrem

end Statement

section EndTheorem

open Filter Topology MeasureTheory
open scoped InnerProductSpace
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.SignedWilsonIntervals4D
open Aperanton.OnePhysicalTorusSequence4D Aperanton.FullEnergySpectrum4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D

/-- **THE END THEOREM WITH MOMENT BOUNDS AND THE TOWER STATEMENT AT THE REDUCED SURFACE.** For a
simply connected compact simple group with a faithful carrier and any faithful carrier
`F_faith`: from one cold schedule, the moment bounds of the centred annulus mean of the cell
field with the three other clauses of the second premise, and the tower statement at the
reduced surface along the schedule, on the tori of any `K` with `m ≤ K m`, the three
structures exist. -/
theorem complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (hfb : FreeBaseTowerClassReducedAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  complete_of_cold_schedule_annulus_orders_and_reduced_tower L hfaith hℓ hcs K hK h2A F_faith
    (reducedTowerBounds_of_one_free_tower L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      rfl rfl hℓ b e _ K F_faith hfb)

end EndTheorem

end

end Aperanton.TowerStatementAtTheReducedSurface4D
