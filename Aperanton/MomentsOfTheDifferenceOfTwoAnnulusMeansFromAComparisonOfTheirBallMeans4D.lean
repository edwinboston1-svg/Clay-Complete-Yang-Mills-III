/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MomentsOfTheAnnulusMeanOfAFieldLessTheKernelMeanOfAFunctionOfTheBlockField4D

/-!
# The moments of the difference of two annulus means from a comparison of their ball means

Namespace
`Aperanton.MomentsOfTheDifferenceOfTwoAnnulusMeansFromAComparisonOfTheirBallMeans4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's mean `ymExpect4D` of a continuous plaquette function `s` at a coupling `β` on a torus
`cube4 M`; the ball mean `ballCondExpect` at the origin and the centred annulus mean
`annulusCondCentred` at the origin of site fields whose values at the origin are continuous
functions of the configuration.

## What it proves

1. `abs_ymExpect4D_sub_le_of_ballCondExpect`: if at every configuration the ball means of
   `Φ` and `Φ'` at one radius differ by at most `ε + C` times the ball mean of `b`, then
   Wilson's means of `Φ` and `Φ'` differ by at most `ε + C E b`.
2. `abs_annulusCondCentred_sub_le_of_ballCondExpect`: AT EVERY CONFIGURATION: if at the radii
   `R + j`, `j < R`, the ball means of `Φ` and `Φ'` differ by at most `ε + C` times the ball
   mean of `b`, the annulus means of two fields with the values `Φ`, `Φ'` at the origin differ
   by at most the mean over `j` of `2 ε + C (ball mean of b at R + j + E b)`.
3. `ymExpect4D_abs_annulusCondCentred_sub_pow_le_of_ballCondExpect`: THE MOMENTS: under the
   hypothesis of 2, for `b` with values in `[0, 1]`, `R ≥ 1` and every `k ≥ 1`:
   `E |annulus mean of ψ - annulus mean of ψ'| ^ k ≤ (4 ε) ^ k + 2 (4 C) ^ k E b`.
4. `continuous_annulusCondCentred_zero`: the annulus mean at the origin is continuous when
   the value of the field at the origin is.
5. `ymExpect4D_abs_annulusCondCentred_chain_pow_le`: THE CHAIN: for site fields `ψ 0, …, ψ n`
   with continuous values at the origin, functions `b i` with values in `[0, 1]`, constants
   `ε i, C i ≥ 0` with the hypothesis of 2 for each pair `ψ i, ψ (i + 1)`, `i < n`, and
   weights `θ i > 0`, `i < n`, of sum one: for `R ≥ 1` and `k ≥ 1`
   `E |annulus mean of ψ 0 - annulus mean of ψ n| ^ k ≤
   Σ_{i < n} θ i ((4 ε i / θ i) ^ k + 2 (4 C i / θ i) ^ k E (b i))`.

## The row

Root 2372 bounds the moments of the difference of the annulus means of a field and of the
kernel mean of a function of the block field from a hypothesis on the one-rung means at every
coarse field. Its proof reads that hypothesis only through a comparison of the ball means of
the two functions with the ball mean of the kernel weight of the exceptional set (roots 2357's
`abs_ballCondExpect_sub_kernelMean_le`). Here the moments are proved from that comparison
alone, for any three continuous functions, and for a chain of fields: the form in which a step
at a level below the top enters, where the two functions are kernel means of functions of two
consecutive block fields and `b` is the kernel weight of the exceptional set of the coarser
one.

## The constant at the values its hypotheses force

At one pair the bound is that of root 2372, `(4 ε) ^ k + 2 (4 C) ^ k E b`. Along a chain of
`n` pairs with the weights `θ i = 1 / n` the bound is
`n ^ (k - 1) Σ ((4 ε i) ^ k + 2 (4 C i) ^ k E (b i))`; with errors `ε i ≤ ε₀ λ ^ i`, `λ < 1`,
and the weights `θ i = (1 - √λ) √λ ^ i / (1 - √λ ^ n)` the first terms sum to at most
`(4 ε₀ / (1 - √λ)) ^ k`, free of `n`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594) in the form of the moment bounds of root 2371: the steps at the levels below the top
step of the cell field, each of which is a comparison of the ball means of the kernel means
of the pickups of two consecutive block fields.

## The controls

With `n = 1` and `θ 0 = 1` the chain is 3. With `b = 0` the bound of 3 is `(4 ε) ^ k`. With
`ε = 0` and `C = 0` the hypothesis says the ball means agree and the annulus means agree at
every configuration. At `k = 1` the bound of 3 is `4 ε + 8 C E b` against `2 ε + 2 C E b` from
2 and the tower rule: the factors `2 ^ k` are not sharp.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous `s`, every coupling, every
torus `cube4 M`, `R ≥ 1`, `k ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheDifferenceOfTwoAnnulusMeansFromAComparisonOfTheirBallMeans4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
open Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.RungProxiesFromFibreRangesOfCentredRungTerms4D
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
open Aperanton.TwoLoopLawOfTheLastColdScheduleFromTheFourClauses4D
open Aperanton.RungProxiesFromTheProductOfConditionalMomentsOfTheRungTerms4D
open Aperanton.MatchingFinishLineFromTheNamedStatementsAlongReadSchedules4D
open Aperanton.MatchingFinishLineOnTheTwoLadderBoundsAndTheRungForms4D
open Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
open Aperanton.FinishLineOnTheStepLawOfTheLastColdCouplingAndTheNamedStatements4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.TelescopeOfThePyramidMeanDownTheLevelsAndTheTwoLadderBoundsFromRungIdentities4D
open Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.AnnulusMomentBoundFromTheLadderMeansOfAFunctionOfTheTrajectory4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.LadderLawOfTheTopPairAndTheAnnulusBoundForAFieldCorrectedAtTheTopStep4D
open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BlockedWeightSchurExtraction4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
open Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D
open Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.ZeroMeanUnderTheBlockKernelOfTheDialObservablesOfTheCoarseLinks4D
open Aperanton.AnnulusMomentBoundFromTheTermsOfADecompositionOfTheDialCorrectedCellField4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D
open Aperanton.LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D
open Aperanton.TopPairOfALadderPointInTrajectoryCoordinatesAndTheCorrectedCellField4D
open Aperanton.ConditionalMeansOfTheCorrectedCellFieldOverTheFinestLevelAreOneRungMeans4D
open Filter Topology MeasureTheory
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open MeasureTheory Filter
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D
open Aperanton.MomentsOfTheAnnulusMeanOfAFieldLessTheKernelMeanOfAFunctionOfTheBlockField4D

/-! ## Section 1. Wilson's means from the ball means -/

/-- **(1) `abs_ymExpect4D_sub_le_of_ballCondExpect`.** If at every configuration the ball
    means of `Φ` and `Φ'` at one radius differ by at most `ε + C` times the ball mean of `b`,
    then Wilson's means of `Φ` and `Φ'` differ by at most `ε + C E b`. -/
theorem abs_ymExpect4D_sub_le_of_ballCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (ρ : ℕ)
    (z : Site4D (cube4 M))
    {Φ Φ' b : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (hb : Continuous b) {ε C : ℝ}
    (hcmp : ∀ W : Link4D (cube4 M) → G,
      |ballCondExpect G s β M ρ z Φ W - ballCondExpect G s β M ρ z Φ' W| ≤
        ε + C * ballCondExpect G s β M ρ z b W) :
    |ymExpect4D G s β (cube4 M) Φ - ymExpect4D G s β (cube4 M) Φ'| ≤
      ε + C * ymExpect4D G s β (cube4 M) b := by
  have hXΦ : Continuous (ballCondExpect G s β M ρ z Φ) :=
    (continuous_ballCondExpect G hs β M ρ z hΦ).2
  have hXP : Continuous (ballCondExpect G s β M ρ z Φ') :=
    (continuous_ballCondExpect G hs β M ρ z hΦ').2
  have hXb : Continuous (ballCondExpect G s β M ρ z b) :=
    (continuous_ballCondExpect G hs β M ρ z hb).2
  have hXsub : Continuous fun W : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M ρ z Φ W - ballCondExpect G s β M ρ z Φ' W := hXΦ.sub hXP
  have hCb : Continuous fun W : Link4D (cube4 M) → G ↦
      C * ballCondExpect G s β M ρ z b W := continuous_const.mul hXb
  have hY : Continuous fun W : Link4D (cube4 M) → G ↦
      ε + C * ballCondExpect G s β M ρ z b W := continuous_const.add hCb
  have hYn : Continuous fun W : Link4D (cube4 M) → G ↦
      -(ε + C * ballCondExpect G s β M ρ z b W) := hY.neg
  have hup : ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        ballCondExpect G s β M ρ z Φ W - ballCondExpect G s β M ρ z Φ' W) ≤
      ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        ε + C * ballCondExpect G s β M ρ z b W) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hXsub hY
      (fun W ↦ (abs_le.mp (hcmp W)).2)
  have hlo : ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        -(ε + C * ballCondExpect G s β M ρ z b W)) ≤
      ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        ballCondExpect G s β M ρ z Φ W - ballCondExpect G s β M ρ z Φ' W) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hYn hXsub
      (fun W ↦ (abs_le.mp (hcmp W)).1)
  have eX : ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        ballCondExpect G s β M ρ z Φ W - ballCondExpect G s β M ρ z Φ' W) =
      ymExpect4D G s β (cube4 M) Φ - ymExpect4D G s β (cube4 M) Φ' := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M) hXΦ hXP,
      ymExpect4D_ballCondExpect_eq G hs β (r := ρ) z hΦ,
      ymExpect4D_ballCondExpect_eq G hs β (r := ρ) z hΦ']
  have eY : ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        ε + C * ballCondExpect G s β M ρ z b W) =
      ε + C * ymExpect4D G s β (cube4 M) b := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M)
        (continuous_const : Continuous fun _ : Link4D (cube4 M) → G ↦ ε) hCb,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) ε,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) C,
      ymExpect4D_ballCondExpect_eq G hs β (r := ρ) z hb]
  have eN : ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        -(ε + C * ballCondExpect G s β M ρ z b W)) =
      -(ε + C * ymExpect4D G s β (cube4 M) b) := by
    have h := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg G s β (cube4 M)
      (fun W : Link4D (cube4 M) → G ↦ ε + C * ballCondExpect G s β M ρ z b W)
    rw [eY] at h
    exact h
  rw [eX, eY] at hup
  rw [eN, eX] at hlo
  exact abs_le.mpr ⟨hlo, hup⟩

/-! ## Section 2. The annulus means at every configuration -/

/-- **(2) `abs_annulusCondCentred_sub_le_of_ballCondExpect`.** If at the radii `R + j`,
    `j < R`, the ball means of `Φ` and `Φ'` differ at every configuration by at most `ε + C`
    times the ball mean of `b`, then at every configuration the annulus means of two fields
    with the values `Φ`, `Φ'` at the origin differ by at most the mean over `j` of
    `2 ε + C (ball mean of b at R + j + E b)`. -/
theorem abs_annulusCondCentred_sub_le_of_ballCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    {Φ Φ' b : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (hb : Continuous b) {ε C : ℝ}
    {ψ ψ' : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ : ψ 0 = Φ) (hψ' : ψ' 0 = Φ')
    (hcmp : ∀ (j : Fin R) (W : Link4D (cube4 M) → G),
      |ballCondExpect G s β M (R + j.1) 0 Φ W - ballCondExpect G s β M (R + j.1) 0 Φ' W| ≤
        ε + C * ballCondExpect G s β M (R + j.1) 0 b W)
    (U : Link4D (cube4 M) → G) :
    |annulusCondCentred G s β M R ψ 0 U - annulusCondCentred G s β M R ψ' 0 U| ≤
      1 / (R : ℝ) * ∑ j : Fin R, (2 * ε + C *
        (ballCondExpect G s β M (R + j.1) 0 b U + ymExpect4D G s β (cube4 M) b)) := by
  have hw : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
  have efm : fieldMean s β (cube4 M) ψ = ymExpect4D G s β (cube4 M) Φ := by
    unfold fieldMean
    rw [hψ]
  have efm' : fieldMean s β (cube4 M) ψ' = ymExpect4D G s β (cube4 M) Φ' := by
    unfold fieldMean
    rw [hψ']
  have hterm : ∀ j : Fin R,
      |(ballCondExpect G s β M (R + j.1) 0 (ψ 0) U - fieldMean s β (cube4 M) ψ) -
          (ballCondExpect G s β M (R + j.1) 0 (ψ' 0) U - fieldMean s β (cube4 M) ψ')| ≤
        2 * ε + C *
          (ballCondExpect G s β M (R + j.1) 0 b U + ymExpect4D G s β (cube4 M) b) := by
    intro j
    have h4 := hcmp j U
    have hA := abs_ymExpect4D_sub_le_of_ballCondExpect G hs β (R + j.1) 0 hΦ hΦ' hb (hcmp j)
    rw [efm, efm', hψ, hψ']
    have e : (ballCondExpect G s β M (R + j.1) 0 Φ U - ymExpect4D G s β (cube4 M) Φ) -
          (ballCondExpect G s β M (R + j.1) 0 Φ' U - ymExpect4D G s β (cube4 M) Φ') =
        (ballCondExpect G s β M (R + j.1) 0 Φ U -
            ballCondExpect G s β M (R + j.1) 0 Φ' U) -
          (ymExpect4D G s β (cube4 M) Φ - ymExpect4D G s β (cube4 M) Φ') := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  unfold annulusCondCentred
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin R))) ↦ hterm j)) hw

/-! ## Section 3. The moments -/

/-- **(3) `ymExpect4D_abs_annulusCondCentred_sub_pow_le_of_ballCondExpect`.** THE MOMENTS OF
    THE DIFFERENCE OF TWO CENTRED ANNULUS MEANS FROM A COMPARISON OF THEIR BALL MEANS. Under
    the hypothesis of (2), for `b` with values in `[0, 1]`, `R ≥ 1` and every `k ≥ 1`, the
    `k`-th moment of `annulusCondCentred ψ - annulusCondCentred ψ'` is at most
    `(4 ε) ^ k + 2 (4 C) ^ k E b`. -/
theorem ymExpect4D_abs_annulusCondCentred_sub_pow_le_of_ballCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {Φ Φ' b : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (hbc : Continuous b) (hb01 : ∀ U, 0 ≤ b U ∧ b U ≤ 1) {ε C : ℝ} (hε : 0 ≤ ε)
    (hC : 0 ≤ C)
    {ψ ψ' : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ : ψ 0 = Φ) (hψ' : ψ' 0 = Φ')
    (hcmp : ∀ (j : Fin R) (W : Link4D (cube4 M) → G),
      |ballCondExpect G s β M (R + j.1) 0 Φ W - ballCondExpect G s β M (R + j.1) 0 Φ' W| ≤
        ε + C * ballCondExpect G s β M (R + j.1) 0 b W)
    {k : ℕ} (hk : 1 ≤ k) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ |annulusCondCentred G s β M R ψ 0 U -
          annulusCondCentred G s β M R ψ' 0 U| ^ k) ≤
      (4 * ε) ^ k + 2 * (4 * C) ^ k * ymExpect4D G s β (cube4 M) b := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR1 : 1 / (R : ℝ) * (R : ℝ) = 1 := by field_simp
  have hw0 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
  have hk0 : k ≠ 0 := by omega
  have hpw := abs_annulusCondCentred_sub_le_of_ballCondExpect G hs β hΦ hΦ' hbc hψ hψ' hcmp
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = ymExpect4D G s β (cube4 M) b := ⟨_, rfl⟩
  rw [← hwdef] at hpw ⊢
  have hwn : 0 ≤ w := by
    rw [hwdef]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β (cube4 M)
      (fun U ↦ (hb01 U).1)
  have hw1 : w ≤ 1 := by
    have h := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hbc
      (continuous_const : Continuous fun _ : Link4D (cube4 M) → G ↦ (1 : ℝ))
      (fun U ↦ (hb01 U).2)
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) 1, ← hwdef] at h
    exact h
  obtain ⟨P, hP⟩ : ∃ P : Fin R → (Link4D (cube4 M) → G) → ℝ,
      P = fun j U ↦ ballCondExpect G s β M (R + j.1) 0 b U := ⟨_, rfl⟩
  have hPe : ∀ (j : Fin R) (U : Link4D (cube4 M) → G),
      P j U = ballCondExpect G s β M (R + j.1) 0 b U := fun j U ↦ by rw [hP]
  have hPf : ∀ j : Fin R, P j = ballCondExpect G s β M (R + j.1) 0 b :=
    fun j ↦ funext (hPe j)
  have hPc : ∀ j, Continuous (P j) := fun j ↦ by
    rw [hPf j]
    exact (continuous_ballCondExpect G hs β M (R + j.1) 0 hbc).2
  have hP01 : ∀ j U, 0 ≤ P j U ∧ P j U ≤ 1 := fun j U ↦ by
    rw [hPe j U]
    refine ⟨ballCondExpect_nonneg_of_nonneg G hs β (r := R + j.1) 0 hbc
      (fun U' ↦ (hb01 U').1) U, ?_⟩
    have haff := ballCondExpect_affine G hs β (r := R + j.1) 0 hbc 1 (-1) U
    have hnn := ballCondExpect_nonneg_of_nonneg G hs β (r := R + j.1) 0
      (h := fun U' ↦ 1 + -1 * b U') (continuous_const.add (continuous_const.mul hbc))
      (fun U' ↦ by linarith [(hb01 U').2]) U
    rw [haff] at hnn
    linarith
  have hEP : ∀ j, ymExpect4D G s β (cube4 M) (P j) = w := fun j ↦ by
    rw [hPf j, hwdef]
    exact ymExpect4D_ballCondExpect_eq G hs β (r := R + j.1) 0 hbc
  have hsumc : Continuous (fun U : Link4D (cube4 M) → G ↦ ∑ j : Fin R, P j U) :=
    continuous_finsetSum _ fun j _ ↦ hPc j
  -- the bound at every configuration
  have hpt : ∀ U : Link4D (cube4 M) → G,
      |annulusCondCentred G s β M R ψ 0 U - annulusCondCentred G s β M R ψ' 0 U| ^ k ≤
        ((4 * ε) ^ k + (4 * C) ^ k * w) +
          ((4 * C) ^ k * (1 / (R : ℝ))) * ∑ j : Fin R, P j U := by
    intro U
    have hS0 : 0 ≤ ∑ j : Fin R, P j U := Finset.sum_nonneg fun j _ ↦ (hP01 j U).1
    have hS1 : ∑ j : Fin R, P j U ≤ (R : ℝ) := by
      have h := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin R))) ↦
        (hP01 j U).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      exact h
    have hQ0 : 0 ≤ 1 / (R : ℝ) * ∑ j : Fin R, P j U := mul_nonneg hw0 hS0
    have hQ1 : 1 / (R : ℝ) * ∑ j : Fin R, P j U ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hS1 hw0
      rw [hR1] at h
      exact h
    have hsum : 1 / (R : ℝ) * ∑ j : Fin R, (2 * ε + C * (P j U + w)) =
        2 * ε + C * (1 / (R : ℝ) * ∑ j : Fin R, P j U + w) := by
      have e : ∀ j : Fin R, 2 * ε + C * (P j U + w) = (2 * ε + C * w) + C * P j U :=
        fun j ↦ by ring
      have h1 : ∑ j : Fin R, (2 * ε + C * (P j U + w)) =
          (R : ℝ) * (2 * ε + C * w) + C * ∑ j : Fin R, P j U := by
        rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [h1]
      linear_combination (2 * ε + C * w) * hR1
    have hle : |annulusCondCentred G s β M R ψ 0 U - annulusCondCentred G s β M R ψ' 0 U| ≤
        2 * ε + C * (1 / (R : ℝ) * ∑ j : Fin R, P j U + w) := by
      have h := hpw U
      rw [← hsum]
      simp only [hPe]
      exact h
    have hy0 : 0 ≤ C * (1 / (R : ℝ) * ∑ j : Fin R, P j U + w) :=
      mul_nonneg hC (add_nonneg hQ0 hwn)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hle k
    have h2 := add_pow_le_two_pow_mul (mul_nonneg zero_le_two hε) hy0 k
    have h3 := add_pow_le_two_pow_mul hQ0 hwn k
    have h4 : (1 / (R : ℝ) * ∑ j : Fin R, P j U) ^ k ≤ 1 / (R : ℝ) * ∑ j : Fin R, P j U :=
      pow_le_of_le_one hQ0 hQ1 hk0
    have h5 : w ^ k ≤ w := pow_le_of_le_one hwn hw1 hk0
    have e4 : (4 * ε) ^ k = 2 ^ k * (2 * ε) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    have e5 : (4 * C) ^ k = 2 ^ k * (C ^ k * 2 ^ k) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    have hCk : 0 ≤ C ^ k := pow_nonneg hC k
    have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
    have h6 : (C * (1 / (R : ℝ) * ∑ j : Fin R, P j U + w)) ^ k ≤
        C ^ k * (2 ^ k * (1 / (R : ℝ) * ∑ j : Fin R, P j U + w)) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left (h3.trans ?_) hCk
      exact mul_le_mul_of_nonneg_left (add_le_add h4 h5) h2k
    calc |annulusCondCentred G s β M R ψ 0 U - annulusCondCentred G s β M R ψ' 0 U| ^ k
        ≤ (2 * ε + C * (1 / (R : ℝ) * ∑ j : Fin R, P j U + w)) ^ k := h1
      _ ≤ 2 ^ k * ((2 * ε) ^ k + (C * (1 / (R : ℝ) * ∑ j : Fin R, P j U + w)) ^ k) := h2
      _ ≤ 2 ^ k * ((2 * ε) ^ k +
            C ^ k * (2 ^ k * (1 / (R : ℝ) * ∑ j : Fin R, P j U + w))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl h6) h2k
      _ = ((4 * ε) ^ k + (4 * C) ^ k * w) +
            ((4 * C) ^ k * (1 / (R : ℝ))) * ∑ j : Fin R, P j U := by
          rw [e4, e5]
          ring
  -- continuity of the two sides
  have hψ0c : Continuous (ψ 0) := by
    rw [hψ]
    exact hΦ
  have hψ'0c : Continuous (ψ' 0) := by
    rw [hψ']
    exact hΦ'
  have hXc : Continuous (fun U : Link4D (cube4 M) → G ↦ annulusCondCentred G s β M R ψ 0 U) := by
    unfold annulusCondCentred
    exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      ((continuous_ballCondExpect G hs β M (R + j.1) 0 hψ0c).2).sub continuous_const)
  have hX'c : Continuous
      (fun U : Link4D (cube4 M) → G ↦ annulusCondCentred G s β M R ψ' 0 U) := by
    unfold annulusCondCentred
    exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      ((continuous_ballCondExpect G hs β M (R + j.1) 0 hψ'0c).2).sub continuous_const)
  have hFc : Continuous (fun U : Link4D (cube4 M) → G ↦
      |annulusCondCentred G s β M R ψ 0 U - annulusCondCentred G s β M R ψ' 0 U| ^ k) :=
    ((hXc.sub hX'c).abs).pow k
  have hF'c : Continuous (fun U : Link4D (cube4 M) → G ↦
      ((4 * ε) ^ k + (4 * C) ^ k * w) +
        ((4 * C) ^ k * (1 / (R : ℝ))) * ∑ j : Fin R, P j U) :=
    continuous_const.add (continuous_const.mul hsumc)
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hFc hF'c hpt
  have a1 : ymExpect4D G s β (cube4 M) (fun U : Link4D (cube4 M) → G ↦
        ((4 * ε) ^ k + (4 * C) ^ k * w) +
          ((4 * C) ^ k * (1 / (R : ℝ))) * ∑ j : Fin R, P j U) =
      ymExpect4D G s β (cube4 M)
          (fun _ : Link4D (cube4 M) → G ↦ (4 * ε) ^ k + (4 * C) ^ k * w) +
        ymExpect4D G s β (cube4 M) (fun U : Link4D (cube4 M) → G ↦
          ((4 * C) ^ k * (1 / (R : ℝ))) * ∑ j : Fin R, P j U) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M)
      continuous_const (continuous_const.mul hsumc)
  have a2 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M)
    ((4 * ε) ^ k + (4 * C) ^ k * w)
  have a3 : ymExpect4D G s β (cube4 M) (fun U : Link4D (cube4 M) → G ↦
        ((4 * C) ^ k * (1 / (R : ℝ))) * ∑ j : Fin R, P j U) =
      ((4 * C) ^ k * (1 / (R : ℝ))) *
        ymExpect4D G s β (cube4 M) (fun U : Link4D (cube4 M) → G ↦ ∑ j : Fin R, P j U) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)
      ((4 * C) ^ k * (1 / (R : ℝ))) (fun U ↦ ∑ j : Fin R, P j U)
  have a4 : ymExpect4D G s β (cube4 M)
        (fun U : Link4D (cube4 M) → G ↦ ∑ j : Fin R, P j U) =
      ∑ j : Fin R, ymExpect4D G s β (cube4 M) (P j) :=
    Aperanton.Peristrophe.ymExpect4D_sum (G := G) (N := cube4 M) hs β
      (Finset.univ : Finset (Fin R)) P (fun j _ ↦ hPc j)
  have a5 : ∑ j : Fin R, ymExpect4D G s β (cube4 M) (P j) = (R : ℝ) * w := by
    rw [Finset.sum_congr rfl fun j _ ↦ hEP j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [a1, a2, a3, a4, a5] at hmono
  refine hmono.trans_eq ?_
  linear_combination ((4 * C) ^ k * w) * hR1

/-! ## Section 4. A chain of fields -/

/-- **(4) `continuous_annulusCondCentred_zero`.** The annulus mean at the origin is a
    continuous function of the configuration when the value of the field at the origin is. -/
theorem continuous_annulusCondCentred_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} (R : ℕ) [NeZero M]
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0)) :
    Continuous (fun U : Link4D (cube4 M) → G ↦ annulusCondCentred G s β M R ψ 0 U) := by
  unfold annulusCondCentred
  exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    ((continuous_ballCondExpect G hs β M (R + j.1) 0 hψ).2).sub continuous_const)

/-- **(5) `ymExpect4D_abs_annulusCondCentred_chain_pow_le`.** THE CHAIN. For site fields
    `ψ 0, …, ψ n` with continuous values at the origin, continuous functions `b i` with values
    in `[0, 1]`, constants `ε i, C i ≥ 0` with the comparison of the ball means of
    `ψ i 0`, `ψ (i + 1) 0` at the radii `R + j`, `j < R`, for every `i < n`, and weights
    `θ i > 0`, `i < n`, of sum one: for `R ≥ 1` and `k ≥ 1` the `k`-th moment of the
    difference of the annulus means of `ψ 0` and `ψ n` is at most
    `Σ_{i < n} θ i ((4 ε i / θ i) ^ k + 2 (4 C i / θ i) ^ k E (b i))`. -/
theorem ymExpect4D_abs_annulusCondCentred_chain_pow_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (n : ℕ)
    (ψ : ℕ → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψc : ∀ i, i ≤ n → Continuous (ψ i 0))
    (b : ℕ → (Link4D (cube4 M) → G) → ℝ) (hbc : ∀ i, i < n → Continuous (b i))
    (hb01 : ∀ i, i < n → ∀ U, 0 ≤ b i U ∧ b i U ≤ 1)
    (ε C θ : ℕ → ℝ) (hε : ∀ i, i < n → 0 ≤ ε i) (hC : ∀ i, i < n → 0 ≤ C i)
    (hθ : ∀ i, i < n → 0 < θ i) (hθsum : ∑ i ∈ Finset.range n, θ i = 1)
    (hcmp : ∀ i, i < n → ∀ (j : Fin R) (W : Link4D (cube4 M) → G),
      |ballCondExpect G s β M (R + j.1) 0 (ψ i 0) W -
          ballCondExpect G s β M (R + j.1) 0 (ψ (i + 1) 0) W| ≤
        ε i + C i * ballCondExpect G s β M (R + j.1) 0 (b i) W)
    {k : ℕ} (hk : 1 ≤ k) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ |annulusCondCentred G s β M R (ψ 0) 0 U -
          annulusCondCentred G s β M R (ψ n) 0 U| ^ k) ≤
      ∑ i ∈ Finset.range n, θ i * ((4 * ε i / θ i) ^ k +
        2 * (4 * C i / θ i) ^ k * ymExpect4D G s β (cube4 M) (b i)) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ → (Link4D (cube4 M) → G) → ℝ,
      X = fun i U ↦ annulusCondCentred G s β M R (ψ i) 0 U := ⟨_, rfl⟩
  have hXe : ∀ i U, X i U = annulusCondCentred G s β M R (ψ i) 0 U := fun i U ↦ by rw [hX]
  have hXc : ∀ i, i ≤ n → Continuous (X i) := fun i hi ↦ by
    have h := continuous_annulusCondCentred_zero G hs β R (hψc i hi)
    have e : X i = fun U ↦ annulusCondCentred G s β M R (ψ i) 0 U := funext (hXe i)
    rw [e]
    exact h
  -- one pair
  have hpair : ∀ i, i < n →
      ymExpect4D G s β (cube4 M) (fun U ↦ |X i U - X (i + 1) U| ^ k) ≤
        (4 * ε i) ^ k + 2 * (4 * C i) ^ k * ymExpect4D G s β (cube4 M) (b i) := by
    intro i hi
    have h := ymExpect4D_abs_annulusCondCentred_sub_pow_le_of_ballCondExpect G hs β hR
      (hψc i hi.le) (hψc (i + 1) (Nat.succ_le_of_lt hi)) (hbc i hi) (hb01 i hi) (hε i hi) (hC i hi)
      (ψ := ψ i) (ψ' := ψ (i + 1)) rfl rfl (hcmp i hi) hk
    simp only [hXe]
    exact h
  -- the bound at every configuration
  have hpt : ∀ U : Link4D (cube4 M) → G,
      |X 0 U - X n U| ^ k ≤
        ∑ i ∈ Finset.range n, θ i * (|X i U - X (i + 1) U| / θ i) ^ k := by
    intro U
    have htel : X 0 U - X n U = ∑ i ∈ Finset.range n, (X i U - X (i + 1) U) :=
      (Finset.sum_range_sub' (fun i ↦ X i U) n).symm
    have h1 : |X 0 U - X n U| ≤ ∑ i ∈ Finset.range n, |X i U - X (i + 1) U| := by
      rw [htel]
      exact Finset.abs_sum_le_sum_abs _ _
    have e2 : ∑ i ∈ Finset.range n, |X i U - X (i + 1) U| =
        ∑ i ∈ Finset.range n, θ i * (|X i U - X (i + 1) U| / θ i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : θ i ≠ 0 := (hθ i (Finset.mem_range.mp hi)).ne'
      field_simp
    rw [e2] at h1
    have h3 := Real.pow_arith_mean_le_arith_mean_pow (Finset.range n) θ
      (fun i ↦ |X i U - X (i + 1) U| / θ i)
      (fun i hi ↦ (hθ i (Finset.mem_range.mp hi)).le) hθsum
      (fun i hi ↦ div_nonneg (abs_nonneg _) (hθ i (Finset.mem_range.mp hi)).le) k
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 k).trans h3
  -- continuity
  obtain ⟨T, hT⟩ : ∃ T : ℕ → (Link4D (cube4 M) → G) → ℝ,
      T = fun i U ↦ θ i * (|X i U - X (i + 1) U| / θ i) ^ k := ⟨_, rfl⟩
  have hTe : ∀ i U, T i U = θ i * (|X i U - X (i + 1) U| / θ i) ^ k :=
    fun i U ↦ by rw [hT]
  have hTc : ∀ i ∈ Finset.range n, Continuous (T i) := fun i hi ↦ by
    have hin := Finset.mem_range.mp hi
    have e : T i = fun U ↦ θ i * (|X i U - X (i + 1) U| / θ i) ^ k := funext (hTe i)
    rw [e]
    exact continuous_const.mul
      (((((hXc i hin.le).sub (hXc (i + 1) (Nat.succ_le_of_lt hin))).abs).div_const
        (θ i)).pow k)
  have hsumT : ∀ U : Link4D (cube4 M) → G,
      ∑ i ∈ Finset.range n, θ i * (|X i U - X (i + 1) U| / θ i) ^ k =
        ∑ i ∈ Finset.range n, T i U := fun U ↦
    Finset.sum_congr rfl fun i _ ↦ (hTe i U).symm
  have hLc : Continuous (fun U : Link4D (cube4 M) → G ↦ |X 0 U - X n U| ^ k) :=
    (((hXc 0 (Nat.zero_le n)).sub (hXc n le_rfl)).abs).pow k
  have hRc : Continuous (fun U : Link4D (cube4 M) → G ↦ ∑ i ∈ Finset.range n, T i U) :=
    continuous_finsetSum _ hTc
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hLc hRc
    (fun U ↦ (hpt U).trans_eq (hsumT U))
  have hsumE : ymExpect4D G s β (cube4 M)
        (fun U : Link4D (cube4 M) → G ↦ ∑ i ∈ Finset.range n, T i U) =
      ∑ i ∈ Finset.range n, ymExpect4D G s β (cube4 M) (T i) :=
    Aperanton.Peristrophe.ymExpect4D_sum (G := G) (N := cube4 M) hs β
      (Finset.range n) T hTc
  have hterm : ∀ i ∈ Finset.range n,
      ymExpect4D G s β (cube4 M) (T i) ≤
        θ i * ((4 * ε i / θ i) ^ k +
          2 * (4 * C i / θ i) ^ k * ymExpect4D G s β (cube4 M) (b i)) := by
    intro i hi
    have hin := Finset.mem_range.mp hi
    have hpos := hθ i hin
    have hθk : 0 < θ i ^ k := pow_pos hpos k
    have e : T i = fun U ↦ (θ i / θ i ^ k) * |X i U - X (i + 1) U| ^ k := by
      funext U
      rw [hTe i U, div_pow]
      ring
    have hE : ymExpect4D G s β (cube4 M) (T i) =
        (θ i / θ i ^ k) *
          ymExpect4D G s β (cube4 M) (fun U ↦ |X i U - X (i + 1) U| ^ k) := by
      rw [e]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)
        (θ i / θ i ^ k) (fun U ↦ |X i U - X (i + 1) U| ^ k)
    rw [hE]
    have hcoef : 0 ≤ θ i / θ i ^ k := (div_pos hpos hθk).le
    refine (mul_le_mul_of_nonneg_left (hpair i hin) hcoef).trans_eq ?_
    rw [div_pow, div_pow]
    ring
  rw [hsumE] at hmono
  have e0 : (fun U : Link4D (cube4 M) → G ↦ |annulusCondCentred G s β M R (ψ 0) 0 U -
        annulusCondCentred G s β M R (ψ n) 0 U| ^ k) =
      fun U ↦ |X 0 U - X n U| ^ k := by
    funext U
    rw [hXe 0 U, hXe n U]
  rw [e0]
  exact hmono.trans (Finset.sum_le_sum hterm)

end

end Aperanton.MomentsOfTheDifferenceOfTwoAnnulusMeansFromAComparisonOfTheirBallMeans4D
