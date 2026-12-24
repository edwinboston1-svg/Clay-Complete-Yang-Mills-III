/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BallMeansOfTwoIntegralsOverABlockFieldComparedAtEveryValueOfThatField4D
import Aperanton.MomentsOfTheDifferenceOfTwoAnnulusMeansFromAComparisonOfTheirBallMeans4D

/-!
# The mean over the ball and the first block field given the second block field, and the ball means

Namespace
`Aperanton.MeanOverTheBallAndTheFirstBlockFieldGivenTheSecondBlockFieldAndTheBallMeans4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Three lattices: the fine lattice `Nf` (a torus `cube4 M` in the statements on ball means), the
lattice `N₁` of the first block field and the lattice `N₂` of the second block field; the
stapled block kernels `stapledBlockKer` from `Nf` to `N₁` at the sharpness `a₁` and from `N₁`
to `N₂` at the sharpness `a₂`; Wilson's weight at the coupling `β`; the kernel mean
`kernelMean` of root 2357, the ball mean `ballCondExpect` and the centred annulus mean
`annulusCondCentred`.

## What it proves

1. `twoStepNum f U V₂`: the integral over the first block field `V₁` of the kernel from `U`
   to `V₁` times the kernel from `V₁` to `V₂` times `f V₁`; `continuous_twoStepNum`: for a
   bounded measurable `f` it is jointly continuous in `(U, V₂)`; `twoStepNum_one_pos`: at
   `f = 1` it is positive.
2. `integral_mul_twoStepNum`: for bounded measurable `f` of `V₁` and `g` of `V₂`:
   `∫ g V₂ twoStepNum f U V₂ dV₂ = ∫ ker₁ U V₁ (f V₁ ∫ ker₂ V₁ V₂ g V₂ dV₂) dV₁`;
   `integral_twoStepNum_eq_kernelMean`, `integral_twoStepNum_one`,
   `integral_mul_twoStepNum_one_eq`: the integral over `V₂` of `twoStepNum f` is the kernel
   mean of `f`, of `twoStepNum 1` is `1`, and of `g` times `twoStepNum 1` is the kernel mean
   of the kernel mean of `g`.
3. `twoStepSetCondExpect S f V₂ W`: THE MEAN OVER THE LINKS OF `S` AND THE FIRST BLOCK FIELD,
   GIVEN THE SECOND BLOCK FIELD AND THE FINE OUTSIDE: the integral over the links of `S` of
   Wilson's weight times `twoStepNum f`, over the same with `f = 1`;
   `twoStepSetDen_pos`: the denominator is positive.
4. `abs_ballCondExpect_kernelMean_sub_twoStep_le`: THE BALL MEANS AT THE SECOND LEVEL: if at
   EVERY second block field `V₂` and every fine outside the mean of `m₁` over the links of
   the ball and the first block field is within `ε + C 1_Bad V₂` of `m₂ V₂`, then at every
   configuration the ball means of the kernel mean of `m₁` and of the kernel mean of the
   kernel mean of `m₂` differ by at most `ε + C` times the ball mean of the kernel mean of
   the kernel weight of `Bad`.
5. `kernelMean_mem_Icc`: the kernel mean of a measurable function with values in `[0, 1]` has
   its values in `[0, 1]`.
6. `ymExpect4D_abs_annulusCondCentred_twoStep_pow_le`: THE MOMENTS AT THE SECOND LEVEL: under
   the hypothesis of 4 at the radii `R + j`, `j < R`, for `R ≥ 1` and `k ≥ 1`:
   `E |annulus mean of ψ - annulus mean of ψ'| ^ k ≤ (4 ε) ^ k + 2 (4 C) ^ k E b`, where
   `ψ 0` is the kernel mean of `m₁`, `ψ' 0` the kernel mean of the kernel mean of `m₂` and `b`
   the kernel mean of the kernel weight of `Bad`.

## The row

Root 2372 is the top step: the annulus mean of a field against that of the kernel mean of a
function of the first block field, from the one-rung means at every coarse field. Here is the
step below it. The field is the kernel mean of a function `m₁` of the first block field (the
reference field of the set 1223wz), and it is compared with the kernel mean, through two block
steps, of a function `m₂` of the second block field. The hypothesis is one bound of
`twoStepSetCondExpect` at every second block field and every fine outside: the object the
shield of the second level has to control. The first block field is integrated whole; the fine
field is integrated in the ball.

## The constant at the values its hypotheses force

No new constant: the bound is `(4 ε) ^ k + 2 (4 C) ^ k E b` with the `ε`, `C` of the
hypothesis, as in root 2372.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594) in the form of the moment bounds of root 2371: the hypothesis of the set 1223xa, the
moments of the annulus mean of the reference field of the first block step. What it takes
after this module: the bound of `twoStepSetCondExpect` at the coarse fields with enough smooth
screens (the shield of the second level, on the joint midpoint inequality of roots 2358 and
2368), and the moments of the annulus mean of the kernel mean of the kernel mean of `m₂`.

## The controls

With `a₂` and `m₂` such that the second kernel is not read (`m₁ = 1`, `m₂ = 1`, `Bad` empty)
the hypothesis holds with `ε = 0`, `C = 0` and both ball means are `1`. The denominator of
`twoStepSetCondExpect` is positive, so the hypothesis is a bound of a mean, not of a quotient
with a vanishing divisor.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous `s`, every sharpness pair and
coupling, every three lattices; `m₁`, `m₂` bounded and measurable, `Bad` measurable; `R ≥ 1`,
`k ≥ 1` in 6.
-/

set_option autoImplicit false

namespace Aperanton.MeanOverTheBallAndTheFirstBlockFieldGivenTheSecondBlockFieldAndTheBallMeans4D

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
open Aperanton.BallMeansOfTwoIntegralsOverABlockFieldComparedAtEveryValueOfThatField4D
open Aperanton.MomentsOfTheDifferenceOfTwoAnnulusMeansFromAComparisonOfTheirBallMeans4D

/-! ## Section 1. The kernel through two block steps -/

/-- **(1) `twoStepNum`.** The integral over the first block field `V₁` of the kernel from the
    fine field `U` to `V₁` times the kernel from `V₁` to the second block field `V₂` times
    `f V₁`. -/
def twoStepNum (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    (s : G → ℝ) (a₁ a₂ : ℝ) (f : (Link4D N₁ → G) → ℝ)
    (U : Link4D Nf → G) (V₂ : Link4D N₂ → G) : ℝ :=
  ∫ V₁ : Link4D N₁ → G,
    stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V₁ *
      (stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V₁ V₂ * f V₁) ∂(linkHaar4D G N₁)

/-- A positive continuous function on a compact space has a positive integral against a
    probability measure. -/
theorem integral_pos_of_continuous_of_pos {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have hmono : (∫ _x : X, f x₀ ∂μ) ≤ ∫ x, f x ∂μ :=
    integral_mono (integrable_const _)
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x ↦ isMinOn_iff.mp hx₀ x (Set.mem_univ x))
  have h1 : (∫ _x : X, f x₀ ∂μ) = f x₀ := by simp
  rw [h1] at hmono
  exact (hpos x₀).trans_le hmono

/-- **(1) `continuous_twoStepNum`.** For a bounded measurable `f`, `twoStepNum f` is jointly
    continuous in the fine field and the second block field. -/
theorem continuous_twoStepNum
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {s : G → ℝ} (hs : Continuous s) (a₁ a₂ : ℝ)
    {f : (Link4D N₁ → G) → ℝ} (hf : Measurable f) {Bf : ℝ} (hfb : ∀ V, |f V| ≤ Bf) :
    Continuous (Function.uncurry
      (twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ f)) := by
  have hprob : IsProbabilityMeasure (linkHaar4D G N₁) := linkHaar4D_isProbabilityMeasure G N₁
  have hk1 := continuous_stapledBlockKer G (Nf := Nf) (Nc := N₁) hs a₁
  have hk2 := continuous_stapledBlockKer G (Nf := N₁) (Nc := N₂) hs a₂
  obtain ⟨C1, hC1⟩ := isCompact_univ.exists_bound_of_continuousOn hk1.continuousOn
  obtain ⟨C2, hC2⟩ := isCompact_univ.exists_bound_of_continuousOn hk2.continuousOn
  have hb1 : ∀ (U : Link4D Nf → G) (V : Link4D N₁ → G),
      |stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V| ≤ C1 := fun U V ↦ by
    have h1 := hC1 (U, V) (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact h1
  have hb2 : ∀ (V : Link4D N₁ → G) (V' : Link4D N₂ → G),
      |stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V V'| ≤ C2 := fun V V' ↦ by
    have h1 := hC2 (V, V') (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact h1
  have hC10 : 0 ≤ C1 := (abs_nonneg _).trans (hb1 (fun _ ↦ 1) (fun _ ↦ 1))
  have hC20 : 0 ≤ C2 := (abs_nonneg _).trans (hb2 (fun _ ↦ 1) (fun _ ↦ 1))
  change Continuous fun p : (Link4D Nf → G) × (Link4D N₂ → G) ↦
    ∫ V₁ : Link4D N₁ → G,
      stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ p.1 V₁ *
        (stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V₁ p.2 * f V₁) ∂(linkHaar4D G N₁)
  refine continuous_of_dominated (bound := fun _ ↦ C1 * (C2 * Bf)) (fun p ↦ ?_) (fun p ↦ ?_)
    (integrable_const _) (Eventually.of_forall fun V₁ ↦ ?_)
  · exact (((hk1.comp (continuous_const.prodMk continuous_id)).measurable).mul
      (((hk2.comp (continuous_id.prodMk continuous_const)).measurable).mul
        hf)).aestronglyMeasurable
  · refine Eventually.of_forall fun V₁ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hb1 p.1 V₁)
      (mul_le_mul (hb2 V₁ p.2) (hfb V₁) (abs_nonneg _) hC20)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC10
  · exact ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := N₁) hs a₁ V₁).comp
      continuous_fst).mul
        (((hk2.comp (continuous_const.prodMk continuous_id)).comp continuous_snd).mul
          continuous_const)

/-- **(1) `twoStepNum_one_pos`.** At `f = 1` the kernel through two block steps is
    positive. -/
theorem twoStepNum_one_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {s : G → ℝ} (hs : Continuous s) (a₁ a₂ : ℝ)
    (U : Link4D Nf → G) (V₂ : Link4D N₂ → G) :
    0 < twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ (fun _ ↦ (1 : ℝ)) U V₂ := by
  have hprob : IsProbabilityMeasure (linkHaar4D G N₁) := linkHaar4D_isProbabilityMeasure G N₁
  have hk1 := continuous_stapledBlockKer G (Nf := Nf) (Nc := N₁) hs a₁
  have hk2 := continuous_stapledBlockKer G (Nf := N₁) (Nc := N₂) hs a₂
  have hc : Continuous fun V₁ : Link4D N₁ → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V₁ *
        (stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V₁ V₂ * 1) :=
    (hk1.comp (continuous_const.prodMk continuous_id)).mul
      ((hk2.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  exact integral_pos_of_continuous_of_pos (linkHaar4D G N₁) hc fun V₁ ↦
    mul_pos (stapledBlockKer_pos G hs a₁ U V₁)
      (mul_pos (stapledBlockKer_pos G hs a₂ V₁ V₂) one_pos)

/-! ## Section 2. The integrals over the second block field -/

/-- **(2) `integral_mul_twoStepNum`.** For bounded measurable `f` of the first block field and
    `g` of the second: the integral over `V₂` of `g V₂ twoStepNum f U V₂` is the integral over
    `V₁` of the first kernel times `f V₁` times the integral over `V₂` of the second kernel
    times `g V₂`. -/
theorem integral_mul_twoStepNum
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {s : G → ℝ} (hs : Continuous s) (a₁ a₂ : ℝ)
    {f : (Link4D N₁ → G) → ℝ} (hf : Measurable f) {Bf : ℝ} (hfb : ∀ V, |f V| ≤ Bf)
    {g : (Link4D N₂ → G) → ℝ} (hg : Measurable g) {Bg : ℝ} (hgb : ∀ V, |g V| ≤ Bg)
    (U : Link4D Nf → G) :
    ∫ V₂ : Link4D N₂ → G,
        g V₂ * twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ f U V₂
        ∂(linkHaar4D G N₂) =
      ∫ V₁ : Link4D N₁ → G,
        stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V₁ *
          (f V₁ * ∫ V₂ : Link4D N₂ → G,
            stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V₁ V₂ * g V₂ ∂(linkHaar4D G N₂))
        ∂(linkHaar4D G N₁) := by
  have hp1 : IsProbabilityMeasure (linkHaar4D G N₁) := linkHaar4D_isProbabilityMeasure G N₁
  have hp2 : IsProbabilityMeasure (linkHaar4D G N₂) := linkHaar4D_isProbabilityMeasure G N₂
  have hk1 := continuous_stapledBlockKer G (Nf := Nf) (Nc := N₁) hs a₁
  have hk2 := continuous_stapledBlockKer G (Nf := N₁) (Nc := N₂) hs a₂
  obtain ⟨C1, hC1⟩ := isCompact_univ.exists_bound_of_continuousOn hk1.continuousOn
  obtain ⟨C2, hC2⟩ := isCompact_univ.exists_bound_of_continuousOn hk2.continuousOn
  have hb1 : ∀ V : Link4D N₁ → G,
      |stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V| ≤ C1 := fun V ↦ by
    have h1 := hC1 (U, V) (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact h1
  have hb2 : ∀ (V : Link4D N₁ → G) (V' : Link4D N₂ → G),
      |stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V V'| ≤ C2 := fun V V' ↦ by
    have h1 := hC2 (V, V') (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact h1
  have hC10 : 0 ≤ C1 := (abs_nonneg _).trans (hb1 (fun _ ↦ 1))
  have hC20 : 0 ≤ C2 := (abs_nonneg _).trans (hb2 (fun _ ↦ 1) (fun _ ↦ 1))
  have hk1m : Measurable fun q : (Link4D N₂ → G) × (Link4D N₁ → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U q.2 :=
    ((hk1.comp (continuous_const.prodMk continuous_id)).comp continuous_snd).measurable
  have hk2m : Measurable fun q : (Link4D N₂ → G) × (Link4D N₁ → G) ↦
      stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ q.2 q.1 :=
    (hk2.comp (continuous_snd.prodMk continuous_fst)).measurable
  have hmeas : Measurable fun q : (Link4D N₂ → G) × (Link4D N₁ → G) ↦
      g q.1 * (stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U q.2 *
        (stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ q.2 q.1 * f q.2)) :=
    (hg.comp measurable_fst).mul (hk1m.mul (hk2m.mul (hf.comp measurable_snd)))
  have hI : Integrable (Function.uncurry fun (V₂ : Link4D N₂ → G) (V₁ : Link4D N₁ → G) ↦
        g V₂ * (stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V₁ *
          (stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V₁ V₂ * f V₁)))
      ((linkHaar4D G N₂).prod (linkHaar4D G N₁)) := by
    refine Integrable.mono' (integrable_const (|Bg| * (C1 * (C2 * |Bf|))))
      hmeas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    change |g q.1 * (stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U q.2 *
        (stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ q.2 q.1 * f q.2))| ≤
      |Bg| * (C1 * (C2 * |Bf|))
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul ((hgb q.1).trans (le_abs_self Bg))
      (mul_le_mul (hb1 q.2)
        (mul_le_mul (hb2 q.2 q.1) ((hfb q.2).trans (le_abs_self Bf)) (abs_nonneg _) hC20)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC10)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (abs_nonneg Bg)
  have hL : ∀ V₂ : Link4D N₂ → G,
      g V₂ * twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ f U V₂ =
        ∫ V₁ : Link4D N₁ → G,
          g V₂ * (stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V₁ *
            (stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V₁ V₂ * f V₁))
          ∂(linkHaar4D G N₁) := fun V₂ ↦ by
    unfold twoStepNum
    exact (integral_const_mul _ _).symm
  have hR : ∀ V₁ : Link4D N₁ → G,
      ∫ V₂ : Link4D N₂ → G,
          g V₂ * (stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V₁ *
            (stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V₁ V₂ * f V₁))
          ∂(linkHaar4D G N₂) =
        stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V₁ *
          (f V₁ * ∫ V₂ : Link4D N₂ → G,
            stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V₁ V₂ * g V₂ ∂(linkHaar4D G N₂)) :=
    fun V₁ ↦ by
      have e : (fun V₂ : Link4D N₂ → G ↦
          g V₂ * (stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V₁ *
            (stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V₁ V₂ * f V₁))) =
          fun V₂ ↦ (stapledBlockKer G (Nf := Nf) (Nc := N₁) s a₁ U V₁ * f V₁) *
            (stapledBlockKer G (Nf := N₁) (Nc := N₂) s a₂ V₁ V₂ * g V₂) :=
        funext fun V₂ ↦ by ring
      rw [e, integral_const_mul, mul_assoc]
  exact (integral_congr_ae (Eventually.of_forall hL)).trans
    ((integral_integral_swap hI).trans (integral_congr_ae (Eventually.of_forall hR)))

/-- **(2) `integral_twoStepNum_eq_kernelMean`.** The integral over the second block field of
    `twoStepNum f` is the kernel mean of `f`. -/
theorem integral_twoStepNum_eq_kernelMean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {s : G → ℝ} (hs : Continuous s) (a₁ a₂ : ℝ)
    {f : (Link4D N₁ → G) → ℝ} (hf : Measurable f) {Bf : ℝ} (hfb : ∀ V, |f V| ≤ Bf)
    (U : Link4D Nf → G) :
    ∫ V₂ : Link4D N₂ → G,
        twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ f U V₂ ∂(linkHaar4D G N₂) =
      kernelMean G (Nf := Nf) (Nc := N₁) s a₁ f U := by
  have h := integral_mul_twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) hs a₁ a₂ hf hfb
    (measurable_const : Measurable fun _ : Link4D N₂ → G ↦ (1 : ℝ))
    (fun _ ↦ by norm_num : ∀ _ : Link4D N₂ → G, |(1 : ℝ)| ≤ 1) U
  simp only [one_mul, mul_one, integral_stapledBlockKer G hs a₂] at h
  exact h

/-- **(2) `integral_twoStepNum_one`.** The kernel through two block steps integrates to one
    over the second block field. -/
theorem integral_twoStepNum_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {s : G → ℝ} (hs : Continuous s) (a₁ a₂ : ℝ) (U : Link4D Nf → G) :
    ∫ V₂ : Link4D N₂ → G,
        twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ (fun _ ↦ (1 : ℝ)) U V₂
        ∂(linkHaar4D G N₂) = 1 := by
  have h := integral_twoStepNum_eq_kernelMean G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) hs a₁ a₂
    (measurable_const : Measurable fun _ : Link4D N₁ → G ↦ (1 : ℝ))
    (fun _ ↦ by norm_num : ∀ _ : Link4D N₁ → G, |(1 : ℝ)| ≤ 1) U
  rw [h]
  unfold kernelMean
  simp only [mul_one, integral_stapledBlockKer G hs a₁]

/-- **(2) `integral_mul_twoStepNum_one_eq`.** For a bounded measurable `g` of the second block
    field: the integral over `V₂` of `g V₂` times the kernel through two block steps is the
    kernel mean of the kernel mean of `g`. -/
theorem integral_mul_twoStepNum_one_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {s : G → ℝ} (hs : Continuous s) (a₁ a₂ : ℝ)
    {g : (Link4D N₂ → G) → ℝ} (hg : Measurable g) {Bg : ℝ} (hgb : ∀ V, |g V| ≤ Bg)
    (U : Link4D Nf → G) :
    ∫ V₂ : Link4D N₂ → G,
        g V₂ * twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ (fun _ ↦ (1 : ℝ)) U V₂
        ∂(linkHaar4D G N₂) =
      kernelMean G (Nf := Nf) (Nc := N₁) s a₁
        (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ g) U := by
  have h := integral_mul_twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) hs a₁ a₂
    (measurable_const : Measurable fun _ : Link4D N₁ → G ↦ (1 : ℝ))
    (fun _ ↦ by norm_num : ∀ _ : Link4D N₁ → G, |(1 : ℝ)| ≤ 1) hg hgb U
  simp only [one_mul] at h
  exact h

/-! ## Section 3. The mean over the links of a set and the first block field -/

/-- **(3) `twoStepSetCondExpect`.** THE MEAN OVER THE LINKS OF `S` AND THE FIRST BLOCK FIELD,
    GIVEN THE SECOND BLOCK FIELD `V₂` AND THE FINE OUTSIDE `W`, of a function `f` of the first
    block field. -/
def twoStepSetCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    (s : G → ℝ) (a₁ a₂ β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (f : (Link4D N₁ → G) → ℝ) (V₂ : Link4D N₂ → G) (W : Link4D Nf → G) : ℝ :=
  (∫ u : Subtype S → G,
      wilsonBoltzmann4D s β (patchLinks S u W) *
        twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ f (patchLinks S u W) V₂
      ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) /
    (∫ u : Subtype S → G,
      wilsonBoltzmann4D s β (patchLinks S u W) *
        twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ (fun _ ↦ (1 : ℝ))
          (patchLinks S u W) V₂
      ∂(Measure.pi fun _ : Subtype S ↦ probHaar G))

/-- **(3) `twoStepSetDen_pos`.** The denominator of `twoStepSetCondExpect` is positive. -/
theorem twoStepSetDen_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {s : G → ℝ} (hs : Continuous s) (a₁ a₂ β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (V₂ : Link4D N₂ → G) (W : Link4D Nf → G) :
    0 < ∫ u : Subtype S → G,
      wilsonBoltzmann4D s β (patchLinks S u W) *
        twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ (fun _ ↦ (1 : ℝ))
          (patchLinks S u W) V₂
      ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := by
  have hp : Continuous fun u : Subtype S → G ↦ patchLinks S u W := continuous_patch_of_set S W
  have hK := continuous_twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) hs a₁ a₂
    (measurable_const : Measurable fun _ : Link4D N₁ → G ↦ (1 : ℝ))
    (fun _ ↦ by norm_num : ∀ _ : Link4D N₁ → G, |(1 : ℝ)| ≤ 1)
  have hc : Continuous fun u : Subtype S → G ↦
      wilsonBoltzmann4D s β (patchLinks S u W) *
        twoStepNum G (Nf := Nf) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ (fun _ ↦ (1 : ℝ))
          (patchLinks S u W) V₂ :=
    ((continuous_wilsonBoltzmann4D G hs β).comp hp).mul
      (hK.comp (hp.prodMk continuous_const))
  exact integral_pos_of_continuous_of_pos _ hc fun u ↦
    mul_pos (wilsonBoltzmann4D_pos s β _) (twoStepNum_one_pos G hs a₁ a₂ _ V₂)

/-- A bound of a quotient with a positive divisor is a bound of the dividend. -/
theorem abs_sub_mul_le_of_abs_div_sub_le {A D m e : ℝ} (hD : 0 < D)
    (h : |A / D - m| ≤ e) : |A - m * D| ≤ e * D := by
  have hD' : D ≠ 0 := hD.ne'
  have e1 : A - m * D = (A / D - m) * D := by
    rw [sub_mul, div_mul_cancel₀ A hD']
  rw [e1, abs_mul, abs_of_pos hD]
  exact mul_le_mul_of_nonneg_right h hD.le

/-! ## Section 4. The ball means at the second level -/

/-- **(4) `abs_ballCondExpect_kernelMean_sub_twoStep_le`.** THE BALL MEANS AT THE SECOND LEVEL.
    If at EVERY second block field `V₂` and every fine outside the mean of `m₁` over the links
    of the ball and the first block field is within `ε + C 1_Bad V₂` of `m₂ V₂`, then at every
    configuration the ball means of the kernel mean of `m₁` and of the kernel mean of the
    kernel mean of `m₂` differ by at most `ε + C` times the ball mean of the kernel mean of
    the kernel weight of `Bad`. -/
theorem abs_ballCondExpect_kernelMean_sub_twoStep_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a₁ a₂ β : ℝ) {M : ℕ} [NeZero M] (ρ : ℕ)
    (z : Site4D (cube4 M)) {N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {m₁ : (Link4D N₁ → G) → ℝ} (hm₁ : Measurable m₁) {B₁ : ℝ} (hm₁b : ∀ V, |m₁ V| ≤ B₁)
    {m₂ : (Link4D N₂ → G) → ℝ} (hm₂ : Measurable m₂) {B₂ : ℝ} (hm₂b : ∀ V, |m₂ V| ≤ B₂)
    {Bad : Set (Link4D N₂ → G)} (hBad : MeasurableSet Bad) {ε C : ℝ}
    (hdet : ∀ (V₂ : Link4D N₂ → G) (W : Link4D (cube4 M) → G),
      |twoStepSetCondExpect G (Nf := cube4 M) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ β
          (ballLinkPred M ρ z) m₁ V₂ W - m₂ V₂| ≤
        ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) V₂)
    (W : Link4D (cube4 M) → G) :
    |ballCondExpect G s β M ρ z (kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁ m₁) W -
        ballCondExpect G s β M ρ z
          (kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁
            (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ m₂)) W| ≤
      ε + C * ballCondExpect G s β M ρ z
        (kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁
          (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ (Bad.indicator fun _ ↦ (1 : ℝ)))) W := by
  have h1m : Measurable fun _ : Link4D N₁ → G ↦ (1 : ℝ) := measurable_const
  have h1b : ∀ _ : Link4D N₁ → G, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have hK := continuous_twoStepNum G (Nf := cube4 M) (N₁ := N₁) (N₂ := N₂) hs a₁ a₂ h1m h1b
  have hN := continuous_twoStepNum G (Nf := cube4 M) (N₁ := N₁) (N₂ := N₂) hs a₁ a₂ hm₁ hm₁b
  have hbm : Measurable (Bad.indicator fun _ : Link4D N₂ → G ↦ (1 : ℝ)) :=
    measurable_const.indicator hBad
  have hbb : ∀ y : Link4D N₂ → G, |Bad.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ Bad
    · rw [Set.indicator_of_mem hy]
      norm_num
    · rw [Set.indicator_of_notMem hy]
      norm_num
  have h := abs_ballCondExpect_kernel_sub_le_of_normalised G hs β ρ z hK hN
    (integral_twoStepNum_one G (Nf := cube4 M) (N₁ := N₁) (N₂ := N₂) hs a₁ a₂)
    hm₂ hm₂b hBad W
    (fun V₂ ↦ abs_sub_mul_le_of_abs_div_sub_le
      (twoStepSetDen_pos G (Nf := cube4 M) (N₁ := N₁) (N₂ := N₂) hs a₁ a₂ β
        (ballLinkPred M ρ z) V₂ W) (hdet V₂ W))
  have e1 : (fun U : Link4D (cube4 M) → G ↦
      ∫ V₂ : Link4D N₂ → G,
        twoStepNum G (Nf := cube4 M) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ m₁ U V₂
        ∂(linkHaar4D G N₂)) = kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁ m₁ :=
    funext fun U ↦ integral_twoStepNum_eq_kernelMean G hs a₁ a₂ hm₁ hm₁b U
  have e2 : (fun U : Link4D (cube4 M) → G ↦
      ∫ V₂ : Link4D N₂ → G,
        m₂ V₂ * twoStepNum G (Nf := cube4 M) (N₁ := N₁) (N₂ := N₂) s a₁ a₂
          (fun _ ↦ (1 : ℝ)) U V₂ ∂(linkHaar4D G N₂)) =
      kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁
        (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ m₂) :=
    funext fun U ↦ integral_mul_twoStepNum_one_eq G hs a₁ a₂ hm₂ hm₂b U
  have e3 : (fun U : Link4D (cube4 M) → G ↦
      ∫ V₂ : Link4D N₂ → G,
        Bad.indicator (fun _ ↦ (1 : ℝ)) V₂ *
          twoStepNum G (Nf := cube4 M) (N₁ := N₁) (N₂ := N₂) s a₁ a₂
            (fun _ ↦ (1 : ℝ)) U V₂ ∂(linkHaar4D G N₂)) =
      kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁
        (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ (Bad.indicator fun _ ↦ (1 : ℝ))) :=
    funext fun U ↦ integral_mul_twoStepNum_one_eq G hs a₁ a₂ hbm hbb U
  rw [e1, e2, e3] at h
  exact h

/-! ## Section 5. The moments at the second level -/

/-- **(5) `kernelMean_mem_Icc`.** The kernel mean of a measurable function with values in
    `[0, 1]` has its values in `[0, 1]`. -/
theorem kernelMean_mem_Icc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {f : (Link4D Nc → G) → ℝ} (hf : Measurable f) (hf01 : ∀ V, 0 ≤ f V ∧ f V ≤ 1)
    (U : Link4D Nf → G) :
    0 ≤ kernelMean G (Nf := Nf) (Nc := Nc) s a f U ∧
      kernelMean G (Nf := Nf) (Nc := Nc) s a f U ≤ 1 := by
  have hfb : ∀ V, |f V| ≤ 1 := fun V ↦ abs_le.mpr ⟨by linarith [(hf01 V).1], (hf01 V).2⟩
  have hi := integrable_stapledBlockKer_mul_of_bdd G hs a U hf hfb
  have hi1 := integrable_stapledBlockKer_mul_of_bdd G hs a U
    (measurable_const : Measurable fun _ : Link4D Nc → G ↦ (1 : ℝ))
    (fun _ ↦ by norm_num : ∀ _ : Link4D Nc → G, |(1 : ℝ)| ≤ 1)
  unfold kernelMean
  refine ⟨integral_nonneg fun V ↦
    mul_nonneg (stapledBlockKer_pos G hs a U V).le (hf01 V).1, ?_⟩
  have hle := integral_mono hi hi1 fun V ↦
    mul_le_mul_of_nonneg_left (hf01 V).2 (stapledBlockKer_pos G hs a U V).le
  simp only [mul_one, integral_stapledBlockKer G hs a U] at hle
  exact hle

/-- **(6) `ymExpect4D_abs_annulusCondCentred_twoStep_pow_le`.** THE MOMENTS AT THE SECOND
    LEVEL. If at the radii `R + j`, `j < R`, at EVERY second block field and every fine outside
    the mean of `m₁` over the links of the ball and the first block field is within
    `ε + C 1_Bad V₂` of `m₂ V₂`, then for `R ≥ 1` and `k ≥ 1` the `k`-th moment of the
    difference of the annulus means of a field with the value `kernelMean m₁` at the origin and
    of a field with the value `kernelMean (kernelMean m₂)` at the origin is at most
    `(4 ε) ^ k + 2 (4 C) ^ k E (kernelMean (kernelMean 1_Bad))`. -/
theorem ymExpect4D_abs_annulusCondCentred_twoStep_pow_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a₁ a₂ β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {m₁ : (Link4D N₁ → G) → ℝ} (hm₁ : Measurable m₁) {B₁ : ℝ} (hm₁b : ∀ V, |m₁ V| ≤ B₁)
    {m₂ : (Link4D N₂ → G) → ℝ} (hm₂ : Measurable m₂) {B₂ : ℝ} (hm₂b : ∀ V, |m₂ V| ≤ B₂)
    {Bad : Set (Link4D N₂ → G)} (hBad : MeasurableSet Bad) {ε C : ℝ} (hε : 0 ≤ ε)
    (hC : 0 ≤ C)
    {ψ ψ' : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ : ψ 0 = kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁ m₁)
    (hψ' : ψ' 0 = kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁
      (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ m₂))
    (hdet : ∀ (j : Fin R) (V₂ : Link4D N₂ → G) (W : Link4D (cube4 M) → G),
      |twoStepSetCondExpect G (Nf := cube4 M) (N₁ := N₁) (N₂ := N₂) s a₁ a₂ β
          (ballLinkPred M (R + j.1) 0) m₁ V₂ W - m₂ V₂| ≤
        ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) V₂)
    {k : ℕ} (hk : 1 ≤ k) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ |annulusCondCentred G s β M R ψ 0 U -
          annulusCondCentred G s β M R ψ' 0 U| ^ k) ≤
      (4 * ε) ^ k + 2 * (4 * C) ^ k * ymExpect4D G s β (cube4 M)
        (kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁
          (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ (Bad.indicator fun _ ↦ (1 : ℝ)))) := by
  have hΦ : Continuous (kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁ m₁) :=
    continuous_kernelMean G hs a₁ hm₁ hm₁b
  have hin2 : Continuous (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ m₂) :=
    continuous_kernelMean G hs a₂ hm₂ hm₂b
  obtain ⟨Cin, hCin⟩ := isCompact_univ.exists_bound_of_continuousOn hin2.continuousOn
  have hin2b : ∀ V : Link4D N₁ → G,
      |kernelMean G (Nf := N₁) (Nc := N₂) s a₂ m₂ V| ≤ Cin := fun V ↦ by
    have h1 := hCin V (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact h1
  have hΦ' : Continuous (kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁
      (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ m₂)) :=
    continuous_kernelMean G hs a₁ hin2.measurable hin2b
  have hinb : Continuous (kernelMean G (Nf := N₁) (Nc := N₂) s a₂
      (Bad.indicator fun _ ↦ (1 : ℝ))) := continuous_kernelMean_indicator G hs a₂ hBad
  have hinb01 : ∀ V : Link4D N₁ → G,
      0 ≤ kernelMean G (Nf := N₁) (Nc := N₂) s a₂ (Bad.indicator fun _ ↦ (1 : ℝ)) V ∧
        kernelMean G (Nf := N₁) (Nc := N₂) s a₂ (Bad.indicator fun _ ↦ (1 : ℝ)) V ≤ 1 :=
    fun V ↦ kernelMean_indicator_mem_Icc G hs a₂ hBad V
  have hinbb : ∀ V : Link4D N₁ → G,
      |kernelMean G (Nf := N₁) (Nc := N₂) s a₂ (Bad.indicator fun _ ↦ (1 : ℝ)) V| ≤ 1 :=
    fun V ↦ abs_le.mpr ⟨by linarith [(hinb01 V).1], (hinb01 V).2⟩
  have hbc : Continuous (kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁
      (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ (Bad.indicator fun _ ↦ (1 : ℝ)))) :=
    continuous_kernelMean G hs a₁ hinb.measurable hinbb
  have hb01 : ∀ U : Link4D (cube4 M) → G,
      0 ≤ kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁
          (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ (Bad.indicator fun _ ↦ (1 : ℝ))) U ∧
        kernelMean G (Nf := cube4 M) (Nc := N₁) s a₁
          (kernelMean G (Nf := N₁) (Nc := N₂) s a₂ (Bad.indicator fun _ ↦ (1 : ℝ))) U ≤ 1 :=
    fun U ↦ kernelMean_mem_Icc G hs a₁ hinb.measurable hinb01 U
  exact ymExpect4D_abs_annulusCondCentred_sub_pow_le_of_ballCondExpect G hs β hR hΦ hΦ' hbc
    hb01 hε hC hψ hψ'
    (fun j W ↦ abs_ballCondExpect_kernelMean_sub_twoStep_le G hs a₁ a₂ β (R + j.1) 0
      hm₁ hm₁b hm₂ hm₂b hBad (hdet j) W) hk

end

end Aperanton.MeanOverTheBallAndTheFirstBlockFieldGivenTheSecondBlockFieldAndTheBallMeans4D
