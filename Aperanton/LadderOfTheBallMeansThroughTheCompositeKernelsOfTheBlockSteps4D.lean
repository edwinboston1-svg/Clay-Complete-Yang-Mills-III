/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BallMeansOfTwoIntegralsOverABlockFieldComparedAtEveryValueOfThatField4D
import Aperanton.MomentsOfTheDifferenceOfTwoAnnulusMeansFromAComparisonOfTheirBallMeans4D

/-!
# The ladder of the ball means through the composite kernels of the block steps

Namespace `Aperanton.LadderOfTheBallMeansThroughTheCompositeKernelsOfTheBlockSteps4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's weight `wilsonBoltzmann4D` at a coupling `β` on a torus `cube4 M`, its ball means
`ballCondExpect` and centred annulus means `annulusCondCentred`; the stapled block kernel
`stapledBlockKer` as one block kernel among others; a sequence of lattices `N 0, N 1, …` of
block fields with a kernel from the fine lattice to `N 0` and a kernel from `N j` to
`N (j + 1)` at every `j`.

## What it proves

1. `IsBlockKernel K`: `K` is jointly continuous, positive, and of integral one over the coarse
   field at every fine field. `isBlockKernel_stapledBlockKer`: the stapled block kernel at
   every sharpness is one. `kerMean K f`, the mean of a function of the coarse field under
   `K`; it is continuous for bounded measurable `f` (`continuous_kerMean`) and has its values
   in `[0, 1]` for `f` with values in `[0, 1]` (`kerMean_mem_Icc`).
2. `compNum K₁ K₂ f U V₂`, the integral over the middle field `V₁` of
   `K₁ U V₁ · K₂ V₁ V₂ · f V₁`; `compKer K₁ K₂ = compNum K₁ K₂ 1`.
   `isBlockKernel_compKer`: the composition of two block kernels is a block kernel.
   `kerMean_compKer`: the mean under the composition is the mean under `K₁` of the mean under
   `K₂`.
3. `levelSetCondExpect K₁ K₂ β S f V₂ W`: THE MEAN OF A FUNCTION `f` OF THE MIDDLE FIELD, GIVEN
   THE NEXT FIELD `V₂` AND THE FINE OUTSIDE `W`, the fine links of `S` and the middle field
   integrated: the quotient of the integrals over the links of `S` of Wilson's weight times
   `compNum K₁ K₂ f` and times `compNum K₁ K₂ 1`.
4. `abs_ballCondExpect_kerMean_sub_compKer_le`: THE BALL MEANS AT A LEVEL. If at EVERY next
   field `V₂` and every fine outside the mean of `m₁` is within `ε + C 1_Bad V₂` of `m₂ V₂`,
   then at every configuration the ball means of `kerMean K₁ m₁` and of
   `kerMean (compKer K₁ K₂) m₂` differ by at most `ε + C` times the ball mean of
   `kerMean (compKer K₁ K₂) 1_Bad`.
5. `iterKer N K₀ Kn j`: the composite kernel from the fine lattice to `N j`.
   `isBlockKernel_iterKer`: it is a block kernel at every `j`.
6. `ymExpect4D_abs_annulusCondCentred_ladder_pow_le`: THE LADDER. For `J` levels, functions
   `m j` of the fields on `N j`, sets `Bad j` of fields on `N (j + 1)`, numbers
   `ε j, C j ≥ 0` and positive weights `θ j` of sum one: if at every level `j < J`, at the
   radii `R + i`, `i < R`, at EVERY field `V'` on `N (j + 1)` and every fine outside the mean
   of `m j` given `V'` is within `ε j + C j 1_(Bad j) V'` of `m (j + 1) V'`, then for
   `R ≥ 1` and `k ≥ 1` the `k`-th moment of the difference of the centred annulus means of
   `kerMean (iterKer 0) (m 0)` and of `kerMean (iterKer J) (m J)` is at most
   the sum over `j < J` of
   `θ j ((4 ε j / θ j) ^ k + 2 (4 C j / θ j) ^ k E (kerMean (iterKer (j + 1)) 1_(Bad j)))`.

## The row

Root 2372 compares the cell field with the kernel mean of a function of the first block field
(the top step), and the set 1223xd compares that kernel mean with the kernel mean through two
block steps of a function of the second block field. Here the comparison is at every level,
with any block kernels: at the level `j` the composite kernel of `j + 1` steps takes the place
of the first kernel. The ladder carries the moment bounds of the centred annulus mean of the
first reference field down `J` levels to a function of the field on `N J`: what it takes at a
level is one statement at every field of the next level and every fine outside, and the Wilson
mean of the kernel weight of the exceptional set of that level.

## The constant at the values its hypotheses force

No constant is chosen here. With `θ j = 2 ^ (-(j + 1))` normalised to sum one over `J` levels
the factor `(4 / θ j) ^ k` is at most `(8 · 2 ^ j) ^ k`: against a pickup of the level `j` of
the size `16 ^ (-j)` the level `j` enters as `(8 · 8 ^ (-j)) ^ k`.

## The controls

With `J = 0` the hypothesis `Σ θ = 1` fails: a ladder has at least one level. At `J = 1` and
the stapled kernels the statement is that of the set 1223xd. `compKer K₁ K₂` at
`K₂ V₁ V₂ = 1` (the kernel that forgets the middle field) is the constant `1`, and the mean
`levelSetCondExpect` is then the mean of `f` under the law of the middle field at the fine
outside.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594) in the form of the moment bounds of `CoverAnnulusOrdersLayer2AHyp` (root 2371): the
levels below the top step, each from one statement at every field of the next level and every
fine outside (the shield of that level) and one weight.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous plaquette function, every
coupling, every block kernels in the sense of `IsBlockKernel`, every sequence of lattices.
-/

set_option autoImplicit false

namespace Aperanton.LadderOfTheBallMeansThroughTheCompositeKernelsOfTheBlockSteps4D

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

/-! ## Section 1. Block kernels and their means -/

/-- **(1) `IsBlockKernel`.** A block kernel from the fields on `Nf` to the fields on `Nc`: a
    jointly continuous positive function of the pair of fields whose integral over the coarse
    field is one at every fine field. -/
structure IsBlockKernel (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) : Prop where
  /-- The kernel is jointly continuous. -/
  cont : Continuous (Function.uncurry K)
  /-- The kernel is positive. -/
  pos : ∀ U V, 0 < K U V
  /-- The kernel has integral one over the coarse field. -/
  integral_one : ∀ U, ∫ V : Link4D Nc → G, K U V ∂(linkHaar4D G Nc) = 1

/-- **(1) `isBlockKernel_stapledBlockKer`.** The stapled block kernel is a block kernel. -/
theorem isBlockKernel_stapledBlockKer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) :
    IsBlockKernel G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) :=
  ⟨continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a,
    fun U V ↦ stapledBlockKer_pos G hs a U V, fun U ↦ integral_stapledBlockKer G hs a U⟩

/-- A block kernel is bounded. -/
theorem IsBlockKernel.exists_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} (hK : IsBlockKernel G K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Link4D Nf → G) (V : Link4D Nc → G), |K U V| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.cont.continuousOn
  have hb : ∀ (U : Link4D Nf → G) (V : Link4D Nc → G), |K U V| ≤ C := fun U V ↦ by
    have h1 := hC (U, V) (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact h1
  exact ⟨C, (abs_nonneg _).trans (hb (fun _ ↦ 1) (fun _ ↦ 1)), hb⟩

/-- **(1) `kerMean`.** The mean of a function of the coarse field under a kernel. -/
def kerMean (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) (f : (Link4D Nc → G) → ℝ)
    (U : Link4D Nf → G) : ℝ :=
  ∫ V : Link4D Nc → G, K U V * f V ∂(linkHaar4D G Nc)

/-- A bounded measurable function of the coarse field is integrable against a block kernel. -/
theorem integrable_kernel_mul_of_bdd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} (hK : IsBlockKernel G K)
    (U : Link4D Nf → G)
    {f : (Link4D Nc → G) → ℝ} (hf : Measurable f) {Bf : ℝ} (hfb : ∀ V, |f V| ≤ Bf) :
    Integrable (fun V : Link4D Nc → G ↦ K U V * f V) (linkHaar4D G Nc) := by
  have hkc : Continuous fun V : Link4D Nc → G ↦ K U V :=
    hK.cont.comp (continuous_const.prodMk continuous_id)
  have hki : Integrable (fun V : Link4D Nc → G ↦ K U V) (linkHaar4D G Nc) :=
    hkc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Integrable.mono' (hki.mul_const Bf) (hkc.measurable.mul hf).aestronglyMeasurable
    (Eventually.of_forall fun V ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.pos U V).le]
  exact mul_le_mul_of_nonneg_left (hfb V) (hK.pos U V).le

/-- **(1) `continuous_kerMean`.** The mean of a bounded measurable function under a block
    kernel is continuous. -/
theorem continuous_kerMean
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} (hK : IsBlockKernel G K)
    {f : (Link4D Nc → G) → ℝ} (hf : Measurable f) {Bf : ℝ} (hfb : ∀ V, |f V| ≤ Bf) :
    Continuous (kerMean G K f) := by
  obtain ⟨C, hC0, hCb⟩ := hK.exists_bound
  change Continuous fun U : Link4D Nf → G ↦
    ∫ V : Link4D Nc → G, K U V * f V ∂(linkHaar4D G Nc)
  refine continuous_of_dominated (bound := fun _ ↦ C * Bf) (fun U ↦ ?_) (fun U ↦ ?_)
    (integrable_const _) (Eventually.of_forall fun V ↦ ?_)
  · exact ((hK.cont.comp (continuous_const.prodMk continuous_id)).measurable.mul
      hf).aestronglyMeasurable
  · refine Eventually.of_forall fun V ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCb U V) (hfb V) (abs_nonneg _) hC0
  · exact (hK.cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const

/-- **(1) `kerMean_mem_Icc`.** The mean under a block kernel of a measurable function with
    values in `[0, 1]` has its values in `[0, 1]`. -/
theorem kerMean_mem_Icc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} (hK : IsBlockKernel G K)
    {f : (Link4D Nc → G) → ℝ} (hf : Measurable f) (hf01 : ∀ V, 0 ≤ f V ∧ f V ≤ 1)
    (U : Link4D Nf → G) :
    0 ≤ kerMean G K f U ∧ kerMean G K f U ≤ 1 := by
  have hfb : ∀ V, |f V| ≤ 1 := fun V ↦ abs_le.mpr ⟨by linarith [(hf01 V).1], (hf01 V).2⟩
  have hi := integrable_kernel_mul_of_bdd hK U hf hfb
  have hi1 := integrable_kernel_mul_of_bdd hK U
    (measurable_const : Measurable fun _ : Link4D Nc → G ↦ (1 : ℝ))
    (fun _ ↦ by norm_num : ∀ _ : Link4D Nc → G, |(1 : ℝ)| ≤ 1)
  have h0 : 0 ≤ ∫ V : Link4D Nc → G, K U V * f V ∂(linkHaar4D G Nc) :=
    integral_nonneg fun V ↦ mul_nonneg (hK.pos U V).le (hf01 V).1
  have hle := integral_mono hi hi1 fun V ↦
    mul_le_mul_of_nonneg_left (hf01 V).2 (hK.pos U V).le
  simp only [mul_one, hK.integral_one U] at hle
  exact ⟨h0, hle⟩

/-! ## Section 2. The composition of two block kernels -/

/-- **(2) `compNum`.** The integral over the middle field `V₁` of the kernel from `U` to `V₁`
    times the kernel from `V₁` to `V₂` times `f V₁`. -/
def compNum (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)]
    (K₁ : (Link4D Nf → G) → (Link4D N₁ → G) → ℝ)
    (K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ) (f : (Link4D N₁ → G) → ℝ)
    (U : Link4D Nf → G) (V₂ : Link4D N₂ → G) : ℝ :=
  ∫ V₁ : Link4D N₁ → G, K₁ U V₁ * (K₂ V₁ V₂ * f V₁) ∂(linkHaar4D G N₁)

/-- **(2) `compKer`.** The composition of two kernels. -/
def compKer (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)]
    (K₁ : (Link4D Nf → G) → (Link4D N₁ → G) → ℝ)
    (K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ) :
    (Link4D Nf → G) → (Link4D N₂ → G) → ℝ :=
  compNum G K₁ K₂ fun _ ↦ (1 : ℝ)

/-- A positive continuous function on a compact space has a positive integral against a
    probability measure. -/
theorem integral_pos_of_pos_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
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

/-- **(2) `continuous_compNum`.** For a bounded measurable `f`, `compNum K₁ K₂ f` is jointly
    continuous in the fine field and the last field. -/
theorem continuous_compNum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {K₁ : (Link4D Nf → G) → (Link4D N₁ → G) → ℝ} (hK₁ : IsBlockKernel G K₁)
    {K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ} (hK₂ : IsBlockKernel G K₂)
    {f : (Link4D N₁ → G) → ℝ} (hf : Measurable f) {Bf : ℝ} (hfb : ∀ V, |f V| ≤ Bf) :
    Continuous (Function.uncurry (compNum G K₁ K₂ f)) := by
  obtain ⟨C1, hC10, hb1⟩ := hK₁.exists_bound
  obtain ⟨C2, hC20, hb2⟩ := hK₂.exists_bound
  change Continuous fun p : (Link4D Nf → G) × (Link4D N₂ → G) ↦
    ∫ V₁ : Link4D N₁ → G, K₁ p.1 V₁ * (K₂ V₁ p.2 * f V₁) ∂(linkHaar4D G N₁)
  refine continuous_of_dominated (bound := fun _ ↦ C1 * (C2 * Bf)) (fun p ↦ ?_) (fun p ↦ ?_)
    (integrable_const _) (Eventually.of_forall fun V₁ ↦ ?_)
  · exact (((hK₁.cont.comp (continuous_const.prodMk continuous_id)).measurable).mul
      (((hK₂.cont.comp (continuous_id.prodMk continuous_const)).measurable).mul
        hf)).aestronglyMeasurable
  · refine Eventually.of_forall fun V₁ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hb1 p.1 V₁)
      (mul_le_mul (hb2 V₁ p.2) (hfb V₁) (abs_nonneg _) hC20)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC10
  · exact ((hK₁.cont.comp (continuous_id.prodMk continuous_const)).comp continuous_fst).mul
      (((hK₂.cont.comp (continuous_const.prodMk continuous_id)).comp continuous_snd).mul
        continuous_const)

/-- **(2) `compKer_pos`.** The composition of two block kernels is positive. -/
theorem compKer_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {K₁ : (Link4D Nf → G) → (Link4D N₁ → G) → ℝ} (hK₁ : IsBlockKernel G K₁)
    {K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ} (hK₂ : IsBlockKernel G K₂)
    (U : Link4D Nf → G) (V₂ : Link4D N₂ → G) :
    0 < compKer G K₁ K₂ U V₂ := by
  have hc : Continuous fun V₁ : Link4D N₁ → G ↦ K₁ U V₁ * (K₂ V₁ V₂ * 1) :=
    (hK₁.cont.comp (continuous_const.prodMk continuous_id)).mul
      ((hK₂.cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  exact integral_pos_of_pos_continuous (linkHaar4D G N₁) hc fun V₁ ↦
    mul_pos (hK₁.pos U V₁) (mul_pos (hK₂.pos V₁ V₂) one_pos)

/-- **(2) `integral_mul_compNum`.** For bounded measurable `f` of the middle field and `g` of
    the last field: the integral over `V₂` of `g V₂ compNum f U V₂` is the integral over `V₁`
    of the first kernel times `f V₁` times the mean of `g` under the second kernel. -/
theorem integral_mul_compNum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {K₁ : (Link4D Nf → G) → (Link4D N₁ → G) → ℝ} (hK₁ : IsBlockKernel G K₁)
    {K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ} (hK₂ : IsBlockKernel G K₂)
    {f : (Link4D N₁ → G) → ℝ} (hf : Measurable f) {Bf : ℝ} (hfb : ∀ V, |f V| ≤ Bf)
    {g : (Link4D N₂ → G) → ℝ} (hg : Measurable g) {Bg : ℝ} (hgb : ∀ V, |g V| ≤ Bg)
    (U : Link4D Nf → G) :
    ∫ V₂ : Link4D N₂ → G, g V₂ * compNum G K₁ K₂ f U V₂ ∂(linkHaar4D G N₂) =
      ∫ V₁ : Link4D N₁ → G, K₁ U V₁ * (f V₁ * kerMean G K₂ g V₁) ∂(linkHaar4D G N₁) := by
  obtain ⟨C1, hC10, hb1⟩ := hK₁.exists_bound
  obtain ⟨C2, hC20, hb2⟩ := hK₂.exists_bound
  have hk1m : Measurable fun q : (Link4D N₂ → G) × (Link4D N₁ → G) ↦ K₁ U q.2 :=
    ((hK₁.cont.comp (continuous_const.prodMk continuous_id)).comp continuous_snd).measurable
  have hk2m : Measurable fun q : (Link4D N₂ → G) × (Link4D N₁ → G) ↦ K₂ q.2 q.1 :=
    (hK₂.cont.comp (continuous_snd.prodMk continuous_fst)).measurable
  have hmeas : Measurable fun q : (Link4D N₂ → G) × (Link4D N₁ → G) ↦
      g q.1 * (K₁ U q.2 * (K₂ q.2 q.1 * f q.2)) :=
    (hg.comp measurable_fst).mul (hk1m.mul (hk2m.mul (hf.comp measurable_snd)))
  have hI : Integrable (Function.uncurry fun (V₂ : Link4D N₂ → G) (V₁ : Link4D N₁ → G) ↦
        g V₂ * (K₁ U V₁ * (K₂ V₁ V₂ * f V₁)))
      ((linkHaar4D G N₂).prod (linkHaar4D G N₁)) := by
    refine Integrable.mono' (integrable_const (|Bg| * (C1 * (C2 * |Bf|))))
      hmeas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    change |g q.1 * (K₁ U q.2 * (K₂ q.2 q.1 * f q.2))| ≤ |Bg| * (C1 * (C2 * |Bf|))
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul ((hgb q.1).trans (le_abs_self Bg))
      (mul_le_mul (hb1 U q.2)
        (mul_le_mul (hb2 q.2 q.1) ((hfb q.2).trans (le_abs_self Bf)) (abs_nonneg _) hC20)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC10)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (abs_nonneg Bg)
  have hL : ∀ V₂ : Link4D N₂ → G,
      g V₂ * compNum G K₁ K₂ f U V₂ =
        ∫ V₁ : Link4D N₁ → G, g V₂ * (K₁ U V₁ * (K₂ V₁ V₂ * f V₁)) ∂(linkHaar4D G N₁) :=
    fun V₂ ↦ by
      unfold compNum
      exact (integral_const_mul _ _).symm
  have hR : ∀ V₁ : Link4D N₁ → G,
      ∫ V₂ : Link4D N₂ → G, g V₂ * (K₁ U V₁ * (K₂ V₁ V₂ * f V₁)) ∂(linkHaar4D G N₂) =
        K₁ U V₁ * (f V₁ * ∫ V₂ : Link4D N₂ → G, K₂ V₁ V₂ * g V₂ ∂(linkHaar4D G N₂)) :=
    fun V₁ ↦ by
      have e : (fun V₂ : Link4D N₂ → G ↦ g V₂ * (K₁ U V₁ * (K₂ V₁ V₂ * f V₁))) =
          fun V₂ ↦ (K₁ U V₁ * f V₁) * (K₂ V₁ V₂ * g V₂) := funext fun V₂ ↦ by ring
      rw [e, integral_const_mul, mul_assoc]
  exact (integral_congr_ae (Eventually.of_forall hL)).trans
    ((integral_integral_swap hI).trans (integral_congr_ae (Eventually.of_forall hR)))

/-- **(2) `integral_compNum_eq_kerMean`.** The integral over the last field of
    `compNum K₁ K₂ f` is the mean of `f` under the first kernel. -/
theorem integral_compNum_eq_kerMean
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {K₁ : (Link4D Nf → G) → (Link4D N₁ → G) → ℝ} (hK₁ : IsBlockKernel G K₁)
    {K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ} (hK₂ : IsBlockKernel G K₂)
    {f : (Link4D N₁ → G) → ℝ} (hf : Measurable f) {Bf : ℝ} (hfb : ∀ V, |f V| ≤ Bf)
    (U : Link4D Nf → G) :
    ∫ V₂ : Link4D N₂ → G, compNum G K₁ K₂ f U V₂ ∂(linkHaar4D G N₂) = kerMean G K₁ f U := by
  have h := integral_mul_compNum hK₁ hK₂ hf hfb
    (measurable_const : Measurable fun _ : Link4D N₂ → G ↦ (1 : ℝ))
    (fun _ ↦ by norm_num : ∀ _ : Link4D N₂ → G, |(1 : ℝ)| ≤ 1) U
  have e1 : ∀ V₁ : Link4D N₁ → G,
      kerMean G K₂ (fun _ : Link4D N₂ → G ↦ (1 : ℝ)) V₁ = 1 := fun V₁ ↦ by
    unfold kerMean
    simp only [mul_one, hK₂.integral_one V₁]
  simp only [one_mul, e1, mul_one] at h
  exact h

/-- **(2) `isBlockKernel_compKer`.** The composition of two block kernels is a block kernel. -/
theorem isBlockKernel_compKer
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {K₁ : (Link4D Nf → G) → (Link4D N₁ → G) → ℝ} (hK₁ : IsBlockKernel G K₁)
    {K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ} (hK₂ : IsBlockKernel G K₂) :
    IsBlockKernel G (compKer G K₁ K₂) := by
  have h1m : Measurable fun _ : Link4D N₁ → G ↦ (1 : ℝ) := measurable_const
  have h1b : ∀ _ : Link4D N₁ → G, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  refine ⟨continuous_compNum hK₁ hK₂ h1m h1b, fun U V₂ ↦ compKer_pos hK₁ hK₂ U V₂,
    fun U ↦ ?_⟩
  have h := integral_compNum_eq_kerMean hK₁ hK₂ h1m h1b U
  have e : kerMean G K₁ (fun _ : Link4D N₁ → G ↦ (1 : ℝ)) U = 1 := by
    unfold kerMean
    simp only [mul_one, hK₁.integral_one U]
  rw [e] at h
  exact h

/-- **(2) `kerMean_compKer`.** The mean of a bounded measurable function under the composition
    of two block kernels is the mean under the first of the mean under the second. -/
theorem kerMean_compKer
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {K₁ : (Link4D Nf → G) → (Link4D N₁ → G) → ℝ} (hK₁ : IsBlockKernel G K₁)
    {K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ} (hK₂ : IsBlockKernel G K₂)
    {g : (Link4D N₂ → G) → ℝ} (hg : Measurable g) {Bg : ℝ} (hgb : ∀ V, |g V| ≤ Bg)
    (U : Link4D Nf → G) :
    kerMean G (compKer G K₁ K₂) g U = kerMean G K₁ (kerMean G K₂ g) U := by
  have h := integral_mul_compNum hK₁ hK₂
    (measurable_const : Measurable fun _ : Link4D N₁ → G ↦ (1 : ℝ))
    (fun _ ↦ by norm_num : ∀ _ : Link4D N₁ → G, |(1 : ℝ)| ≤ 1) hg hgb U
  simp only [one_mul] at h
  have e : kerMean G (compKer G K₁ K₂) g U =
      ∫ V₂ : Link4D N₂ → G,
        g V₂ * compNum G K₁ K₂ (fun _ ↦ (1 : ℝ)) U V₂ ∂(linkHaar4D G N₂) :=
    integral_congr_ae (Eventually.of_forall fun V₂ ↦ mul_comm _ _)
  exact e.trans h

/-! ## Section 3. The mean of a function of the middle field given the next field -/

/-- **(3) `levelSetCondExpect`.** THE MEAN OVER THE LINKS OF `S` AND THE MIDDLE FIELD, GIVEN
    THE NEXT FIELD `V₂` AND THE FINE OUTSIDE `W`, of a function `f` of the middle field. -/
def levelSetCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)]
    (K₁ : (Link4D Nf → G) → (Link4D N₁ → G) → ℝ)
    (K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ)
    (s : G → ℝ) (β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (f : (Link4D N₁ → G) → ℝ) (V₂ : Link4D N₂ → G) (W : Link4D Nf → G) : ℝ :=
  (∫ u : Subtype S → G,
      wilsonBoltzmann4D s β (patchLinks S u W) * compNum G K₁ K₂ f (patchLinks S u W) V₂
      ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) /
    (∫ u : Subtype S → G,
      wilsonBoltzmann4D s β (patchLinks S u W) *
        compNum G K₁ K₂ (fun _ ↦ (1 : ℝ)) (patchLinks S u W) V₂
      ∂(Measure.pi fun _ : Subtype S ↦ probHaar G))

/-- **(3) `levelSetDen_pos`.** The denominator of `levelSetCondExpect` is positive. -/
theorem levelSetDen_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {s : G → ℝ} (hs : Continuous s)
    {K₁ : (Link4D Nf → G) → (Link4D N₁ → G) → ℝ} (hK₁ : IsBlockKernel G K₁)
    {K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ} (hK₂ : IsBlockKernel G K₂)
    (β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (V₂ : Link4D N₂ → G) (W : Link4D Nf → G) :
    0 < ∫ u : Subtype S → G,
      wilsonBoltzmann4D s β (patchLinks S u W) *
        compNum G K₁ K₂ (fun _ ↦ (1 : ℝ)) (patchLinks S u W) V₂
      ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := by
  have hp : Continuous fun u : Subtype S → G ↦ patchLinks S u W := continuous_patch_of_set S W
  have hK := continuous_compNum hK₁ hK₂
    (measurable_const : Measurable fun _ : Link4D N₁ → G ↦ (1 : ℝ))
    (fun _ ↦ by norm_num : ∀ _ : Link4D N₁ → G, |(1 : ℝ)| ≤ 1)
  have hc : Continuous fun u : Subtype S → G ↦
      wilsonBoltzmann4D s β (patchLinks S u W) *
        compNum G K₁ K₂ (fun _ ↦ (1 : ℝ)) (patchLinks S u W) V₂ :=
    ((continuous_wilsonBoltzmann4D G hs β).comp hp).mul
      (hK.comp (hp.prodMk continuous_const))
  exact integral_pos_of_pos_continuous _ hc fun u ↦
    mul_pos (wilsonBoltzmann4D_pos s β _) (compKer_pos hK₁ hK₂ _ V₂)

/-- A bound of a quotient with a positive divisor is a bound of the dividend. -/
theorem abs_sub_mul_le_of_div {A D m e : ℝ} (hD : 0 < D)
    (h : |A / D - m| ≤ e) : |A - m * D| ≤ e * D := by
  have hD' : D ≠ 0 := hD.ne'
  have e1 : A - m * D = (A / D - m) * D := by
    rw [sub_mul, div_mul_cancel₀ A hD']
  rw [e1, abs_mul, abs_of_pos hD]
  exact mul_le_mul_of_nonneg_right h hD.le

/-! ## Section 4. The ball means at a level -/

/-- **(4) `abs_ballCondExpect_kerMean_sub_compKer_le`.** THE BALL MEANS AT A LEVEL. If at EVERY
    next field `V₂` and every fine outside the mean of `m₁` over the links of the ball and the
    middle field is within `ε + C 1_Bad V₂` of `m₂ V₂`, then at every configuration the ball
    means of `kerMean K₁ m₁` and of `kerMean (compKer K₁ K₂) m₂` differ by at most `ε + C`
    times the ball mean of `kerMean (compKer K₁ K₂) 1_Bad`. -/
theorem abs_ballCondExpect_kerMean_sub_compKer_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (ρ : ℕ)
    (z : Site4D (cube4 M)) {N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    {K₁ : (Link4D (cube4 M) → G) → (Link4D N₁ → G) → ℝ} (hK₁ : IsBlockKernel G K₁)
    {K₂ : (Link4D N₁ → G) → (Link4D N₂ → G) → ℝ} (hK₂ : IsBlockKernel G K₂)
    {m₁ : (Link4D N₁ → G) → ℝ} (hm₁ : Measurable m₁) {B₁ : ℝ} (hm₁b : ∀ V, |m₁ V| ≤ B₁)
    {m₂ : (Link4D N₂ → G) → ℝ} (hm₂ : Measurable m₂) {B₂ : ℝ} (hm₂b : ∀ V, |m₂ V| ≤ B₂)
    {Bad : Set (Link4D N₂ → G)} (hBad : MeasurableSet Bad) {ε C : ℝ}
    (hdet : ∀ (V₂ : Link4D N₂ → G) (W : Link4D (cube4 M) → G),
      |levelSetCondExpect G K₁ K₂ s β (ballLinkPred M ρ z) m₁ V₂ W - m₂ V₂| ≤
        ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) V₂)
    (W : Link4D (cube4 M) → G) :
    |ballCondExpect G s β M ρ z (kerMean G K₁ m₁) W -
        ballCondExpect G s β M ρ z (kerMean G (compKer G K₁ K₂) m₂) W| ≤
      ε + C * ballCondExpect G s β M ρ z
        (kerMean G (compKer G K₁ K₂) (Bad.indicator fun _ ↦ (1 : ℝ))) W := by
  have h1m : Measurable fun _ : Link4D N₁ → G ↦ (1 : ℝ) := measurable_const
  have h1b : ∀ _ : Link4D N₁ → G, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have hK : Continuous (Function.uncurry (compNum G K₁ K₂ fun _ ↦ (1 : ℝ))) :=
    continuous_compNum hK₁ hK₂ h1m h1b
  have hN : Continuous (Function.uncurry (compNum G K₁ K₂ m₁)) :=
    continuous_compNum hK₁ hK₂ hm₁ hm₁b
  have hK1 : ∀ U : Link4D (cube4 M) → G,
      ∫ y : Link4D N₂ → G, compNum G K₁ K₂ (fun _ ↦ (1 : ℝ)) U y ∂(linkHaar4D G N₂) = 1 :=
    (isBlockKernel_compKer hK₁ hK₂).integral_one
  have h := abs_ballCondExpect_kernel_sub_le_of_normalised G hs β ρ z hK hN hK1
    hm₂ hm₂b hBad W
    (fun V₂ ↦ abs_sub_mul_le_of_div
      (levelSetDen_pos hs hK₁ hK₂ β (ballLinkPred M ρ z) V₂ W) (hdet V₂ W))
  have e1 : (fun U : Link4D (cube4 M) → G ↦
      ∫ V₂ : Link4D N₂ → G, compNum G K₁ K₂ m₁ U V₂ ∂(linkHaar4D G N₂)) =
      kerMean G K₁ m₁ :=
    funext fun U ↦ integral_compNum_eq_kerMean hK₁ hK₂ hm₁ hm₁b U
  have e2 : ∀ g : (Link4D N₂ → G) → ℝ, (fun U : Link4D (cube4 M) → G ↦
      ∫ V₂ : Link4D N₂ → G,
        g V₂ * compNum G K₁ K₂ (fun _ ↦ (1 : ℝ)) U V₂ ∂(linkHaar4D G N₂)) =
      kerMean G (compKer G K₁ K₂) g := fun g ↦
    funext fun U ↦ integral_congr_ae (Eventually.of_forall fun V₂ ↦ mul_comm _ _)
  rw [e1, e2 m₂, e2 (Bad.indicator fun _ ↦ (1 : ℝ))] at h
  exact h

/-! ## Section 5. The composite kernels of a sequence of block steps and the ladder -/

/-- **(5) `iterKer`.** The composite kernel from the fine lattice to the lattice `N j`: `K₀`
    at `j = 0`, and after that the composition with the kernel of the next step. -/
def iterKer (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf : Fin 4 → ℕ} (N : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (N j μ)]
    (K₀ : (Link4D Nf → G) → (Link4D (N 0) → G) → ℝ)
    (Kn : ∀ j, (Link4D (N j) → G) → (Link4D (N (j + 1)) → G) → ℝ) :
    ∀ j, (Link4D Nf → G) → (Link4D (N j) → G) → ℝ
  | 0 => K₀
  | j + 1 => compKer G (iterKer G N K₀ Kn j) (Kn j)

/-- **(5) `isBlockKernel_iterKer`.** The composite kernel is a block kernel at every level. -/
theorem isBlockKernel_iterKer
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (N : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (N j μ)]
    {K₀ : (Link4D Nf → G) → (Link4D (N 0) → G) → ℝ} (hK₀ : IsBlockKernel G K₀)
    {Kn : ∀ j, (Link4D (N j) → G) → (Link4D (N (j + 1)) → G) → ℝ}
    (hKn : ∀ j, IsBlockKernel G (Kn j)) :
    ∀ j, IsBlockKernel G (iterKer G N K₀ Kn j)
  | 0 => hK₀
  | j + 1 => isBlockKernel_compKer (isBlockKernel_iterKer N hK₀ hKn j) (hKn j)

/-- **(6) `ymExpect4D_abs_annulusCondCentred_ladder_pow_le`.** THE LADDER OF THE MOMENTS. If
    at every level `j < J`, at the radii `R + i`, `i < R`, at EVERY field `V'` on `N (j + 1)`
    and every fine outside the mean of `m j` given `V'` is within `ε j + C j 1_(Bad j) V'` of
    `m (j + 1) V'`, then for `R ≥ 1`, `k ≥ 1` and positive weights `θ j` of sum one the `k`-th
    moment of the difference of the centred annulus means of `kerMean (iterKer 0) (m 0)` and
    of `kerMean (iterKer J) (m J)` is at most the sum over `j < J` of
    `θ j ((4 ε j / θ j) ^ k + 2 (4 C j / θ j) ^ k E (kerMean (iterKer (j + 1)) 1_(Bad j)))`. -/
theorem ymExpect4D_abs_annulusCondCentred_ladder_pow_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (N : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (N j μ)]
    {K₀ : (Link4D (cube4 M) → G) → (Link4D (N 0) → G) → ℝ} (hK₀ : IsBlockKernel G K₀)
    {Kn : ∀ j, (Link4D (N j) → G) → (Link4D (N (j + 1)) → G) → ℝ}
    (hKn : ∀ j, IsBlockKernel G (Kn j))
    (J : ℕ) (m : ∀ j, (Link4D (N j) → G) → ℝ) (hm : ∀ j, j ≤ J → Measurable (m j))
    (Bm : ℕ → ℝ) (hmb : ∀ j, j ≤ J → ∀ V, |m j V| ≤ Bm j)
    (Bad : ∀ j, Set (Link4D (N (j + 1)) → G)) (hBad : ∀ j, j < J → MeasurableSet (Bad j))
    (ε C θ : ℕ → ℝ) (hε : ∀ j, j < J → 0 ≤ ε j) (hC : ∀ j, j < J → 0 ≤ C j)
    (hθ : ∀ j, j < J → 0 < θ j) (hθsum : ∑ j ∈ Finset.range J, θ j = 1)
    (hdet : ∀ j, j < J → ∀ (i : Fin R) (V' : Link4D (N (j + 1)) → G)
      (W : Link4D (cube4 M) → G),
      |levelSetCondExpect G (iterKer G N K₀ Kn j) (Kn j) s β (ballLinkPred M (R + i.1) 0)
          (m j) V' W - m (j + 1) V'| ≤
        ε j + C j * (Bad j).indicator (fun _ ↦ (1 : ℝ)) V')
    {k : ℕ} (hk : 1 ≤ k) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ |annulusCondCentred G s β M R
            (fun _ ↦ kerMean G (iterKer G N K₀ Kn 0) (m 0)) 0 U -
          annulusCondCentred G s β M R
            (fun _ ↦ kerMean G (iterKer G N K₀ Kn J) (m J)) 0 U| ^ k) ≤
      ∑ j ∈ Finset.range J, θ j * ((4 * ε j / θ j) ^ k +
        2 * (4 * C j / θ j) ^ k * ymExpect4D G s β (cube4 M)
          (kerMean G (iterKer G N K₀ Kn (j + 1)) ((Bad j).indicator fun _ ↦ (1 : ℝ)))) := by
  have hcK := isBlockKernel_iterKer N hK₀ hKn
  have hψc : ∀ i, i ≤ J → Continuous (kerMean G (iterKer G N K₀ Kn i) (m i)) :=
    fun i hi ↦ continuous_kerMean (hcK i) (hm i hi) (hmb i hi)
  have hbm : ∀ (i : ℕ) (V : Link4D (N (i + 1)) → G),
      0 ≤ (Bad i).indicator (fun _ ↦ (1 : ℝ)) V ∧
        (Bad i).indicator (fun _ ↦ (1 : ℝ)) V ≤ 1 := fun i V ↦ by
    by_cases hV : V ∈ Bad i
    · rw [Set.indicator_of_mem hV]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem hV]
      exact ⟨le_rfl, zero_le_one⟩
  have hbc : ∀ i, i < J → Continuous (kerMean G (iterKer G N K₀ Kn (i + 1))
      ((Bad i).indicator fun _ ↦ (1 : ℝ))) := fun i hi ↦
    continuous_kerMean (hcK (i + 1)) (measurable_const.indicator (hBad i hi))
      (Bf := 1) fun V ↦ by
        have h := hbm i V
        exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have hb01 : ∀ i, i < J → ∀ U : Link4D (cube4 M) → G,
      0 ≤ kerMean G (iterKer G N K₀ Kn (i + 1)) ((Bad i).indicator fun _ ↦ (1 : ℝ)) U ∧
        kerMean G (iterKer G N K₀ Kn (i + 1)) ((Bad i).indicator fun _ ↦ (1 : ℝ)) U ≤ 1 :=
    fun i hi U ↦ kerMean_mem_Icc (hcK (i + 1)) (measurable_const.indicator (hBad i hi))
      (hbm i) U
  have hcmp : ∀ i, i < J → ∀ (j : Fin R) (W : Link4D (cube4 M) → G),
      |ballCondExpect G s β M (R + j.1) 0 (kerMean G (iterKer G N K₀ Kn i) (m i)) W -
          ballCondExpect G s β M (R + j.1) 0
            (kerMean G (iterKer G N K₀ Kn (i + 1)) (m (i + 1))) W| ≤
        ε i + C i * ballCondExpect G s β M (R + j.1) 0
          (kerMean G (iterKer G N K₀ Kn (i + 1)) ((Bad i).indicator fun _ ↦ (1 : ℝ))) W :=
    fun i hi j W ↦
      abs_ballCondExpect_kerMean_sub_compKer_le hs β (R + j.1) 0 (hcK i) (hKn i)
        (hm i hi.le) (hmb i hi.le) (hm (i + 1) (Nat.succ_le_of_lt hi))
        (hmb (i + 1) (Nat.succ_le_of_lt hi)) (hBad i hi) (hdet i hi j) W
  exact ymExpect4D_abs_annulusCondCentred_chain_pow_le G hs β hR J
    (fun i _ ↦ kerMean G (iterKer G N K₀ Kn i) (m i)) hψc
    (fun i ↦ kerMean G (iterKer G N K₀ Kn (i + 1)) ((Bad i).indicator fun _ ↦ (1 : ℝ)))
    hbc hb01 ε C θ hε hC hθ hθsum hcmp hk

end

end Aperanton.LadderOfTheBallMeansThroughTheCompositeKernelsOfTheBlockSteps4D
