/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D

/-!
# Ball means of two integrals over a block field, compared at every value of that field

Namespace
`Aperanton.BallMeansOfTwoIntegralsOverABlockFieldComparedAtEveryValueOfThatField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's weight `wilsonBoltzmann4D` of a continuous plaquette function on a lattice `Nf`, the
product Haar measure on the links of a decidable set `S`, the Haar measure `linkHaar4D` on the
fields `y` of a second lattice `Nc` (no relation of `Nc` to `Nf` is asked), jointly continuous
functions `K`, `N` of a fine field and of `y`, and the ball mean `ballCondExpect` on a torus
`cube4 M`.

## What it proves

1. `integral_weight_mul_integral_swap`, `integrable_mul_setIntegral`: for a bounded measurable
   `g` of `y` and a jointly continuous `H`: the integral over the links of `S` of Wilson's
   weight times the integral over `y` of `g y H (·, y)` is the integral over `y` of `g y`
   times the integral over the links of `S` of Wilson's weight times `H (·, y)`, and the
   latter integrand is integrable.
2. `abs_setIntegral_kernel_sub_le`: AT ONE OUTSIDE: if at every `y`
   `|∫_S w N (·, y) - m' y ∫_S w K (·, y)| ≤ (ε + C 1_Bad y) ∫_S w K (·, y)`, then
   `|∫_S w ∫ N dy - ∫_S w ∫ m' K dy| ≤ ε ∫_S w ∫ K dy + C ∫_S w ∫ 1_Bad K dy`.
3. `abs_ballCondExpect_kernel_sub_le`: THE BALL MEANS: under the hypothesis of 2 for the links
   of a ball, the ball means of `∫ N dy` and of `∫ m' K dy` differ by at most `ε` times the
   ball mean of `∫ K dy` plus `C` times the ball mean of `∫ 1_Bad K dy`.
4. `ballCondExpect_one`, `abs_ballCondExpect_kernel_sub_le_of_normalised`: the ball mean of
   the constant `1` is `1`; for `K` with `∫ K (U, y) dy = 1` at every `U` the bound of 3 is
   `ε + C` times the ball mean of `∫ 1_Bad K dy`.

## The row

Root 2357 compares the ball mean of a field with the ball mean of the kernel mean of a
function of the first block field, from a bound of the one-rung means at every coarse field.
Its two exchanges of integrals are those of one block kernel. At a level below the top the
field is itself a kernel mean, the variable `y` is the next block field, `K` is the kernel
from the fine field to `y` through the block fields between, and `N` is that kernel with the
pickup of the finer block field under the integral. Here the comparison is proved for any
jointly continuous `K`, `N`: the hypothesis is asked at every value of `y` and at the one
outside, as a bound of two integrals over the links of the ball.

## The constant at the values its hypotheses force

No constant enters: the bound has the `ε` and `C` of the hypothesis. With `K` normalised the
conclusion is the hypothesis of the set 1223xb, `ε + C` times the ball mean of the kernel
weight of `Bad`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594) in the form of the moment bounds of root 2371: the steps at the levels below the top
step of the cell field. The hypothesis of 3 at the second level is the statement the shield of
the second level has to give: at every second block field and every fine outside, the mean of
the pickup of the first block field, with the fine field in the ball and the first block field
integrated, is within `ε + C 1_Bad` of the pickup of the second block field.

## The controls

With `K (U, y) = stapledBlockKer U y` and `N (U, y) = stapledBlockKer U y Φ U` the hypothesis
of 3 is the bound of the one-rung means of root 2357 and the conclusion is its
`abs_ballCondExpect_sub_kernelMean_le`. With `ε = 0` and `C = 0` the hypothesis says
`∫_S w N (·, y) = m' y ∫_S w K (·, y)` at every `y` and the two ball means agree.

## Domain of the theorems

Every compact second countable Hausdorff group, every continuous `s`, every coupling, every
decidable set of links, every lattice `Nc` for the variable `y`; `K`, `N` jointly continuous,
`m'` bounded and measurable, `Bad` measurable.
-/

set_option autoImplicit false

namespace Aperanton.BallMeansOfTwoIntegralsOverABlockFieldComparedAtEveryValueOfThatField4D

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

/-! ## Section 1. The exchange of the two integrals -/

/-- The integrand of the exchange is integrable on the product. -/
theorem integrable_weight_mul_prod
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {g : (Link4D Nc → G) → ℝ} (hg : Measurable g) {Bg : ℝ} (hgb : ∀ y, |g y| ≤ Bg)
    {H : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hH : Continuous (Function.uncurry H)) (W : Link4D Nf → G) :
    Integrable (Function.uncurry fun (u : Subtype S → G) (y : Link4D Nc → G) ↦
        g y * (wilsonBoltzmann4D s β (patchLinks S u W) * H (patchLinks S u W) y))
      ((Measure.pi fun _ : Subtype S ↦ probHaar G).prod (linkHaar4D G Nc)) := by
  have hν : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
  have hp : Continuous fun u : Subtype S → G ↦ patchLinks S u W := continuous_patch_of_set S W
  have hw : Continuous fun u : Subtype S → G ↦ wilsonBoltzmann4D s β (patchLinks S u W) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hp
  have hHc : Continuous fun q : (Subtype S → G) × (Link4D Nc → G) ↦
      H (patchLinks S q.1 W) q.2 :=
    hH.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  have hWH : Continuous fun q : (Subtype S → G) × (Link4D Nc → G) ↦
      wilsonBoltzmann4D s β (patchLinks S q.1 W) * H (patchLinks S q.1 W) q.2 :=
    (hw.comp continuous_fst).mul hHc
  obtain ⟨CH, hCH⟩ := isCompact_univ.exists_bound_of_continuousOn hWH.continuousOn
  have hbd : ∀ q : (Subtype S → G) × (Link4D Nc → G),
      |wilsonBoltzmann4D s β (patchLinks S q.1 W) * H (patchLinks S q.1 W) q.2| ≤ CH :=
    fun q ↦ by
      have h1 := hCH q (Set.mem_univ _)
      rw [Real.norm_eq_abs] at h1
      exact h1
  have hmeas : Measurable fun q : (Subtype S → G) × (Link4D Nc → G) ↦
      g q.2 * (wilsonBoltzmann4D s β (patchLinks S q.1 W) * H (patchLinks S q.1 W) q.2) :=
    (hg.comp measurable_snd).mul hWH.measurable
  refine Integrable.mono' (integrable_const (|Bg| * CH)) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs]
  change |g q.2 * (wilsonBoltzmann4D s β (patchLinks S q.1 W) * H (patchLinks S q.1 W) q.2)| ≤
    |Bg| * CH
  rw [abs_mul]
  exact mul_le_mul ((hgb q.2).trans (le_abs_self Bg)) (hbd q) (abs_nonneg _) (abs_nonneg Bg)

/-- **(1) `integral_weight_mul_integral_swap`.** The integral over the links of `S` of
    Wilson's weight times the integral over `y` of `g y H (·, y)` is the integral over `y` of
    `g y` times the integral over the links of `S` of Wilson's weight times `H (·, y)`. -/
theorem integral_weight_mul_integral_swap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {g : (Link4D Nc → G) → ℝ} (hg : Measurable g) {Bg : ℝ} (hgb : ∀ y, |g y| ≤ Bg)
    {H : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hH : Continuous (Function.uncurry H)) (W : Link4D Nf → G) :
    ∫ u : Subtype S → G,
        wilsonBoltzmann4D s β (patchLinks S u W) *
          (∫ y : Link4D Nc → G, g y * H (patchLinks S u W) y ∂(linkHaar4D G Nc))
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) =
      ∫ y : Link4D Nc → G,
        g y * (∫ u : Subtype S → G,
          wilsonBoltzmann4D s β (patchLinks S u W) * H (patchLinks S u W) y
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G))
        ∂(linkHaar4D G Nc) := by
  have hI := integrable_weight_mul_prod G hs β S hg hgb hH W
  have hL : ∀ u : Subtype S → G,
      wilsonBoltzmann4D s β (patchLinks S u W) *
          (∫ y : Link4D Nc → G, g y * H (patchLinks S u W) y ∂(linkHaar4D G Nc)) =
        ∫ y : Link4D Nc → G,
          g y * (wilsonBoltzmann4D s β (patchLinks S u W) * H (patchLinks S u W) y)
          ∂(linkHaar4D G Nc) := fun u ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change wilsonBoltzmann4D s β (patchLinks S u W) * (g y * H (patchLinks S u W) y) =
      g y * (wilsonBoltzmann4D s β (patchLinks S u W) * H (patchLinks S u W) y)
    ring
  have hRr : ∀ y : Link4D Nc → G,
      ∫ u : Subtype S → G,
          g y * (wilsonBoltzmann4D s β (patchLinks S u W) * H (patchLinks S u W) y)
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) =
        g y * (∫ u : Subtype S → G,
          wilsonBoltzmann4D s β (patchLinks S u W) * H (patchLinks S u W) y
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) := fun y ↦ integral_const_mul _ _
  exact (integral_congr_ae (Eventually.of_forall hL)).trans
    ((integral_integral_swap hI).trans (integral_congr_ae (Eventually.of_forall hRr)))

/-- **(1) `integrable_mul_setIntegral`.** For a bounded measurable `g` and a jointly continuous
    `H`: `g y` times the integral over the links of `S` of Wilson's weight times `H (·, y)` is
    an integrable function of `y`. -/
theorem integrable_mul_setIntegral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {g : (Link4D Nc → G) → ℝ} (hg : Measurable g) {Bg : ℝ} (hgb : ∀ y, |g y| ≤ Bg)
    {H : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hH : Continuous (Function.uncurry H)) (W : Link4D Nf → G) :
    Integrable (fun y : Link4D Nc → G ↦
        g y * (∫ u : Subtype S → G,
          wilsonBoltzmann4D s β (patchLinks S u W) * H (patchLinks S u W) y
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)))
      (linkHaar4D G Nc) := by
  have hI := integrable_weight_mul_prod G hs β S hg hgb hH W
  refine hI.integral_prod_right.congr (Eventually.of_forall fun y ↦ ?_)
  change ∫ u : Subtype S → G,
        g y * (wilsonBoltzmann4D s β (patchLinks S u W) * H (patchLinks S u W) y)
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) =
      g y * (∫ u : Subtype S → G,
        wilsonBoltzmann4D s β (patchLinks S u W) * H (patchLinks S u W) y
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G))
  exact integral_const_mul _ _

/-! ## Section 2. The comparison at one outside -/

/-- **(2) `abs_setIntegral_kernel_sub_le`.** AT ONE OUTSIDE. If at every `y` the integral over
    the links of `S` of Wilson's weight times `N (·, y)` is within
    `(ε + C 1_Bad y) ∫_S w K (·, y)` of `m' y ∫_S w K (·, y)`, then the integral of Wilson's
    weight times `∫ N dy` is within `ε ∫_S w ∫ K dy + C ∫_S w ∫ 1_Bad K dy` of the integral of
    Wilson's weight times `∫ m' K dy`. -/
theorem abs_setIntegral_kernel_sub_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {K N : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK : Continuous (Function.uncurry K)) (hN : Continuous (Function.uncurry N))
    {m' : (Link4D Nc → G) → ℝ} (hm' : Measurable m') {Bm : ℝ} (hmb : ∀ y, |m' y| ≤ Bm)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) {ε C : ℝ}
    (W : Link4D Nf → G)
    (hset : ∀ y : Link4D Nc → G,
      |(∫ u : Subtype S → G,
            wilsonBoltzmann4D s β (patchLinks S u W) * N (patchLinks S u W) y
            ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) -
          m' y * (∫ u : Subtype S → G,
            wilsonBoltzmann4D s β (patchLinks S u W) * K (patchLinks S u W) y
            ∂(Measure.pi fun _ : Subtype S ↦ probHaar G))| ≤
        (ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) y) *
          (∫ u : Subtype S → G,
            wilsonBoltzmann4D s β (patchLinks S u W) * K (patchLinks S u W) y
            ∂(Measure.pi fun _ : Subtype S ↦ probHaar G))) :
    |(∫ u : Subtype S → G,
          wilsonBoltzmann4D s β (patchLinks S u W) *
            (∫ y : Link4D Nc → G, N (patchLinks S u W) y ∂(linkHaar4D G Nc))
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) -
        (∫ u : Subtype S → G,
          wilsonBoltzmann4D s β (patchLinks S u W) *
            (∫ y : Link4D Nc → G, m' y * K (patchLinks S u W) y ∂(linkHaar4D G Nc))
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G))| ≤
      ε * (∫ u : Subtype S → G,
          wilsonBoltzmann4D s β (patchLinks S u W) *
            (∫ y : Link4D Nc → G, K (patchLinks S u W) y ∂(linkHaar4D G Nc))
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) +
        C * (∫ u : Subtype S → G,
          wilsonBoltzmann4D s β (patchLinks S u W) *
            (∫ y : Link4D Nc → G,
              Bad.indicator (fun _ ↦ (1 : ℝ)) y * K (patchLinks S u W) y ∂(linkHaar4D G Nc))
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) := by
  have h1m : Measurable (fun _ : Link4D Nc → G ↦ (1 : ℝ)) := measurable_const
  have h1b : ∀ _ : Link4D Nc → G, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have hbm : Measurable (Bad.indicator fun _ : Link4D Nc → G ↦ (1 : ℝ)) :=
    measurable_const.indicator hBad
  have hbb : ∀ y : Link4D Nc → G, |Bad.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ Bad
    · rw [Set.indicator_of_mem hy]
      norm_num
    · rw [Set.indicator_of_notMem hy]
      norm_num
  -- the four exchanges
  have sN := integral_weight_mul_integral_swap G hs β S h1m h1b hN W
  have sK := integral_weight_mul_integral_swap G hs β S h1m h1b hK W
  have sM := integral_weight_mul_integral_swap G hs β S hm' hmb hK W
  have sB := integral_weight_mul_integral_swap G hs β S hbm hbb hK W
  have iN := integrable_mul_setIntegral G hs β S h1m h1b hN W
  have iK := integrable_mul_setIntegral G hs β S h1m h1b hK W
  have iM := integrable_mul_setIntegral G hs β S hm' hmb hK W
  have iB := integrable_mul_setIntegral G hs β S hbm hbb hK W
  obtain ⟨IN, hIN⟩ : ∃ IN : (Link4D Nc → G) → ℝ, ∀ y, IN y =
      ∫ u : Subtype S → G,
        wilsonBoltzmann4D s β (patchLinks S u W) * N (patchLinks S u W) y
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨IK, hIK⟩ : ∃ IK : (Link4D Nc → G) → ℝ, ∀ y, IK y =
      ∫ u : Subtype S → G,
        wilsonBoltzmann4D s β (patchLinks S u W) * K (patchLinks S u W) y
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := ⟨_, fun _ ↦ rfl⟩
  simp only [one_mul, ← hIN, ← hIK] at sN sK sM sB iN iK iM iB hset
  rw [sN, sM, sK, sB]
  have eL : (∫ y : Link4D Nc → G, IN y ∂(linkHaar4D G Nc)) -
        (∫ y : Link4D Nc → G, m' y * IK y ∂(linkHaar4D G Nc)) =
      ∫ y : Link4D Nc → G, (IN y - m' y * IK y) ∂(linkHaar4D G Nc) :=
    (integral_sub iN iM).symm
  have eR : ε * (∫ y : Link4D Nc → G, IK y ∂(linkHaar4D G Nc)) +
        C * (∫ y : Link4D Nc → G,
          Bad.indicator (fun _ ↦ (1 : ℝ)) y * IK y ∂(linkHaar4D G Nc)) =
      ∫ y : Link4D Nc → G,
        (ε * IK y + C * (Bad.indicator (fun _ ↦ (1 : ℝ)) y * IK y)) ∂(linkHaar4D G Nc) := by
    rw [integral_add (iK.const_mul ε) (iB.const_mul C), integral_const_mul,
      integral_const_mul]
  rw [eL, eR]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono (iN.sub iM).abs ((iK.const_mul ε).add (iB.const_mul C)) fun y ↦ ?_
  change |IN y - m' y * IK y| ≤ ε * IK y + C * (Bad.indicator (fun _ ↦ (1 : ℝ)) y * IK y)
  refine (hset y).trans_eq ?_
  ring

/-! ## Section 3. The ball means -/

/-- **(3) `abs_ballCondExpect_kernel_sub_le`.** THE BALL MEANS. If at every `y` the integral
    over the links of the ball of Wilson's weight times `N (·, y)` is within
    `(ε + C 1_Bad y) ∫ w K (·, y)` of `m' y ∫ w K (·, y)`, then the ball means of `∫ N dy` and
    of `∫ m' K dy` differ by at most `ε` times the ball mean of `∫ K dy` plus `C` times the
    ball mean of `∫ 1_Bad K dy`. -/
theorem abs_ballCondExpect_kernel_sub_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (ρ : ℕ)
    (z : Site4D (cube4 M)) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {K N : (Link4D (cube4 M) → G) → (Link4D Nc → G) → ℝ}
    (hK : Continuous (Function.uncurry K)) (hN : Continuous (Function.uncurry N))
    {m' : (Link4D Nc → G) → ℝ} (hm' : Measurable m') {Bm : ℝ} (hmb : ∀ y, |m' y| ≤ Bm)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) {ε C : ℝ}
    (W : Link4D (cube4 M) → G)
    (hset : ∀ y : Link4D Nc → G,
      |(∫ u : Subtype (ballLinkPred M ρ z) → G,
            wilsonBoltzmann4D s β (patchLinks (ballLinkPred M ρ z) u W) *
              N (patchLinks (ballLinkPred M ρ z) u W) y
            ∂(Measure.pi fun _ : Subtype (ballLinkPred M ρ z) ↦ probHaar G)) -
          m' y * (∫ u : Subtype (ballLinkPred M ρ z) → G,
            wilsonBoltzmann4D s β (patchLinks (ballLinkPred M ρ z) u W) *
              K (patchLinks (ballLinkPred M ρ z) u W) y
            ∂(Measure.pi fun _ : Subtype (ballLinkPred M ρ z) ↦ probHaar G))| ≤
        (ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) y) *
          (∫ u : Subtype (ballLinkPred M ρ z) → G,
            wilsonBoltzmann4D s β (patchLinks (ballLinkPred M ρ z) u W) *
              K (patchLinks (ballLinkPred M ρ z) u W) y
            ∂(Measure.pi fun _ : Subtype (ballLinkPred M ρ z) ↦ probHaar G))) :
    |ballCondExpect G s β M ρ z
          (fun U ↦ ∫ y : Link4D Nc → G, N U y ∂(linkHaar4D G Nc)) W -
        ballCondExpect G s β M ρ z
          (fun U ↦ ∫ y : Link4D Nc → G, m' y * K U y ∂(linkHaar4D G Nc)) W| ≤
      ε * ballCondExpect G s β M ρ z
          (fun U ↦ ∫ y : Link4D Nc → G, K U y ∂(linkHaar4D G Nc)) W +
        C * ballCondExpect G s β M ρ z
          (fun U ↦ ∫ y : Link4D Nc → G,
            Bad.indicator (fun _ ↦ (1 : ℝ)) y * K U y ∂(linkHaar4D G Nc)) W := by
  have hZ := ballCondPartition_pos G hs β M ρ z W
  have h := abs_setIntegral_kernel_sub_le G hs β (ballLinkPred M ρ z) hK hN hm' hmb hBad W
    hset
  unfold ballCondExpect
  rw [← sub_div, abs_div, abs_of_pos hZ, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h hZ.le

/-- **(4) `ballCondExpect_one`.** The ball mean of the constant `1` is `1`. -/
theorem ballCondExpect_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (ρ : ℕ)
    (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M ρ z (fun _ ↦ (1 : ℝ)) W = 1 := by
  have h := ballCondExpect_affine G hs β (r := ρ) z
    (continuous_const : Continuous fun _ : Link4D (cube4 M) → G ↦ (0 : ℝ)) 1 0 W
  simp only [mul_zero, add_zero, zero_mul] at h
  exact h

/-- **(4) `abs_ballCondExpect_kernel_sub_le_of_normalised`.** Under the hypothesis of (3), for
    `K` with `∫ K (U, y) dy = 1` at every `U`: the ball means of `∫ N dy` and of `∫ m' K dy`
    differ by at most `ε + C` times the ball mean of `∫ 1_Bad K dy`. -/
theorem abs_ballCondExpect_kernel_sub_le_of_normalised
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (ρ : ℕ)
    (z : Site4D (cube4 M)) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {K N : (Link4D (cube4 M) → G) → (Link4D Nc → G) → ℝ}
    (hK : Continuous (Function.uncurry K)) (hN : Continuous (Function.uncurry N))
    (hK1 : ∀ U : Link4D (cube4 M) → G, ∫ y : Link4D Nc → G, K U y ∂(linkHaar4D G Nc) = 1)
    {m' : (Link4D Nc → G) → ℝ} (hm' : Measurable m') {Bm : ℝ} (hmb : ∀ y, |m' y| ≤ Bm)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) {ε C : ℝ}
    (W : Link4D (cube4 M) → G)
    (hset : ∀ y : Link4D Nc → G,
      |(∫ u : Subtype (ballLinkPred M ρ z) → G,
            wilsonBoltzmann4D s β (patchLinks (ballLinkPred M ρ z) u W) *
              N (patchLinks (ballLinkPred M ρ z) u W) y
            ∂(Measure.pi fun _ : Subtype (ballLinkPred M ρ z) ↦ probHaar G)) -
          m' y * (∫ u : Subtype (ballLinkPred M ρ z) → G,
            wilsonBoltzmann4D s β (patchLinks (ballLinkPred M ρ z) u W) *
              K (patchLinks (ballLinkPred M ρ z) u W) y
            ∂(Measure.pi fun _ : Subtype (ballLinkPred M ρ z) ↦ probHaar G))| ≤
        (ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) y) *
          (∫ u : Subtype (ballLinkPred M ρ z) → G,
            wilsonBoltzmann4D s β (patchLinks (ballLinkPred M ρ z) u W) *
              K (patchLinks (ballLinkPred M ρ z) u W) y
            ∂(Measure.pi fun _ : Subtype (ballLinkPred M ρ z) ↦ probHaar G))) :
    |ballCondExpect G s β M ρ z
          (fun U ↦ ∫ y : Link4D Nc → G, N U y ∂(linkHaar4D G Nc)) W -
        ballCondExpect G s β M ρ z
          (fun U ↦ ∫ y : Link4D Nc → G, m' y * K U y ∂(linkHaar4D G Nc)) W| ≤
      ε + C * ballCondExpect G s β M ρ z
          (fun U ↦ ∫ y : Link4D Nc → G,
            Bad.indicator (fun _ ↦ (1 : ℝ)) y * K U y ∂(linkHaar4D G Nc)) W := by
  have h := abs_ballCondExpect_kernel_sub_le G hs β ρ z hK hN hm' hmb hBad W hset
  have e1 : (fun U : Link4D (cube4 M) → G ↦
      ∫ y : Link4D Nc → G, K U y ∂(linkHaar4D G Nc)) = fun _ ↦ (1 : ℝ) := funext hK1
  rw [e1, ballCondExpect_one G hs β ρ z W, mul_one] at h
  exact h

end

end Aperanton.BallMeansOfTwoIntegralsOverABlockFieldComparedAtEveryValueOfThatField4D
