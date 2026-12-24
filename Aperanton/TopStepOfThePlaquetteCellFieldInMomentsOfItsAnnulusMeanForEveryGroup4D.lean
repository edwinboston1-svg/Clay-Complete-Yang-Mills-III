/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D
import Aperanton.MomentsOfTheAnnulusMeanOfAFieldLessTheKernelMeanOfAFunctionOfTheBlockField4D
import Aperanton.WeightOfTheCoarseFieldsWithFewSmoothScreensUnderTheLawOfOneBlockStep4D
import Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D
import Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
import Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D

/-!
# The top step of the plaquette cell field in the moments of its annulus mean, every group

Namespace
`Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's mean `ymExpect4D` at the coupling `β` on a torus `cube4 M` with `M = 2 Nc` and even
`Nc`; the annulus mean `annulusCondCentred` of root 552 at the origin and the radius `R`; the
24-face cell field `plaqCubeCellField` of Wilson's plaquette function at the origin; the stapled
block kernel at the sharpness `a_ker β` and its kernel mean `kernelMean` (root 2357); the
one-rung conditional mean `stepSetCondExpect` over the non-tree links of a ball of blocks.

## What it proves

1. `siteInfDist_le_two_mul_fineBlock4D_add_one`: on a fine box with doubled sides the distance
   of two sites is at most twice the distance of their blocks plus one.
2. `readsTreeGaugeOn_of_gaugeInv_of_local`: a gauge-invariant function of the fine field that
   reads a set of links whose blocks lie in a region reads the tree-gauge values of the region.
3. `readsTreeGaugeOn_cellZero`: the cell field at the origin reads the tree-gauge values of
   every region that holds the blocks within one step of the block of the origin.
4. `ballLinkPred_of_regNonTreeLinkSet`: the non-tree links of the blocks within `ρ_c` of the
   block of the origin lie in the ball of the fine radius `ρ` when `2 ρ_c + 1 ≤ ρ`.
5. `cellRefPickup`: the one-rung mean of the cell field at the origin over the non-tree links
   of the blocks within `ρ_c`, at the coarse field `Vc` and the fine outside `1`;
   `measurable_cellRefPickup`, `abs_cellRefPickup_le` (its values lie in `[-1, 1]`).
6. `pairDeficit_le_of_mem_smoothScreenSet`: a coarse field of `smoothScreenSet` has its
   plaquette deficits on the collar of the screen at most the threshold.
7. `abs_cellMean_sub_cellRefPickup_le`: with the constants `D₀, A, r, c_gain, T_c, β_c` of
   `decay_by_selection` (root 1696): for `β ≥ β_c`, a thickness `n`, a number `J`, a radius
   `ρ_c` of blocks with `(2 ρ_c + 1) ^ 4 exp (-(c_gain β / 4)) ≤ 1 / 16` and
   `A β (2 ρ_c + 1) ^ 4 r ^ n ≤ 1 / 16`, a finite set `Q₀` of stride indices, each at least
   `3 (D₀ + 2)`, any two at least `2 (D₀ + 2)` apart, with `q (n + 9) + n + 4 ≤ ρ_c`: at
   EVERY coarse field `V`, every radius `ρ ≥ 2 ρ_c + 1` and every fine field `U`, the one-rung
   mean of the cell field over the ball of the radius `ρ` differs from `cellRefPickup V` by at
   most `2 (1 / 2) ^ J + 2 · 1_{V has fewer than 3 J + 1 smooth screens among Q₀}`.
8. `topStep_plaqCubeCellField_annulus_moments`: THE TOP STEP. Under the hypotheses of 7, with
   `g'` a bound of the numbers of cells of the screens of `Q₀`, `C_bad`, `c_bad` the constants
   of root 869 at `δ_w = T_c / 25`, `δ_f = δ_w / 512`: for every radius `R ≥ 2 ρ_c + 1`, every
   site field `ψ'` whose value at the origin is the kernel mean of `cellRefPickup`, and every
   `k ≥ 1`: Wilson's mean of `|annulus mean of the cell field - annulus mean of ψ'| ^ k` is at
   most `(8 (1 / 2) ^ J) ^ k + 2 · 8 ^ k (card Q₀ · g' · C_bad exp (-(c_bad β))) ^ k₁`,
   `k₁ = card Q₀ + 1 - (3 J + 1)`.
9. `card_screenCells_le`: the screen of the stride index `q` has at most
   `(2 (q (n + 9) + n + D₀ + 9) + 1) ^ 4` cells.
10. `canonScreens D₀ J`: the `6 J + 2` stride indices `3 (D₀ + 2) + 2 (D₀ + 2) i`;
    `canonRadius D₀ J n = (D₀ + 2) (12 J + 5) (n + 9) + n + 4`;
    `canonCells D₀ J n = (2 ((D₀ + 2) (12 J + 5) (n + 9) + n + D₀ + 9) + 1) ^ 4`.
11. `topStep_plaqCubeCellField_annulus_moments_canon`: THE TOP STEP WITH THE CANONICAL SCREENS:
    for `β ≥ β_c`, a thickness `n` and a number `J` with the two conditions of 7 at
    `ρ_c = canonRadius D₀ J n`, every `R ≥ 2 ρ_c + 1` and every `k ≥ 1`, the mean of 8 is at most
    `(8 (1 / 2) ^ J) ^ k + 2 · 8 ^ k ((6 J + 2) canonCells C_bad exp (-(c_bad β))) ^ (3 J + 2)`.

## The row

Root 1696 holds the pin of a one-rung mean under every change of the outside at explicit
conditions (`decay_by_selection`): `3 J + 1` stride groups with smooth collars give the
oscillation `2 B (1 / 2) ^ J`. Root 2349 selects the groups among the stride indices that are
smooth at the coarse field (`exists_screenFamily`); the set 1223ws passes a bound at the set
of the non-tree links of a ball of blocks to every larger set of fine links; root 2357 and the
set 1223ww turn a bound of the one-rung means at every coarse field and every outside into the
moments of the difference of two annulus means; the set 1223wt bounds Wilson's mean of the
kernel weight of the coarse fields with few smooth screens. Here these are composed for the
cell field of the moment clause. The screens are the INNERMOST candidates: their radius `ρ_c`
and their numbers of cells do not grow with the radius `R` of the annulus.

## The constant at the values its hypotheses force

With `J = ⌈4 log₂ R⌉ + 3` the first term is at most `R ^ (-4 k)`. With `Q₀` the `6 J + 2`
indices `3 (D₀ + 2) + 2 (D₀ + 2) i`: `ρ_c = (D₀ + 2) (12 J + 5) (n + 9) + n + 4`, a ball of the
radius `ρ_c + D₀ + 5` of blocks holds the cells of every screen, so `g' ≤ (2 ρ_c + 2 D₀ + 11) ^ 4`,
and `k₁ = 3 J + 2`: the second term is at most
`2 · 8 ^ k ((6 J + 2) g' C_bad exp (-(c_bad β))) ^ (3 J + 2)`. The thickness `n` is of the order
`log (β ρ_c)` (the condition with `r ^ n`), so `ρ_c` is of the order `log R · log (β log R)`:
the conditions on `ρ_c` hold for `β` large at every `R` with `log R` at most a multiple of
`β`, and `2 ρ_c + 1 ≤ R` holds for `R` above a multiple of `log β · log log β`. At
`log R ≤ c β` the second term is below `R ^ (-4 k)` once `(3 J + 2) c_bad β / 2 ≥ 4 k c β + 3 k`
and `(6 J + 2) g' C_bad ≤ exp (c_bad β / 2)`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), in the form of the moments of the annulus mean (the set 1223wu): the top step of the
cell field, at every radius above a multiple of `log β · log log β`. What the clause takes
after this module: the moments of the annulus mean of the kernel mean of `cellRefPickup` (the
rungs below the top), and the radii below that multiple.

## The controls

With `J = 0` the first term is `8 ^ k` and the statement follows from `|cell| ≤ 1`. With
`Q₀` empty and `J = 0` no coarse field has `1` smooth screen, `k₁ = 0` and the bound is
`8 ^ k + 2 · 8 ^ k`. The hypothesis `2 ρ_c + 1 ≤ R` is the one under which the ball of the
radius `R` holds the links of the reference pickup: at `R = 2 ρ_c` a block at the distance
`ρ_c` has sites at the distance `2 ρ_c + 1`.

## Domain of the theorems

`L` a compact connected simple Lie group with its carrier, `0 < a_ker ≤ 1 / (10 ^ 17 d ^ 2)`,
a torus `cube4 M` with `cube4 M μ = 2 Nc μ` and `Nc μ = 2 n' μ`, `β ≥ β_c`.
-/

set_option autoImplicit false

namespace Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D
open Aperanton.PointwiseCertificateOfTheScreenedContractionOfAConditionalMeanOnAClassTower4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
open Aperanton.OneRungMeanReadsTheTreeGaugeOfItsCollarAndStrideCutoffsLeaveInnerMeans4D
open Aperanton.OneRungShieldAtEveryOutsideWithScreensChosenByTheCoarseField4D
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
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
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
open Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D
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
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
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
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open MeasureTheory Filter
open Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D
open Aperanton.OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D
open Aperanton.MomentsOfTheAnnulusMeanOfAFieldLessTheKernelMeanOfAFunctionOfTheBlockField4D
open Aperanton.WeightOfTheCoarseFieldsWithFewSmoothScreensUnderTheLawOfOneBlockStep4D
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (decay_by_selection Pin)
open Aperanton.Peristrophe (abs_wilsonPlaq_le wilsonPlaq_one_pos)
open Aperanton.ContinuumO4Restoration4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D

/-! ## Section 1. Blocks and fine sites -/

/-- **(1) `siteInfDist_le_two_mul_fineBlock4D_add_one`.** On a fine box with doubled sides the
    distance of two sites is at most twice the distance of their blocks plus one. -/
theorem siteInfDist_le_two_mul_fineBlock4D_add_one
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x y : Site4D Nf) :
    siteInfDist x y ≤ 2 * siteInfDist (fineBlock4D hNf x) (fineBlock4D hNf y) + 1 := by
  obtain rfl : Nf = fun μ ↦ 2 * Nc μ := funext hNf
  have h := siteInfDist_le_two_mul_halfSite4D_add_one x y
  rw [← fineBlock4D_eq_halfSite4D x, ← fineBlock4D_eq_halfSite4D y] at h
  exact h

/-! ## Section 2. Gauge-invariant local functions read the tree gauge -/

/-- **(2) `readsTreeGaugeOn_of_gaugeInv_of_local`.** A gauge-invariant function of the fine
    field that reads a set `B` of links whose blocks lie in `Λ` reads the tree-gauge values of
    `Λ`. -/
theorem readsTreeGaugeOn_of_gaugeInv_of_local
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {f : (Link4D Nf → G) → ℝ}
    (hinv : ∀ (γ : Site4D Nf → G) (U : Link4D Nf → G), f (gaugeTransform4D γ U) = f U)
    {B : Link4D Nf → Prop}
    (hloc : ∀ U₁ U₂ : Link4D Nf → G, (∀ e, B e → U₁ e = U₂ e) → f U₁ = f U₂)
    (hB : ∀ e : Link4D Nf, B e → fineBlock4D hNf e.1 ∈ Λ) :
    ReadsTreeGaugeOn hNf Λ f := by
  intro U₁ U₂ hagree
  have hrec : ∀ U : Link4D Nf → G,
      f U = f (extendTreeOne (treeGaugeFixedNonTree hNf U)) := fun U ↦ by
    rw [← (treeGaugeFixedNonTree_props G hNf).2.2.2 U, hinv]
  rw [hrec U₁, hrec U₂]
  refine hloc _ _ fun e he ↦ ?_
  by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have h1 : extendTreeOne (treeGaugeFixedNonTree hNf U₁) e =
        treeGaugeFixedNonTree hNf U₁ ⟨e, hnt⟩ :=
      extendTreeOne_nonTree (treeGaugeFixedNonTree hNf U₁) ⟨e, hnt⟩
    have h2 : extendTreeOne (treeGaugeFixedNonTree hNf U₂) e =
        treeGaugeFixedNonTree hNf U₂ ⟨e, hnt⟩ :=
      extendTreeOne_nonTree (treeGaugeFixedNonTree hNf U₂) ⟨e, hnt⟩
    rw [h1, h2]
    exact hagree ⟨e, hnt⟩ (hB e he)
  · rw [extendTreeOne_tree _ hnt, extendTreeOne_tree _ hnt]

/-! ## Section 3. The cell field at the origin -/

/-- The cell field at the origin is continuous. -/
theorem continuous_cellZero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M] :
    Continuous (plaqCubeCellField (G := G) L.carrier.wilsonPlaq (0 : Site4D (cube4 M))) :=
  continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq 0

/-- The cell field at the origin has its values in `[-1, 1]`. -/
theorem abs_cellZero_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    (U : Link4D (cube4 M) → G) :
    |plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M)) U| ≤ 1 :=
  abs_plaqCubeCellField_le L.carrier.wilsonPlaq (abs_wilsonPlaq_le L.carrier)
    (wilsonPlaq_one_pos L.carrier) 0 U

/-- **(3) `readsTreeGaugeOn_cellZero`.** The cell field at the origin reads the tree-gauge
    values of every region that holds the blocks within one step of the block of the origin. -/
theorem readsTreeGaugeOn_cellZero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} [NeZero M] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, cube4 M μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (hΛ : ∀ z : Site4D Nc,
      siteInfDist (fineBlock4D hNf (0 : Site4D (cube4 M))) z ≤ 1 → z ∈ Λ) :
    ReadsTreeGaugeOn hNf Λ
      (plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M))) := by
  refine readsTreeGaugeOn_of_gaugeInv_of_local hNf Λ (B := ballLinkPred M 1 0) ?_ ?_ ?_
  · intro γ U
    unfold plaqCubeCellField
    simp only [plaquetteHolonomy4D_gaugeTransform, L.carrier.wilsonPlaq_conj]
  · intro U₁ U₂ h
    exact plaqCubeCellField_congr_ballLinkPred L.carrier.wilsonPlaq le_rfl 0 h
  · intro e he
    refine hΛ _ ?_
    have h1 := siteInfDist_fineBlock4D_le_half_add_one hNf (0 : Site4D (cube4 M)) e.1
    have h2 : siteInfDist (0 : Site4D (cube4 M)) e.1 ≤ 1 := he
    omega

/-- **(4) `ballLinkPred_of_regNonTreeLinkSet`.** The non-tree links of the blocks within `ρ_c`
    of the block of the origin lie in the ball of the fine radius `ρ` when `2 ρ_c + 1 ≤ ρ`. -/
theorem ballLinkPred_of_regNonTreeLinkSet
    {M : ℕ} [NeZero M] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, cube4 M μ = 2 * Nc μ) {ρ_c ρ : ℕ} (hρ : 2 * ρ_c + 1 ≤ ρ)
    (e : Link4D (cube4 M))
    (he : regNonTreeLinkSet hNf
      (concentricBlockBall4D (fineBlock4D hNf (0 : Site4D (cube4 M))) ρ_c) e) :
    ballLinkPred M ρ 0 e := by
  have hmem := he.2
  unfold concentricBlockBall4D at hmem
  rw [Finset.mem_filter] at hmem
  have h1 := siteInfDist_le_two_mul_fineBlock4D_add_one hNf (0 : Site4D (cube4 M)) e.1
  have h2 : siteInfDist (fineBlock4D hNf (0 : Site4D (cube4 M))) (fineBlock4D hNf e.1) ≤ ρ_c :=
    hmem.2
  change siteInfDist (0 : Site4D (cube4 M)) e.1 ≤ ρ
  omega

/-! ## Section 4. The reference pickup of the cell field -/

/-- **(5) `cellRefPickup`.** The one-rung mean of the cell field at the origin over the
    non-tree links of the blocks within `ρ_c` of the block of the origin, at the coarse field
    `Vc` and the fine outside `1`. -/
def cellRefPickup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} [NeZero M] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, cube4 M μ = 2 * Nc μ) (a β : ℝ) (ρ_c : ℕ)
    (Vc : Link4D Nc → G) : ℝ :=
  stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) L.carrier.wilsonPlaq a β
    (regNonTreeLinkSet hNf
      (concentricBlockBall4D (fineBlock4D hNf (0 : Site4D (cube4 M))) ρ_c))
    (plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M))) Vc (fun _ ↦ (1 : G))

/-- The reference pickup of the cell field is a measurable function of the coarse field. -/
theorem measurable_cellRefPickup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} [NeZero M] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, cube4 M μ = 2 * Nc μ) (a β : ℝ) (ρ_c : ℕ) :
    Measurable (cellRefPickup L hNf a β ρ_c) := by
  have hp := continuous_stepSetCondExpect_pair G (Nf := cube4 M) (Nc := Nc)
    L.carrier.continuous_wilsonPlaq a β
    (regNonTreeLinkSet hNf
      (concentricBlockBall4D (fineBlock4D hNf (0 : Site4D (cube4 M))) ρ_c))
    (continuous_cellZero L M)
  have hq : Continuous fun Vc : Link4D Nc → G ↦
      ((Vc, fun _ ↦ (1 : G)) : (Link4D Nc → G) × (Link4D (cube4 M) → G)) :=
    continuous_id.prodMk continuous_const
  exact (hp.comp hq).measurable

/-- The reference pickup of the cell field has its values in `[-1, 1]`. -/
theorem abs_cellRefPickup_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} [NeZero M] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, cube4 M μ = 2 * Nc μ) (a β : ℝ) (ρ_c : ℕ)
    (Vc : Link4D Nc → G) :
    |cellRefPickup L hNf a β ρ_c Vc| ≤ 1 :=
  abs_le.mpr (stepSetCondExpect_mem_Icc G L.carrier.continuous_wilsonPlaq a β
    (regNonTreeLinkSet hNf
      (concentricBlockBall4D (fineBlock4D hNf (0 : Site4D (cube4 M))) ρ_c))
    (continuous_cellZero L M).measurable (fun U ↦ abs_le.mp (abs_cellZero_le L M U)) Vc
    (fun _ ↦ (1 : G)))

/-! ## Section 5. The one-rung means of the cell field at every coarse field -/

/-- **(6) `pairDeficit_le_of_mem_smoothScreenSet`.** A coarse field of `smoothScreenSet` has
    its plaquette deficits on the collar of the screen at most the threshold. -/
theorem pairDeficit_le_of_mem_smoothScreenSet
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {z₀ : Site4D Nc} {n D₀ : ℕ} {T_c : ℝ} {q : ℕ} {Vc : Link4D Nc → G}
    (h : Vc ∈ smoothScreenSet L z₀ n D₀ T_c q) (p : Plaquette4D Nc)
    (hp : p.1 ∈ regCollarBlocks Nc (D₀ + 4)
      (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q))) :
    pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc p) ≤ T_c := by
  have h' : ∀ P_c : Plaquette4D Nc,
      P_c.1 ∈ regCollarBlocks Nc (D₀ + 4)
        (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q)) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := h
  exact h' p hp

/-- **(7) `abs_cellMean_sub_cellRefPickup_le`.** With the constants of `decay_by_selection`
    (root 1696): at EVERY coarse field `V`, every fine radius `ρ ≥ 2 ρ_c + 1` and every fine
    field `U`, the one-rung mean of the cell field at the origin over the ball of the radius
    `ρ` differs from the reference pickup at `V` by at most `2 (1 / 2) ^ J` plus twice the
    indicator of the coarse fields with fewer than `3 J + 1` smooth screens among `Q₀`. -/
theorem abs_cellMean_sub_cellRefPickup_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (A r c_gain T_c β_c : ℝ),
      0 < D₀ ∧ 0 < A ∧ 0 < r ∧ r < 1 ∧ 0 < c_gain ∧ 0 < T_c ∧ 1 ≤ β_c ∧
      ∀ {M : ℕ} [NeZero M] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
        (hNf : ∀ μ : Fin 4, cube4 M μ = 2 * Nc μ) {β : ℝ} (_hβ : β_c ≤ β)
        (n J ρ_c : ℕ) (Q₀ : Finset ℕ)
        (_hQ0 : ∀ q ∈ Q₀, 3 * (D₀ + 2) ≤ q)
        (_hQsep : ∀ q ∈ Q₀, ∀ q' ∈ Q₀, q < q' → q + 2 * (D₀ + 2) ≤ q')
        (_hρ : ∀ q ∈ Q₀, q * (n + 9) + n + 4 ≤ ρ_c)
        (_hcap : ((2 * ρ_c + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) ≤ 1 / 16)
        (_hmaster : A * β * ((2 * ρ_c + 1 : ℕ) : ℝ) ^ 4 * r ^ n ≤ 1 / 16)
        {ρ : ℕ} (_hρ' : 2 * ρ_c + 1 ≤ ρ)
        (V : Link4D Nc → G) (U : Link4D (cube4 M) → G),
        |stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (ballLinkPred M ρ 0)
              (plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M))) V U -
            cellRefPickup L hNf (a_ker * β) β ρ_c V| ≤
          2 * (1 / 2 : ℝ) ^ J +
            2 * (manySmoothScreens L (fineBlock4D hNf (0 : Site4D (cube4 M))) n D₀ T_c Q₀
              (3 * J + 1))ᶜ.indicator (fun _ ↦ (1 : ℝ)) V := by
  obtain ⟨D₀, A, r, c_gain, T_c, β_c, hD₀, hA, hr, hr1, hc_gain, hT_pos, hβ_c, hpin⟩ :=
    decay_by_selection L ha_pos ha_max
  refine ⟨D₀, A, r, c_gain, T_c, β_c, hD₀, hA, hr, hr1, hc_gain, hT_pos, hβ_c, ?_⟩
  intro M _ Nc _ hNf β hβ n J ρ_c Q₀ hQ0 hQsep hρ hcap hmaster ρ hρ' V U
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hE := stepSetCondExpect_mem_Icc G hs (a_ker * β) β (ballLinkPred M ρ 0)
    (continuous_cellZero L M).measurable (fun U' ↦ abs_le.mp (abs_cellZero_le L M U')) V U
  have hm := abs_le.mp (abs_cellRefPickup_le L hNf (a_ker * β) β ρ_c V)
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  by_cases hV : V ∈ manySmoothScreens L (fineBlock4D hNf (0 : Site4D (cube4 M))) n D₀ T_c Q₀
      (3 * J + 1)
  · have hind : (manySmoothScreens L (fineBlock4D hNf (0 : Site4D (cube4 M))) n D₀ T_c Q₀
        (3 * J + 1))ᶜ.indicator (fun _ ↦ (1 : ℝ)) V = 0 :=
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hV) _
    rw [hind, mul_zero, add_zero]
    obtain ⟨Q, hQs, hQc, hQ⟩ := hV
    obtain ⟨qf, hqf0, hqfstep, hqfmem⟩ := exists_screenFamily D₀ Q
      (fun q hq ↦ hQ0 q (hQs hq)) (fun q hq q' hq' h ↦ hQsep q (hQs hq) q' (hQs hq') h)
    have hmemQ : ∀ i < 3 * J + 1, qf i ∈ Q := fun i hi ↦ hqfmem i (by omega)
    have hpinV := hpin hNf (fineBlock4D hNf (0 : Site4D (cube4 M))) hβ n ρ_c J qf
      (by omega) (fun j' ↦ by have := hqfstep j'; omega)
      (fun i hi ↦ hρ (qf i) (hQs (hmemQ i hi))) hcap hmaster V
      (fun i hi p hp ↦
        pairDeficit_le_of_mem_smoothScreenSet L (hQ (qf i) (hmemQ i hi)) p hp)
      0 (Nat.zero_le _)
    have hreads : ReadsTreeGaugeOn hNf
        (concentricBlockBall4D (fineBlock4D hNf (0 : Site4D (cube4 M))) (0 + 3))
        (plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M))) :=
      readsTreeGaugeOn_cellZero L hNf _ fun z hz ↦ by
        unfold concentricBlockBall4D
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ z, hz.trans (by norm_num)⟩
    have h₀ : ∀ U' : Link4D (cube4 M) → G,
        |stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf
              (concentricBlockBall4D (fineBlock4D hNf (0 : Site4D (cube4 M))) ρ_c))
            (plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M))) V U' -
          cellRefPickup L hNf (a_ker * β) β ρ_c V| ≤ 2 * (1 / 2 : ℝ) ^ J := by
      intro U'
      have h := hpinV
        (regNonTreeLinkSet hNf
          (concentricBlockBall4D (fineBlock4D hNf (0 : Site4D (cube4 M))) ρ_c))
        (fun e he ↦ he) (plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M)))
        (continuous_cellZero L M).measurable (abs_cellZero_le L M) hreads U'
        (fun _ ↦ (1 : G))
      rw [mul_one] at h
      exact h
    exact abs_stepSetCondExpect_sub_le_of_subset G hs (a_ker * β) β
      (regNonTreeLinkSet hNf
        (concentricBlockBall4D (fineBlock4D hNf (0 : Site4D (cube4 M))) ρ_c))
      (ballLinkPred M ρ 0)
      (fun e he ↦ ballLinkPred_of_regNonTreeLinkSet hNf hρ' e he)
      (continuous_cellZero L M).measurable (abs_cellZero_le L M) V h₀ U
  · have hind : (manySmoothScreens L (fineBlock4D hNf (0 : Site4D (cube4 M))) n D₀ T_c Q₀
        (3 * J + 1))ᶜ.indicator (fun _ ↦ (1 : ℝ)) V = 1 :=
      Set.indicator_of_mem (Set.mem_compl hV) _
    rw [hind, mul_one, abs_le]
    constructor <;> linarith [hE.1, hE.2, hm.1, hm.2, hpow]

/-! ## Section 6. The top step -/

/-- **(8) `topStep_plaqCubeCellField_annulus_moments`.** THE TOP STEP OF THE CELL FIELD IN THE
    MOMENTS OF ITS ANNULUS MEAN: under the hypotheses of (7), for every radius
    `R ≥ 2 ρ_c + 1`, every site field `ψ'` whose value at the origin is the kernel mean of the
    reference pickup, and every `k ≥ 1`, Wilson's mean of the `k`-th power of the difference
    of the annulus means of the cell field and of `ψ'` is at most `(8 (1 / 2) ^ J) ^ k` plus
    `2 · 8 ^ k` times the bound of the weight of the coarse fields with fewer than `3 J + 1`
    smooth screens among `Q₀`. -/
theorem topStep_plaqCubeCellField_annulus_moments
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (A r c_gain β_c C_bad c_bad : ℝ),
      0 < D₀ ∧ 0 < A ∧ 0 < r ∧ r < 1 ∧ 0 < c_gain ∧ 1 ≤ β_c ∧ 0 < C_bad ∧ 0 < c_bad ∧
      ∀ {M : ℕ} [NeZero M] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
        (hNf : ∀ μ : Fin 4, cube4 M μ = 2 * Nc μ) (n' : Fin 4 → ℕ)
        (_hn' : ∀ μ, Nc μ = 2 * n' μ) {β : ℝ} (_hβ : β_c ≤ β)
        (n J ρ_c : ℕ) (Q₀ : Finset ℕ)
        (_hQ0 : ∀ q ∈ Q₀, 3 * (D₀ + 2) ≤ q)
        (_hQsep : ∀ q ∈ Q₀, ∀ q' ∈ Q₀, q < q' → q + 2 * (D₀ + 2) ≤ q')
        (_hρ : ∀ q ∈ Q₀, q * (n + 9) + n + 4 ≤ ρ_c)
        (_hcap : ((2 * ρ_c + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) ≤ 1 / 16)
        (_hmaster : A * β * ((2 * ρ_c + 1 : ℕ) : ℝ) ^ 4 * r ^ n ≤ 1 / 16)
        {g' : ℕ}
        (_hg' : ∀ q ∈ Q₀,
          (screenCells (fineBlock4D hNf (0 : Site4D (cube4 M))) n D₀ q).card ≤ g')
        {R : ℕ} (_hR : 2 * ρ_c + 1 ≤ R)
        {ψ' : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
        (_hψ' : ψ' 0 = kernelMean G (Nf := cube4 M) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) (cellRefPickup L hNf (a_ker * β) β ρ_c))
        {k : ℕ} (_hk : 1 ≤ k),
        ymExpect4D G L.carrier.wilsonPlaq β (cube4 M)
            (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq β M R
                (plaqCubeCellField L.carrier.wilsonPlaq) 0 U -
              annulusCondCentred G L.carrier.wilsonPlaq β M R ψ' 0 U| ^ k) ≤
          (4 * (2 * (1 / 2 : ℝ) ^ J)) ^ k +
            2 * (4 * 2) ^ k *
              (((Q₀.card * g' : ℕ) : ℝ) ^ (Q₀.card + 1 - (3 * J + 1)) *
                (C_bad * Real.exp (-c_bad * β)) ^ (Q₀.card + 1 - (3 * J + 1))) := by
  obtain ⟨D₀, A, r, c_gain, T_c, β_c, hD₀, hA, hr, hr1, hc_gain, hT_pos, hβ_c, hstep⟩ :=
    abs_cellMean_sub_cellRefPickup_le L ha_pos ha_max
  have hδw : (0 : ℝ) < T_c / 25 := by positivity
  have hδf : (0 : ℝ) < T_c / 25 / 512 := by positivity
  have h512 : 512 * (T_c / 25 / 512) ≤ T_c / 25 := le_of_eq (by ring)
  have hT : 64 * (T_c / 25 / 512) + 24 * (T_c / 25) ≤ T_c := by
    have h0 : 64 * (T_c / 25 / 512) + 24 * (T_c / 25) = T_c * (193 / 200) := by ring
    rw [h0]
    linarith
  obtain ⟨C_bad, c_bad, hC_bad, hc_bad, hweight⟩ :=
    ymExpect4D_kernelMean_fewSmoothScreens_le_of_double L ha_pos hδf hδw h512
  refine ⟨D₀, A, r, c_gain, β_c, C_bad, c_bad, hD₀, hA, hr, hr1, hc_gain, hβ_c, hC_bad,
    hc_bad, ?_⟩
  intro M _ Nc _ hNf n' hn' β hβ n J ρ_c Q₀ hQ0 hQsep hρ hcap hmaster g' hg' R hR ψ' hψ' k hk
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hdet : ∀ (j : Fin R) (V : Link4D Nc → G) (U : Link4D (cube4 M) → G),
      |stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (ballLinkPred M (R + j.1) 0)
            (plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M))) V U -
          cellRefPickup L hNf (a_ker * β) β ρ_c V| ≤
        2 * (1 / 2 : ℝ) ^ J +
          2 * (manySmoothScreens L (fineBlock4D hNf (0 : Site4D (cube4 M))) n D₀ T_c Q₀
            (3 * J + 1))ᶜ.indicator (fun _ ↦ (1 : ℝ)) V :=
    fun j V U ↦ hstep hNf hβ n J ρ_c Q₀ hQ0 hQsep hρ hcap hmaster
      (by omega : 2 * ρ_c + 1 ≤ R + j.1) V U
  have hε : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ J := by positivity
  have hww := ymExpect4D_abs_annulusCondCentred_sub_pow_le G hs (a_ker * β) β
    (R := R) (by omega) (continuous_cellZero L M) (abs_cellZero_le L M)
    (measurable_cellRefPickup L hNf (a_ker * β) β ρ_c)
    (abs_cellRefPickup_le L hNf (a_ker * β) β ρ_c)
    (measurableSet_manySmoothScreens L (fineBlock4D hNf (0 : Site4D (cube4 M))) n D₀ T_c Q₀
      (3 * J + 1)).compl
    hε (by norm_num : (0 : ℝ) ≤ 2)
    (ψ := plaqCubeCellField L.carrier.wilsonPlaq) (ψ' := ψ') rfl hψ' hdet hk
  have hwt := hweight Nc n' hn' (cube4 M) hNf (hβ_c.trans hβ) hT
    (fineBlock4D hNf (0 : Site4D (cube4 M))) n D₀ Q₀ hQsep hg' (3 * J + 1)
  have h2 : (0 : ℝ) ≤ 2 * (4 * 2) ^ k := by positivity
  have h3 := mul_le_mul_of_nonneg_left hwt h2
  exact hww.trans (add_le_add le_rfl h3)

/-! ## Section 7. The canonical screens -/

/-- **(9) `card_screenCells_le`.** The screen of the stride index `q` has at most
    `(2 (q (n + 9) + n + D₀ + 9) + 1) ^ 4` cells. -/
theorem card_screenCells_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n D₀ q : ℕ) :
    (screenCells z₀ n D₀ q).card ≤ (2 * (q * (n + 9) + n + D₀ + 9) + 1) ^ 4 := by
  refine (Finset.card_le_card ?_).trans
    (card_siteInfBall_le Nc (q * (n + 9) + n + D₀ + 9) z₀)
  intro w hw
  obtain ⟨_, x, hx, hwx⟩ := Finset.mem_filter.mp hw
  obtain ⟨_, y, hy, hxy⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, z, hz, hyz⟩ := Finset.mem_filter.mp hy
  have hd : siteInfDist z₀ z ≤ q * (n + 9) + (n + 1) := (Finset.mem_filter.mp hz).2.2
  have t1 := siteInfDist_triangle z₀ z y
  have t2 := siteInfDist_triangle z₀ y x
  have t3 := siteInfDist_triangle z₀ x w
  rw [siteInfDist_symm z y] at t1
  rw [siteInfDist_symm y x] at t2
  rw [siteInfDist_symm x w] at t3
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
  omega

/-- **(10) `canonScreens`.** The canonical set of stride indices:
    `3 (D₀ + 2) + 2 (D₀ + 2) i`, `i < 6 J + 2`. -/
def canonScreens (D₀ J : ℕ) : Finset ℕ :=
  (Finset.range (6 * J + 2)).image fun i ↦ 3 * (D₀ + 2) + 2 * (D₀ + 2) * i

/-- The radius of blocks that holds the canonical screens of the thickness `n`. -/
def canonRadius (D₀ J n : ℕ) : ℕ := (D₀ + 2) * (12 * J + 5) * (n + 9) + n + 4

/-- A bound of the number of cells of a canonical screen of the thickness `n`. -/
def canonCells (D₀ J n : ℕ) : ℕ :=
  (2 * ((D₀ + 2) * (12 * J + 5) * (n + 9) + n + D₀ + 9) + 1) ^ 4

theorem card_canonScreens (D₀ J : ℕ) : (canonScreens D₀ J).card = 6 * J + 2 := by
  have hinj : Function.Injective (fun i : ℕ ↦ 3 * (D₀ + 2) + 2 * (D₀ + 2) * i) := by
    intro i j h
    have h' : 2 * (D₀ + 2) * i = 2 * (D₀ + 2) * j := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h'
  unfold canonScreens
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem mem_canonScreens {D₀ J q : ℕ} (hq : q ∈ canonScreens D₀ J) :
    ∃ i < 6 * J + 2, q = 3 * (D₀ + 2) + 2 * (D₀ + 2) * i := by
  unfold canonScreens at hq
  obtain ⟨i, hi, hiq⟩ := Finset.mem_image.mp hq
  exact ⟨i, Finset.mem_range.mp hi, hiq.symm⟩

theorem canonScreens_ge {D₀ J q : ℕ} (hq : q ∈ canonScreens D₀ J) : 3 * (D₀ + 2) ≤ q := by
  obtain ⟨i, _, hiq⟩ := mem_canonScreens hq
  rw [hiq]
  exact Nat.le_add_right _ _

theorem canonScreens_sep {D₀ J q q' : ℕ} (hq : q ∈ canonScreens D₀ J)
    (hq' : q' ∈ canonScreens D₀ J) (h : q < q') : q + 2 * (D₀ + 2) ≤ q' := by
  obtain ⟨i, _, hiq⟩ := mem_canonScreens hq
  obtain ⟨i', _, hiq'⟩ := mem_canonScreens hq'
  rw [hiq, hiq'] at h
  have h1 : 2 * (D₀ + 2) * i < 2 * (D₀ + 2) * i' := Nat.lt_of_add_lt_add_left h
  have h2 : i < i' := Nat.lt_of_mul_lt_mul_left h1
  have h3 : 2 * (D₀ + 2) * (i + 1) ≤ 2 * (D₀ + 2) * i' := Nat.mul_le_mul_left _ h2
  have h4 : 2 * (D₀ + 2) * (i + 1) = 2 * (D₀ + 2) * i + 2 * (D₀ + 2) := by ring
  rw [hiq, hiq']
  omega

theorem canonScreens_le {D₀ J q : ℕ} (hq : q ∈ canonScreens D₀ J) :
    q ≤ (D₀ + 2) * (12 * J + 5) := by
  obtain ⟨i, hi, hiq⟩ := mem_canonScreens hq
  have h1 : 2 * (D₀ + 2) * i ≤ 2 * (D₀ + 2) * (6 * J + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 3 * (D₀ + 2) + 2 * (D₀ + 2) * (6 * J + 1) = (D₀ + 2) * (12 * J + 5) := by ring
  rw [hiq]
  omega

theorem canonScreens_radius {D₀ J q : ℕ} (hq : q ∈ canonScreens D₀ J) (n : ℕ) :
    q * (n + 9) + n + 4 ≤ canonRadius D₀ J n := by
  have h := Nat.mul_le_mul_right (n + 9) (canonScreens_le hq)
  unfold canonRadius
  omega

theorem card_screenCells_canon_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) {D₀ J q : ℕ} (hq : q ∈ canonScreens D₀ J) :
    (screenCells z₀ n D₀ q).card ≤ canonCells D₀ J n := by
  refine (card_screenCells_le z₀ n D₀ q).trans ?_
  have h := Nat.mul_le_mul_right (n + 9) (canonScreens_le hq)
  unfold canonCells
  exact Nat.pow_le_pow_left (by omega) 4

/-- **(11) `topStep_plaqCubeCellField_annulus_moments_canon`.** THE TOP STEP WITH THE
    CANONICAL SCREENS: for a thickness `n` and a number `J` with the two conditions of (7) at
    the radius `canonRadius D₀ J n`, every `R` with `2 canonRadius + 1 ≤ R` and every `k ≥ 1`,
    Wilson's mean of the `k`-th power of the difference of the annulus means of the cell field
    and of `ψ'` is at most
    `(8 (1 / 2) ^ J) ^ k + 2 · 8 ^ k ((6 J + 2) canonCells C_bad exp (-(c_bad β))) ^ (3 J + 2)`. -/
theorem topStep_plaqCubeCellField_annulus_moments_canon
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (A r c_gain β_c C_bad c_bad : ℝ),
      0 < D₀ ∧ 0 < A ∧ 0 < r ∧ r < 1 ∧ 0 < c_gain ∧ 1 ≤ β_c ∧ 0 < C_bad ∧ 0 < c_bad ∧
      ∀ {M : ℕ} [NeZero M] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
        (hNf : ∀ μ : Fin 4, cube4 M μ = 2 * Nc μ) (n' : Fin 4 → ℕ)
        (_hn' : ∀ μ, Nc μ = 2 * n' μ) {β : ℝ} (_hβ : β_c ≤ β) (n J : ℕ)
        (_hcap : ((2 * canonRadius D₀ J n + 1 : ℕ) : ℝ) ^ 4 *
          Real.exp (-(c_gain * β / 4)) ≤ 1 / 16)
        (_hmaster : A * β * ((2 * canonRadius D₀ J n + 1 : ℕ) : ℝ) ^ 4 * r ^ n ≤ 1 / 16)
        {R : ℕ} (_hR : 2 * canonRadius D₀ J n + 1 ≤ R)
        {ψ' : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
        (_hψ' : ψ' 0 = kernelMean G (Nf := cube4 M) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) (cellRefPickup L hNf (a_ker * β) β (canonRadius D₀ J n)))
        {k : ℕ} (_hk : 1 ≤ k),
        ymExpect4D G L.carrier.wilsonPlaq β (cube4 M)
            (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq β M R
                (plaqCubeCellField L.carrier.wilsonPlaq) 0 U -
              annulusCondCentred G L.carrier.wilsonPlaq β M R ψ' 0 U| ^ k) ≤
          (4 * (2 * (1 / 2 : ℝ) ^ J)) ^ k +
            2 * (4 * 2) ^ k *
              ((((6 * J + 2) * canonCells D₀ J n : ℕ) : ℝ) ^ (3 * J + 2) *
                (C_bad * Real.exp (-c_bad * β)) ^ (3 * J + 2)) := by
  obtain ⟨D₀, A, r, c_gain, β_c, C_bad, c_bad, hD₀, hA, hr, hr1, hc_gain, hβ_c, hC_bad,
    hc_bad, htop⟩ := topStep_plaqCubeCellField_annulus_moments L ha_pos ha_max
  refine ⟨D₀, A, r, c_gain, β_c, C_bad, c_bad, hD₀, hA, hr, hr1, hc_gain, hβ_c, hC_bad,
    hc_bad, ?_⟩
  intro M _ Nc _ hNf n' hn' β hβ n J hcap hmaster R hR ψ' hψ' k hk
  have hcells : ∀ q ∈ canonScreens D₀ J,
      (screenCells (fineBlock4D hNf (0 : Site4D (cube4 M))) n D₀ q).card ≤
        canonCells D₀ J n :=
    fun q hq ↦ card_screenCells_canon_le (fineBlock4D hNf (0 : Site4D (cube4 M))) n hq
  have h := htop hNf n' hn' hβ n J (canonRadius D₀ J n) (canonScreens D₀ J)
    (fun q hq ↦ canonScreens_ge hq) (fun q hq q' hq' hlt ↦ canonScreens_sep hq hq' hlt)
    (fun q hq ↦ canonScreens_radius hq n) hcap hmaster hcells hR hψ' hk
  rw [card_canonScreens] at h
  have he : 6 * J + 2 + 1 - (3 * J + 1) = 3 * J + 2 := by omega
  rw [he] at h
  exact h

end

end Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
