/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConditionalMeansOfTheCorrectedCellFieldOverTheFinestLevelAreOneRungMeans4D
import Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
import Aperanton.OneRungNestedSetsClassTower4D

/-!
# The ball mean of a field against the block-kernel mean of its one-rung means

Namespace `Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's conditional mean over a ball `ballCondExpect` and Wilson's mean `ymExpect4D` on the
torus `cube4 M`; the stapled block kernel `stapledBlockKer` from the fine torus to any coarse
lattice `Nc`, at a sharpness `a`; the one-rung conditional mean `stepSetCondExpect` over the
links of the ball at a coarse field; the annulus mean `annulusCondCentred` and the event
`softGoodExteriorEvent` of root 887.

## What it proves

1. `kernelMean`: the mean under the block kernel at the fine field `U` of a function of the
   coarse field. `continuous_kernelMean_of_bdd`: the kernel mean of a bounded integrand that is
   continuous in the fine field and measurable in the coarse field is continuous.
   `abs_kernelMean_le_of_abs_le_add_indicator`: a kernel mean of a function `D` of the coarse
   field with `|D| ≤ ε + C 1_Bad` is at most `ε` plus `C` times the kernel weight of `Bad`.
   `integrable_stapledBlockKer_mul_of_bdd`, `continuous_kernelMean`,
   `continuous_kernelMean_indicator`, `continuous_kernelMean_stepSetCondExpect`,
   `abs_kernelMean_stepSetCondExpect_sub_kernelMean_le`: the integrability, the continuity
   and the bound at one fine field that the ball statements use.
2. `integral_weight_mul_kernelMean_stepSetCondExpect`: THE FIBRE IDENTITY, for any decidable
   set `S` of fine links and any outside `W`: the integral over the links of `S` of Wilson's
   weight times the kernel mean of the one-rung mean of `Φ` over `S` is the integral of
   Wilson's weight times `Φ`.
3. `ballCondExpect_eq_ballCondExpect_kernelMean_stepSetCondExpect`: THE BALL MEAN THROUGH THE
   BLOCK FIELD. For a continuous `Φ`, every radius and every outside: the ball mean of `Φ` is
   the ball mean of `U ↦ ∫ stapledBlockKer(U, V) · (the one-rung mean of Φ over the ball's
   links at the coarse field V and the outside U) dV`.
4. `abs_ballCondExpect_sub_kernelMean_le`: THE BALL MEAN OF `Φ` AGAINST THE KERNEL MEAN OF A
   FUNCTION OF THE COARSE FIELD. If at EVERY coarse field `V` and every outside `U` the
   one-rung mean of `Φ` over the ball's links is within `ε + C 1_Bad (V)` of `m V`, then at
   every outside `W`
   `|ballCondExpect Φ W - ballCondExpect (kernelMean m) W| ≤ ε + C ballCondExpect (kernelMean
   1_Bad) W`.
5. `abs_ymExpect4D_sub_kernelMean_le`: the same for Wilson's means:
   `|E Φ - E (kernelMean m)| ≤ ε + C E (kernelMean 1_Bad)`.
6. `abs_annulusCondCentred_sub_le_on_softEvent`: THE ANNULUS MEANS. For two site fields with
   the values `Φ` and `kernelMean m` at the origin, under the hypothesis of 4 at the radii
   `R + j`, `j < R`: at every configuration of `softGoodExteriorEvent` for the cutoff
   `1 - kernelMean 1_Bad` at the level `t`, the two annulus means differ by at most
   `2 ε + C (t + E (kernelMean 1_Bad))`.

## The row

Roots 2275, 2276, 2281, 2286 carry the annulus mean of a field onto a ladder through the
pyramid's conditional mean, which holds the coarsest field and the coarser exteriors fixed; a
bound of a level difference at every point of the ladder is then asked at coarse exteriors of
any kind. Here the top step is split off on the fine field alone: the field less the kernel
mean of a function `m` of the block field. Its ball mean is bounded at every fine outside by
the ball mean of the kernel weight of the coarse fields at which the one-rung mean of the
field is not within `ε` of `m`; on the event of root 887 for that weight this is at most `t`
by the definition of the event, and the complement of the event weighs at most `R / t` times
Wilson's mean of the weight (root 887). What is left is the annulus mean of `kernelMean m`,
the kernel mean of a function of the block field.

## The constant at the values its hypotheses force

No constant of the lattice enters. With `ε = (b₀ - a₀) rate ^ K` and `C = b₀ - a₀` from the
shield of the set 1223wq (the coarse fields with fewer than `K` smooth screens as `Bad`), and
`t = 1 / (a C + 1)`: `a (2 ε + C t) ≤ 2 a ε + 1`, so the exponent of the moment clause moves
by at most `2 a ε + 1 + a C E(kernelMean 1_Bad)`. The complement of the event weighs at most
`R (a C + 1) E(kernelMean 1_Bad)`: a bound `exp (-(κ R))` of it asks a weight of `Bad` of that
order, which a set `Bad` defined by `N` screens has when `N` is of the order `R / β`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), in the form of the bundle `CoverSubExpMGFLayer2AHyp`, whose event is existential: the
top step of the cell field.

## The controls

With `Bad` empty, statement 4 reads `|ballCondExpect Φ W - ballCondExpect (kernelMean m) W| ≤
ε`. With `m` the constant `c` and `Bad` the whole space it reads `|ballCondExpect Φ W - c| ≤
ε + C` under `|one-rung mean - c| ≤ ε + C`. The hypothesis of 4 is asked at every outside `U`
of the one-rung mean: at one outside alone the fibre identity does not give the bound.

## Domain of the theorems

Every compact second-countable Hausdorff group with its Haar measure, every continuous `s`,
every sharpness and coupling, every torus `cube4 M`, every coarse lattice `Nc`.
-/

set_option autoImplicit false

namespace Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D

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

/-! ## Section 1. The kernel mean of a function of the coarse field -/

/-- The mean under the block kernel at the fine field `U` of a function `m` of the coarse
    field. -/
def kernelMean (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ)
    (m : (Link4D Nc → G) → ℝ) (U : Link4D Nf → G) : ℝ :=
  ∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * m V
    ∂(linkHaar4D G Nc)

/-- The kernel mean of a bounded integrand that is continuous in the fine field and
    measurable in the coarse field is continuous in the fine field. -/
theorem continuous_kernelMean_of_bdd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {D : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} {B : ℝ}
    (hDc : ∀ V, Continuous fun U ↦ D U V) (hDm : ∀ U, Measurable (D U))
    (hDb : ∀ U V, |D U V| ≤ B) :
    Continuous fun U : Link4D Nf → G ↦
      ∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * D U V
        ∂(linkHaar4D G Nc) := by
  have hprob : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
  have hkc := continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a
  obtain ⟨Ck, hCk⟩ := isCompact_univ.exists_bound_of_continuousOn hkc.continuousOn
  have hk : ∀ (U : Link4D Nf → G) (V : Link4D Nc → G),
      |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V| ≤ Ck := fun U V ↦ by
    have h1 := hCk (U, V) (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h1
    exact h1
  have hCk0 : 0 ≤ Ck := (abs_nonneg _).trans (hk (fun _ ↦ 1) (fun _ ↦ 1))
  refine continuous_of_dominated (bound := fun _ ↦ Ck * B) (fun U ↦ ?_) (fun U ↦ ?_)
    (integrable_const _) (Eventually.of_forall fun V ↦ ?_)
  · exact (((hkc.comp (continuous_const.prodMk continuous_id)).measurable).mul
      (hDm U)).aestronglyMeasurable
  · refine Eventually.of_forall fun V ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hk U V) (hDb U V) (abs_nonneg _) hCk0
  · exact (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul (hDc V)

/-- A kernel mean of a function with `|D| ≤ ε + C 1_Bad` is at most `ε` plus `C` times the
    kernel weight of `Bad`. -/
theorem abs_kernelMean_le_of_abs_le_add_indicator
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G)
    {D : (Link4D Nc → G) → ℝ} (hDm : Measurable D)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) {ε C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ V, |D V| ≤ ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) V) :
    |∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * D V
        ∂(linkHaar4D G Nc)| ≤
      ε + C * ∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        Bad.indicator (fun _ ↦ (1 : ℝ)) V ∂(linkHaar4D G Nc) := by
  have hprob : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
  have hkc : Continuous fun V : Link4D Nc → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_const.prodMk continuous_id)
  have hk0 : ∀ V : Link4D Nc → G, 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    fun V ↦ (stapledBlockKer_pos G hs a U V).le
  have hki : Integrable (fun V : Link4D Nc → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) (linkHaar4D G Nc) :=
    hkc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_m : Measurable (Bad.indicator fun _ : Link4D Nc → G ↦ (1 : ℝ)) :=
    measurable_const.indicator hBad
  have hind01 : ∀ V : Link4D Nc → G, 0 ≤ Bad.indicator (fun _ ↦ (1 : ℝ)) V ∧
      Bad.indicator (fun _ ↦ (1 : ℝ)) V ≤ 1 := fun V ↦ by
    by_cases hV : V ∈ Bad
    · rw [Set.indicator_of_mem hV]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem hV]
      exact ⟨le_rfl, zero_le_one⟩
  have hint : ∀ {f : (Link4D Nc → G) → ℝ} {Bf : ℝ}, Measurable f → (∀ V, |f V| ≤ Bf) →
      Integrable (fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * f V) (linkHaar4D G Nc) := by
    intro f Bf hf hfb
    refine Integrable.mono' (hki.mul_const Bf) (hkc.measurable.mul hf).aestronglyMeasurable
      (Eventually.of_forall fun V ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 V)]
    exact mul_le_mul_of_nonneg_left (hfb V) (hk0 V)
  have hDb : ∀ V, |D V| ≤ ε + C := fun V ↦ by
    have h1 := mul_le_of_le_one_right hC (hind01 V).2
    linarith [hD V]
  have hindb : ∀ V : Link4D Nc → G, |Bad.indicator (fun _ ↦ (1 : ℝ)) V| ≤ 1 := fun V ↦ by
    rw [abs_of_nonneg (hind01 V).1]
    exact (hind01 V).2
  have hi1 := hint hDm hDb
  have hi2 := hint hind_m hindb
  have hi3 : Integrable (fun V : Link4D Nc → G ↦
      ε * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V +
        C * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          Bad.indicator (fun _ ↦ (1 : ℝ)) V)) (linkHaar4D G Nc) :=
    (hki.const_mul ε).add (hi2.const_mul C)
  have hle : ∫ V : Link4D Nc → G,
        |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * D V| ∂(linkHaar4D G Nc) ≤
      ∫ V : Link4D Nc → G, (ε * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V +
        C * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          Bad.indicator (fun _ ↦ (1 : ℝ)) V)) ∂(linkHaar4D G Nc) := by
    refine integral_mono hi1.abs hi3 fun V ↦ ?_
    change |stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * D V| ≤
      ε * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V +
        C * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          Bad.indicator (fun _ ↦ (1 : ℝ)) V)
    rw [abs_mul, abs_of_nonneg (hk0 V)]
    have h1 := mul_le_mul_of_nonneg_left (hD V) (hk0 V)
    linarith
  have heq : ∫ V : Link4D Nc → G, (ε * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V +
        C * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          Bad.indicator (fun _ ↦ (1 : ℝ)) V)) ∂(linkHaar4D G Nc) =
      ε + C * ∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        Bad.indicator (fun _ ↦ (1 : ℝ)) V ∂(linkHaar4D G Nc) := by
    rw [integral_add (hki.const_mul ε) (hi2.const_mul C), integral_const_mul,
      integral_const_mul, integral_stapledBlockKer G hs a U, mul_one]
  exact abs_integral_le_integral_abs.trans (hle.trans heq.le)

/-! ## Section 2. The fibre identity -/

/-- A patch of the links of a set is continuous in the patched values. -/
theorem continuous_patch_of_set {G : Type*} [TopologicalSpace G] {N : Fin 4 → ℕ}
    (S : Link4D N → Prop) [DecidablePred S] (W : Link4D N → G) :
    Continuous fun u : Subtype S → G ↦ patchLinks S u W := by
  refine continuous_pi fun e ↦ ?_
  by_cases he : S e
  · have h1 : (fun u : Subtype S → G ↦ patchLinks S u W e) = fun u ↦ u ⟨e, he⟩ :=
      funext fun u ↦ patchLinks_of_pos S u W he
    rw [h1]
    exact continuous_apply (⟨e, he⟩ : Subtype S)
  · have h2 : (fun u : Subtype S → G ↦ patchLinks S u W e) = fun _ ↦ W e :=
      funext fun u ↦ patchLinks_of_neg S u W he
    rw [h2]
    exact continuous_const

/-- **THE FIBRE IDENTITY.** For a decidable set `S` of fine links, a continuous `Φ` and an
    outside `W`: the integral over the links of `S` of Wilson's weight times the kernel mean of
    the one-rung mean of `Φ` over `S` is the integral of Wilson's weight times `Φ`. -/
theorem integral_weight_mul_kernelMean_stepSetCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {Φ : (Link4D Nf → G) → ℝ} (hΦ : Continuous Φ) (W : Link4D Nf → G) :
    ∫ u : Subtype S → G,
        wilsonBoltzmann4D s β (patchLinks S u W) *
          (∫ V : Link4D Nc → G,
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V (patchLinks S u W)
              ∂(linkHaar4D G Nc))
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) =
      ∫ u : Subtype S → G,
        wilsonBoltzmann4D s β (patchLinks S u W) * Φ (patchLinks S u W)
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := by
  have hν : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
  have hp : Continuous fun u : Subtype S → G ↦ patchLinks S u W := continuous_patch_of_set S W
  have hw : Continuous fun u : Subtype S → G ↦ wilsonBoltzmann4D s β (patchLinks S u W) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hp
  have hk : Continuous fun q : (Subtype S → G) × (Link4D Nc → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S q.1 W) q.2 :=
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      ((hp.comp continuous_fst).prodMk continuous_snd)
  have hH : Continuous fun V : Link4D Nc → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V W :=
    (continuous_stepSetCondExpect_pair G (Nf := Nf) (Nc := Nc) hs a β S hΦ).comp
      (continuous_id.prodMk continuous_const)
  have hF1 : Continuous fun q : (Subtype S → G) × (Link4D Nc → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S q.1 W) q.2 *
        wilsonBoltzmann4D s β (patchLinks S q.1 W) *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ q.2 W :=
    (hk.mul (hw.comp continuous_fst)).mul (hH.comp continuous_snd)
  have hF2 : Continuous fun q : (Subtype S → G) × (Link4D Nc → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S q.1 W) q.2 *
        wilsonBoltzmann4D s β (patchLinks S q.1 W) * Φ (patchLinks S q.1 W) :=
    (hk.mul (hw.comp continuous_fst)).mul ((hΦ.comp hp).comp continuous_fst)
  have hI1 : Integrable (Function.uncurry fun (u : Subtype S → G) (V : Link4D Nc → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
        wilsonBoltzmann4D s β (patchLinks S u W) *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V W)
      ((Measure.pi fun _ : Subtype S ↦ probHaar G).prod (linkHaar4D G Nc)) :=
    hF1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI2 : Integrable (Function.uncurry fun (u : Subtype S → G) (V : Link4D Nc → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
        wilsonBoltzmann4D s β (patchLinks S u W) * Φ (patchLinks S u W))
      ((Measure.pi fun _ : Subtype S ↦ probHaar G).prod (linkHaar4D G Nc)) :=
    hF2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the weight goes into the kernel mean, and the one-rung mean does not read the patch
  have hL : ∀ u : Subtype S → G,
      wilsonBoltzmann4D s β (patchLinks S u W) *
          (∫ V : Link4D Nc → G,
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V (patchLinks S u W)
              ∂(linkHaar4D G Nc)) =
        ∫ V : Link4D Nc → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
            wilsonBoltzmann4D s β (patchLinks S u W) *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V W
          ∂(linkHaar4D G Nc) := fun u ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    change wilsonBoltzmann4D s β (patchLinks S u W) *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V (patchLinks S u W)) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
        wilsonBoltzmann4D s β (patchLinks S u W) *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V W
    rw [stepSetCondExpect_patchLinks_self G s a β S Φ V u W]
    ring
  -- the defining property of the one-rung mean, at every coarse field
  have hA : ∀ V : Link4D Nc → G,
      ∫ u : Subtype S → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
            wilsonBoltzmann4D s β (patchLinks S u W) *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V W
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) =
        ∫ u : Subtype S → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
            wilsonBoltzmann4D s β (patchLinks S u W) * Φ (patchLinks S u W)
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) := fun V ↦ by
    have h1 : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V W *
          stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S V W =
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S Φ V W := by
      rw [stepSetCondExpect_eq_div]
      exact div_mul_cancel₀ _ (stepSetPartition_pos G hs a β S V W).ne'
    rw [integral_mul_const]
    exact (mul_comm _ _).trans h1
  -- the kernel integrates to one
  have hR : ∀ u : Subtype S → G,
      ∫ V : Link4D Nc → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
            wilsonBoltzmann4D s β (patchLinks S u W) * Φ (patchLinks S u W)
          ∂(linkHaar4D G Nc) =
        wilsonBoltzmann4D s β (patchLinks S u W) * Φ (patchLinks S u W) := fun u ↦ by
    have e : (fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
          wilsonBoltzmann4D s β (patchLinks S u W) * Φ (patchLinks S u W)) =
        fun V ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u W) V *
          (wilsonBoltzmann4D s β (patchLinks S u W) * Φ (patchLinks S u W)) :=
      funext fun V ↦ mul_assoc _ _ _
    rw [e, integral_mul_const, integral_stapledBlockKer G hs a (patchLinks S u W), one_mul]
  exact (integral_congr_ae (Eventually.of_forall hL)).trans
    ((integral_integral_swap hI1).trans
      ((integral_congr_ae (Eventually.of_forall hA)).trans
        ((integral_integral_swap hI2).symm.trans
          (integral_congr_ae (Eventually.of_forall hR)))))

/-! ## Section 3. The ball mean through the block field -/

/-- **THE BALL MEAN THROUGH THE BLOCK FIELD.** The ball mean of a continuous `Φ` is the ball
    mean of the kernel mean of the one-rung means of `Φ` over the links of the ball. -/
theorem ballCondExpect_eq_ballCondExpect_kernelMean_stepSetCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) {M : ℕ} [NeZero M] (ρ : ℕ)
    (z : Site4D (cube4 M)) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M ρ z Φ W =
      ballCondExpect G s β M ρ z
        (fun U ↦ ∫ V : Link4D Nc → G,
          stapledBlockKer G (Nf := cube4 M) (Nc := Nc) s a U V *
            stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) s a β (ballLinkPred M ρ z) Φ V U
            ∂(linkHaar4D G Nc)) W := by
  have h := integral_weight_mul_kernelMean_stepSetCondExpect G (Nf := cube4 M) (Nc := Nc)
    hs a β (ballLinkPred M ρ z) hΦ W
  unfold ballCondExpect
  congr 1
  exact h.symm

/-- A bounded measurable function of the coarse field is integrable against the block
    kernel. -/
theorem integrable_stapledBlockKer_mul_of_bdd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G)
    {f : (Link4D Nc → G) → ℝ} (hf : Measurable f) {Bf : ℝ} (hfb : ∀ V, |f V| ≤ Bf) :
    Integrable (fun V : Link4D Nc → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * f V) (linkHaar4D G Nc) := by
  have hprob : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
  have hkc : Continuous fun V : Link4D Nc → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_const.prodMk continuous_id)
  have hk0 : ∀ V : Link4D Nc → G, 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    fun V ↦ (stapledBlockKer_pos G hs a U V).le
  have hki : Integrable (fun V : Link4D Nc → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) (linkHaar4D G Nc) :=
    hkc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Integrable.mono' (hki.mul_const Bf) (hkc.measurable.mul hf).aestronglyMeasurable
    (Eventually.of_forall fun V ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 V)]
  exact mul_le_mul_of_nonneg_left (hfb V) (hk0 V)

/-- The kernel mean of a bounded measurable function of the coarse field is continuous. -/
theorem continuous_kernelMean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {m : (Link4D Nc → G) → ℝ} (hm : Measurable m) {Bm : ℝ} (hmb : ∀ V, |m V| ≤ Bm) :
    Continuous (kernelMean G (Nf := Nf) (Nc := Nc) s a m) := by
  change Continuous fun U : Link4D Nf → G ↦
    ∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * m V
      ∂(linkHaar4D G Nc)
  exact continuous_kernelMean_of_bdd G hs a (D := fun _ V ↦ m V)
    (fun _ ↦ continuous_const) (fun _ ↦ hm) (fun _ V ↦ hmb V)

/-- The kernel weight of a measurable set of coarse fields is continuous. -/
theorem continuous_kernelMean_indicator
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) :
    Continuous (kernelMean G (Nf := Nf) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) := by
  refine continuous_kernelMean G hs a (measurable_const.indicator hBad) (Bm := 1) fun V ↦ ?_
  by_cases hV : V ∈ Bad
  · rw [Set.indicator_of_mem hV, abs_one]
  · rw [Set.indicator_of_notMem hV, abs_zero]
    exact zero_le_one

/-- The kernel mean of the one-rung means of a continuous `Φ` over a set of fine links is
    continuous in the fine field. -/
theorem continuous_kernelMean_stepSetCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {Φ : (Link4D Nf → G) → ℝ} (hΦ : Continuous Φ) {BΦ : ℝ} (hΦb : ∀ U, |Φ U| ≤ BΦ) :
    Continuous fun U : Link4D Nf → G ↦
      ∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U ∂(linkHaar4D G Nc) := by
  have hpair := continuous_stepSetCondExpect_pair G (Nf := Nf) (Nc := Nc) hs a β S hΦ
  have hc : ∀ V : Link4D Nc → G, Continuous fun U : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U :=
    fun V ↦ hpair.comp (continuous_const.prodMk continuous_id)
  have hmeas : ∀ U : Link4D Nf → G, Measurable fun V : Link4D Nc → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U :=
    fun U ↦ (hpair.comp (continuous_id.prodMk continuous_const)).measurable
  exact continuous_kernelMean_of_bdd G hs a
    (D := fun U V ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U)
    hc hmeas (fun U V ↦ abs_stepSetCondExpect_le G hs a β S hΦ.measurable hΦb V U)

/-- The kernel mean of the one-rung means of `Φ` against the kernel mean of `m`, at one fine
    field `U`: if at every coarse field the one-rung mean at `U` is within `ε + C 1_Bad` of
    `m`, the two kernel means at `U` differ by at most `ε` plus `C` times the kernel weight of
    `Bad` at `U`. -/
theorem abs_kernelMean_stepSetCondExpect_sub_kernelMean_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {Φ : (Link4D Nf → G) → ℝ} (hΦ : Continuous Φ) {BΦ : ℝ} (hΦb : ∀ U, |Φ U| ≤ BΦ)
    {m : (Link4D Nc → G) → ℝ} (hm : Measurable m) {Bm : ℝ} (hmb : ∀ V, |m V| ≤ Bm)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) {ε C : ℝ} (hC : 0 ≤ C)
    (U : Link4D Nf → G)
    (hdet : ∀ V : Link4D Nc → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U - m V| ≤
        ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) V) :
    |(∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U ∂(linkHaar4D G Nc)) -
        kernelMean G (Nf := Nf) (Nc := Nc) s a m U| ≤
      ε + C * kernelMean G (Nf := Nf) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)) U := by
  have hHm : Measurable fun V : Link4D Nc → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U :=
    ((continuous_stepSetCondExpect_pair G (Nf := Nf) (Nc := Nc) hs a β S hΦ).comp
      (continuous_id.prodMk continuous_const)).measurable
  have hHb : ∀ V : Link4D Nc → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U| ≤ BΦ :=
    fun V ↦ abs_stepSetCondExpect_le G hs a β S hΦ.measurable hΦb V U
  have hi1 := integrable_stapledBlockKer_mul_of_bdd G hs a U hHm hHb
  have hi2 := integrable_stapledBlockKer_mul_of_bdd G hs a U hm hmb
  have e : (∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U ∂(linkHaar4D G Nc)) -
        kernelMean G (Nf := Nf) (Nc := Nc) s a m U =
      ∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U - m V)
        ∂(linkHaar4D G Nc) := by
    have e0 := integral_sub hi1 hi2
    have e1 : (fun V : Link4D Nc → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U -
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * m V) =
        fun V ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ V U - m V) :=
      funext fun V ↦ (mul_sub _ _ _).symm
    rw [e1] at e0
    exact e0.symm
  rw [e]
  exact abs_kernelMean_le_of_abs_le_add_indicator G hs a U (hHm.sub hm) hBad hC hdet

/-- **THE BALL MEAN OF `Φ` AGAINST THE KERNEL MEAN OF A FUNCTION OF THE COARSE FIELD.** If at
    every coarse field and every outside the one-rung mean of `Φ` over the links of the ball
    is within `ε + C 1_Bad` of `m`, the ball means of `Φ` and of `kernelMean m` differ by at
    most `ε` plus `C` times the ball mean of the kernel weight of `Bad`. -/
theorem abs_ballCondExpect_sub_kernelMean_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) {M : ℕ} [NeZero M] (ρ : ℕ)
    (z : Site4D (cube4 M)) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) {BΦ : ℝ} (hΦb : ∀ U, |Φ U| ≤ BΦ)
    {m : (Link4D Nc → G) → ℝ} (hm : Measurable m) {Bm : ℝ} (hmb : ∀ V, |m V| ≤ Bm)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) {ε C : ℝ} (hC : 0 ≤ C)
    (hdet : ∀ (V : Link4D Nc → G) (U : Link4D (cube4 M) → G),
      |stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) s a β (ballLinkPred M ρ z) Φ V U - m V| ≤
        ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) V)
    (W : Link4D (cube4 M) → G) :
    |ballCondExpect G s β M ρ z Φ W -
        ballCondExpect G s β M ρ z (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m) W| ≤
      ε + C * ballCondExpect G s β M ρ z
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) W := by
  have hf₁c := continuous_kernelMean_stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) hs a β
    (ballLinkPred M ρ z) hΦ hΦb
  have hPc := continuous_kernelMean G (Nf := cube4 M) (Nc := Nc) hs a hm hmb
  have hbc := continuous_kernelMean_indicator G (Nf := cube4 M) (Nc := Nc) hs a hBad
  have hgc : Continuous fun U : Link4D (cube4 M) → G ↦
      (∫ V : Link4D Nc → G, stapledBlockKer G (Nf := cube4 M) (Nc := Nc) s a U V *
          stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) s a β (ballLinkPred M ρ z) Φ V U
          ∂(linkHaar4D G Nc)) - kernelMean G (Nf := cube4 M) (Nc := Nc) s a m U :=
    hf₁c.sub hPc
  have hgac : Continuous fun U : Link4D (cube4 M) → G ↦
      |(∫ V : Link4D Nc → G, stapledBlockKer G (Nf := cube4 M) (Nc := Nc) s a U V *
          stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) s a β (ballLinkPred M ρ z) Φ V U
          ∂(linkHaar4D G Nc)) - kernelMean G (Nf := cube4 M) (Nc := Nc) s a m U| :=
    hgc.abs
  have hYc : Continuous fun U : Link4D (cube4 M) → G ↦
      ε + C * kernelMean G (Nf := cube4 M) (Nc := Nc) s a
        (Bad.indicator fun _ ↦ (1 : ℝ)) U :=
    continuous_const.add (continuous_const.mul hbc)
  have hpt : ∀ U : Link4D (cube4 M) → G,
      |(∫ V : Link4D Nc → G, stapledBlockKer G (Nf := cube4 M) (Nc := Nc) s a U V *
          stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) s a β (ballLinkPred M ρ z) Φ V U
          ∂(linkHaar4D G Nc)) - kernelMean G (Nf := cube4 M) (Nc := Nc) s a m U| ≤
        ε + C * kernelMean G (Nf := cube4 M) (Nc := Nc) s a
          (Bad.indicator fun _ ↦ (1 : ℝ)) U := fun U ↦
    abs_kernelMean_stepSetCondExpect_sub_kernelMean_le G hs a β (ballLinkPred M ρ z) hΦ hΦb
      hm hmb hBad hC U (fun V ↦ hdet V U)
  have e1 := ballCondExpect_eq_ballCondExpect_kernelMean_stepSetCondExpect G hs a β ρ z
    (Nc := Nc) hΦ W
  have e2 := ballCondExpect_sub G hs β (r := ρ) z hf₁c hPc W
  have h3 := abs_ballCondExpect_le_ballCondExpect_abs G hs β (r := ρ) z hgc W
  have h4 := ballCondExpect_mono G hs β (r := ρ) z hgac hYc hpt W
  have e5 := ballCondExpect_affine G hs β (r := ρ) z hbc ε C W
  have e6 : ballCondExpect G s β M ρ z Φ W -
        ballCondExpect G s β M ρ z (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m) W =
      ballCondExpect G s β M ρ z (fun U : Link4D (cube4 M) → G ↦
        (∫ V : Link4D Nc → G, stapledBlockKer G (Nf := cube4 M) (Nc := Nc) s a U V *
          stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) s a β (ballLinkPred M ρ z) Φ V U
          ∂(linkHaar4D G Nc)) - kernelMean G (Nf := cube4 M) (Nc := Nc) s a m U) W := by
    rw [e1]
    exact e2.symm
  rw [e6]
  exact h3.trans (h4.trans e5.le)

/-- The same for Wilson's means. -/
theorem abs_ymExpect4D_sub_kernelMean_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) {M : ℕ} [NeZero M] (ρ : ℕ)
    (z : Site4D (cube4 M)) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) {BΦ : ℝ} (hΦb : ∀ U, |Φ U| ≤ BΦ)
    {m : (Link4D Nc → G) → ℝ} (hm : Measurable m) {Bm : ℝ} (hmb : ∀ V, |m V| ≤ Bm)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) {ε C : ℝ} (hC : 0 ≤ C)
    (hdet : ∀ (V : Link4D Nc → G) (U : Link4D (cube4 M) → G),
      |stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) s a β (ballLinkPred M ρ z) Φ V U - m V| ≤
        ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) V) :
    |ymExpect4D G s β (cube4 M) Φ -
        ymExpect4D G s β (cube4 M) (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m)| ≤
      ε + C * ymExpect4D G s β (cube4 M)
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) := by
  have hPc := continuous_kernelMean G (Nf := cube4 M) (Nc := Nc) hs a hm hmb
  have hbc := continuous_kernelMean_indicator G (Nf := cube4 M) (Nc := Nc) hs a hBad
  have hXΦ : Continuous (ballCondExpect G s β M ρ z Φ) :=
    (continuous_ballCondExpect G hs β M ρ z hΦ).2
  have hXP : Continuous (ballCondExpect G s β M ρ z
      (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m)) :=
    (continuous_ballCondExpect G hs β M ρ z hPc).2
  have hXb : Continuous (ballCondExpect G s β M ρ z
      (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)))) :=
    (continuous_ballCondExpect G hs β M ρ z hbc).2
  have h4 := abs_ballCondExpect_sub_kernelMean_le G hs a β ρ z hΦ hΦb hm hmb hBad hC hdet
  have hXsub : Continuous fun W : Link4D (cube4 M) → G ↦
      ballCondExpect G s β M ρ z Φ W -
        ballCondExpect G s β M ρ z (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m) W :=
    hXΦ.sub hXP
  have hCb : Continuous fun W : Link4D (cube4 M) → G ↦
      C * ballCondExpect G s β M ρ z
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) W :=
    continuous_const.mul hXb
  have hY : Continuous fun W : Link4D (cube4 M) → G ↦
      ε + C * ballCondExpect G s β M ρ z
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) W :=
    continuous_const.add hCb
  have hYn : Continuous fun W : Link4D (cube4 M) → G ↦
      -(ε + C * ballCondExpect G s β M ρ z
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) W) :=
    hY.neg
  have hup : ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        ballCondExpect G s β M ρ z Φ W -
          ballCondExpect G s β M ρ z (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m) W) ≤
      ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        ε + C * ballCondExpect G s β M ρ z
          (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) W) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hXsub hY
      (fun W ↦ (abs_le.mp (h4 W)).2)
  have hlo : ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        -(ε + C * ballCondExpect G s β M ρ z
          (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) W)) ≤
      ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        ballCondExpect G s β M ρ z Φ W -
          ballCondExpect G s β M ρ z (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m) W) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hYn hXsub
      (fun W ↦ (abs_le.mp (h4 W)).1)
  have eX : ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        ballCondExpect G s β M ρ z Φ W -
          ballCondExpect G s β M ρ z (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m) W) =
      ymExpect4D G s β (cube4 M) Φ -
        ymExpect4D G s β (cube4 M) (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m) := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M) hXΦ hXP,
      ymExpect4D_ballCondExpect_eq G hs β (r := ρ) z hΦ,
      ymExpect4D_ballCondExpect_eq G hs β (r := ρ) z hPc]
  have eY : ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        ε + C * ballCondExpect G s β M ρ z
          (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) W) =
      ε + C * ymExpect4D G s β (cube4 M)
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β (cube4 M)
        (continuous_const : Continuous fun _ : Link4D (cube4 M) → G ↦ ε) hCb,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) ε,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) C,
      ymExpect4D_ballCondExpect_eq G hs β (r := ρ) z hbc]
  have eN : ymExpect4D G s β (cube4 M) (fun W : Link4D (cube4 M) → G ↦
        -(ε + C * ballCondExpect G s β M ρ z
          (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) W)) =
      -(ε + C * ymExpect4D G s β (cube4 M)
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)))) := by
    have h := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg G s β (cube4 M)
      (fun W : Link4D (cube4 M) → G ↦ ε + C * ballCondExpect G s β M ρ z
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) W)
    rw [eY] at h
    exact h
  rw [eX, eY] at hup
  rw [eN, eX] at hlo
  exact abs_le.mpr ⟨hlo, hup⟩

/-! ## Section 4. The annulus means -/

/-- **THE ANNULUS MEANS OF A FIELD AND OF THE KERNEL MEAN OF A FUNCTION OF THE COARSE FIELD.**
    At every configuration at which the ball means, over the radii `R + j`, of the kernel
    weight of `Bad` are at most `t`, the two annulus means differ by at most
    `2 ε + C (t + E (kernelMean 1_Bad))`. -/
theorem abs_annulusCondCentred_sub_le_on_softEvent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) {BΦ : ℝ} (hΦb : ∀ U, |Φ U| ≤ BΦ)
    {m : (Link4D Nc → G) → ℝ} (hm : Measurable m) {Bm : ℝ} (hmb : ∀ V, |m V| ≤ Bm)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) {ε C : ℝ} (hC : 0 ≤ C)
    {ψ ψ' : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ : ψ 0 = Φ) (hψ' : ψ' 0 = kernelMean G (Nf := cube4 M) (Nc := Nc) s a m)
    (hdet : ∀ (j : Fin R) (V : Link4D Nc → G) (U : Link4D (cube4 M) → G),
      |stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) s a β (ballLinkPred M (R + j.1) 0) Φ V U
          - m V| ≤ ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) V)
    {t : ℝ} (U : Link4D (cube4 M) → G)
    (hU : U ∈ softGoodExteriorEvent G s β M R 0
      (fun U' ↦ 1 - kernelMean G (Nf := cube4 M) (Nc := Nc) s a
        (Bad.indicator fun _ ↦ (1 : ℝ)) U') t) :
    |annulusCondCentred G s β M R ψ 0 U - annulusCondCentred G s β M R ψ' 0 U| ≤
      2 * ε + C * (t + ymExpect4D G s β (cube4 M)
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)))) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hw : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
  have ecut : (fun U' : Link4D (cube4 M) → G ↦
      1 - (1 - kernelMean G (Nf := cube4 M) (Nc := Nc) s a
        (Bad.indicator fun _ ↦ (1 : ℝ)) U')) =
      kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)) :=
    funext fun _ ↦ sub_sub_cancel _ _
  have efm : fieldMean s β (cube4 M) ψ = ymExpect4D G s β (cube4 M) Φ := by
    unfold fieldMean
    rw [hψ]
  have efm' : fieldMean s β (cube4 M) ψ' =
      ymExpect4D G s β (cube4 M) (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m) := by
    unfold fieldMean
    rw [hψ']
  have hterm : ∀ j : Fin R,
      |(ballCondExpect G s β M (R + j.1) 0 (ψ 0) U - fieldMean s β (cube4 M) ψ) -
          (ballCondExpect G s β M (R + j.1) 0 (ψ' 0) U - fieldMean s β (cube4 M) ψ')| ≤
        2 * ε + C * (t + ymExpect4D G s β (cube4 M)
          (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)))) := by
    intro j
    have h4 := abs_ballCondExpect_sub_kernelMean_le G hs a β (R + j.1) 0 hΦ hΦb hm hmb hBad
      hC (hdet j) U
    have hA := abs_ymExpect4D_sub_kernelMean_le G hs a β (R + j.1) 0 hΦ hΦb hm hmb hBad hC
      (hdet j)
    have hUj : ballCondExpect G s β M (R + j.1) 0
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) U ≤ t := by
      have h := hU j
      rw [ecut] at h
      exact h
    have hCt := mul_le_mul_of_nonneg_left hUj hC
    rw [efm, efm', hψ, hψ']
    have e : (ballCondExpect G s β M (R + j.1) 0 Φ U - ymExpect4D G s β (cube4 M) Φ) -
          (ballCondExpect G s β M (R + j.1) 0
              (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m) U -
            ymExpect4D G s β (cube4 M) (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m)) =
        (ballCondExpect G s β M (R + j.1) 0 Φ U -
            ballCondExpect G s β M (R + j.1) 0
              (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m) U) -
          (ymExpect4D G s β (cube4 M) Φ -
            ymExpect4D G s β (cube4 M) (kernelMean G (Nf := cube4 M) (Nc := Nc) s a m)) := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  unfold annulusCondCentred
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hw]
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin R))) ↦ hterm j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h1 := mul_le_mul_of_nonneg_left hsum hw
  have e3 : 1 / (R : ℝ) * ((R : ℝ) * (2 * ε + C * (t + ymExpect4D G s β (cube4 M)
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)))))) =
      2 * ε + C * (t + ymExpect4D G s β (cube4 M)
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)))) := by
    field_simp
  rw [e3] at h1
  exact h1

end

end Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D
