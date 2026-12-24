/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D
import Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D
import Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
import Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
import Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
import Aperanton.LadderLawOfTheTopPairAndTheAnnulusBoundForAFieldCorrectedAtTheTopStep4D

/-!
# The weight of the coarse fields with few smooth screens under the law of one block step

Namespace
`Aperanton.WeightOfTheCoarseFieldsWithFewSmoothScreensUnderTheLawOfOneBlockStep4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The ladder of one block step `iterTowerExpect4D … 1` of Wilson's plaquette weight with the
stapled block kernel at the sharpness `a_ker β`; Wilson's mean `ymExpect4D` on the doubled
torus `scaleBox4D 1 Nc`; the kernel mean `kernelMean` of the set 1223wr; the sets
`smoothScreenSet` and `manySmoothScreens` of the set 1223ws; the bad cells `cellBadStepEvent`
of root 852 with their joint weight (root 869) and the bad cell under a rough coarse plaquette
(root 927).

## What it proves

1. `oneRung_expect_eq_wilson_kernelMean_of_bdd`: the ladder of one block step, on a BOUNDED
   MEASURABLE function `Ψ` of the pair (coarse field, fine field), is Wilson's mean over the
   fine field `U` of the mean of `Ψ (·, U)` under the kernel at `U` (root 2276 holds this for
   continuous `Ψ`).
2. `oneRung_indicator_le_sum`: the union bound under the ladder of one block step.
3. `screenCells`: the cells within one step of the `(D₀ + 4)`-collar of the 3-collar of the
   stride group `q`; `disjoint_screenCells`: for stride indices at least `2 (D₀ + 2)` apart
   these sets are disjoint.
4. `exists_badCell_of_not_smoothScreen`: at a coarse field whose screen `q` is not smooth at
   the threshold `T_c ≥ 64 δ_f + 24 δ_w`, and at EVERY fine field, one of the cells of
   `screenCells q` is bad at `(δ_f, δ_w)`.
5. `exists_badCellSet_of_not_manySmoothScreens`: at a coarse field with fewer than `K₀` smooth
   screens among the stride indices of `Q₀` (any two at least `2 (D₀ + 2)` apart), and at
   every fine field, there are `card Q₀ + 1 - K₀` different bad cells among the cells of the
   screens of `Q₀`.
6. `oneRung_fewSmoothScreens_le`: THE WEIGHT. With `C_bad`, `c_bad` the constants of root 869:
   on every coarse box with even sides, for `β ≥ 1`, a bound `g'` of the numbers of cells of
   the screens and every `K₀`, the ladder of one block step gives the coarse fields with fewer
   than `K₀` smooth screens among `Q₀` the weight at most
   `(card Q₀ · g') ^ k₁ (C_bad exp (-(c_bad β))) ^ k₁`, `k₁ = card Q₀ + 1 - K₀`.
7. `ymExpect4D_kernelMean_fewSmoothScreens_le`: the same bound for Wilson's mean of the kernel
   weight `kernelMean 1_{complement of manySmoothScreens}`.
8. `ymExpect4D_kernelMean_fewSmoothScreens_le_of_double`: the bound of 7 on every fine box
   `Nf` with `Nf μ = 2 Nc μ`.

## The row

The shield of the set 1223wq holds at a coarse field with `K₀` smooth screens, and the ball
statements of the set 1223wr bound the ball mean of a centre field less the kernel mean of a
function of the coarse field by the ball mean of the kernel weight of the coarse fields with
fewer smooth screens. Here Wilson's mean of that kernel weight is bounded: a screen that is not
smooth holds a coarse plaquette above `T_c`, which forces a bad cell in the pair (coarse field,
fine field) next to it (root 927); screens `2 (D₀ + 2)` stride indices apart have disjoint sets
of cells, so `k₁` screens that are not smooth give `k₁` different bad cells, and the joint
weight of a set of bad cells is the product of the weights (root 869).

## The constant at the values its hypotheses force

`c_bad = min (δ_f / 96) (a_ker δ_w / 16)` and `C_bad = 96 C_863 + 4 C_wire` (root 869); with
`T_c = 64 δ_f + 24 δ_w` and `δ_w = 512 δ_f`: `T_c = 12352 δ_f`, `c_bad = min (δ_f / 96)
(32 a_ker δ_f)`, which is `32 a_ker δ_f` for `a_ker ≤ 1 / 3072`. A screen of the stride index
`q` and the thickness `n` has at most `(2 (q (n + 9) + n + D₀ + 9) + 1) ^ 4` cells. With
`card Q₀ = 2 K₀` the weight is at most `(2 K₀ g' C_bad exp (-(c_bad β))) ^ (K₀ + 1)`: below
`exp (-(c_bad β K₀ / 2))` once `2 K₀ g' C_bad ≤ exp (c_bad β / 2)`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594). The mean bounded in 7 and 8 is the factor of the second term of the bound of the moments
of the annulus mean of a field less the kernel mean of a function of the block field (the set
1223ww): `(4 ε) ^ k + 2 (4 C) ^ k` times this mean.

## The controls

With `K₀ = 0` the set `manySmoothScreens` is the whole space, the weight is zero and the bound
is positive. With `K₀ = card Q₀ + 1` the exponent `k₁` is zero and the bound is `1`. For two
stride indices `D₀ + 2` apart the sets of cells of 3 meet when `n` is small against `D₀`: the
spacing `2 (D₀ + 2)` is the one asked.

## Domain of the theorems

`L` a compact connected simple Lie group with its carrier, `a_ker > 0`, `0 < δ_f`,
`512 δ_f ≤ δ_w`, a coarse box with even sides, the fine box `scaleBox4D 1 Nc` (in 8 any
fine box with doubled sides), `β ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.WeightOfTheCoarseFieldsWithFewSmoothScreensUnderTheLawOfOneBlockStep4D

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
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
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
open Aperanton.CovariantStapledBlockGauge4D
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
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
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
open Aperanton.OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D
open Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D

/-! ## Section 1. The ladder of one block step on bounded measurable functions -/

/-- **THE ONE-RUNG LADDER ON BOUNDED MEASURABLE FUNCTIONS.** The expectation of the ladder of
    one block step of sharpness `a`, of a bounded measurable function `Ψ` of the pair (coarse
    configuration, fine configuration), is Wilson's mean over the fine configuration `U` of
    the mean of `Ψ (·, U)` under the kernel of the step at `U`. -/
theorem oneRung_expect_eq_wilson_kernelMean_of_bdd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β₀ : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {Ψ : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G) → ℝ} (hΨ : Measurable Ψ)
    {B : ℝ} (hΨb : ∀ p, |Ψ p| ≤ B) :
    iterTowerExpect4D G s (fun _ ↦ a) β₀ N 1 Ψ =
      ymExpect4D G s β₀ (scaleBox4D 1 N)
        (fun U ↦ ∫ V : Link4D N → G,
          stapledBlockKer G (Nf := scaleBox4D 1 N) (Nc := N) s a U V * Ψ (V, U)
            ∂(linkHaar4D G N)) := by
  unfold iterTowerExpect4D ymExpect4D
  rw [iterTowerBoltzmann4D_partition_eq G hs (fun _ ↦ a) β₀ N 1]
  congr 1
  have hprobV : IsProbabilityMeasure (linkHaar4D G N) := linkHaar4D_isProbabilityMeasure G N
  have hprobU : IsProbabilityMeasure (linkHaar4D G (scaleBox4D 1 N)) :=
    linkHaar4D_isProbabilityMeasure G (scaleBox4D 1 N)
  have hBc : Continuous (iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1) :=
    (continuous_iterTowerKerProd G hs (fun _ ↦ a) N 1).mul
      ((continuous_wilsonBoltzmann4D G hs β₀).comp (continuous_towerTopConfig 1))
  obtain ⟨M_B, hMB⟩ := isCompact_univ.exists_bound_of_continuousOn hBc.continuousOn
  have hint : Integrable (fun p : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G) ↦
      iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 p * Ψ p)
      ((linkHaar4D G N).prod (linkHaar4D G (scaleBox4D 1 N))) := by
    refine Integrable.mono' (integrable_const (M_B * B))
      (hBc.measurable.mul hΨ).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hMB p (Set.mem_univ p)) (by rw [Real.norm_eq_abs]; exact hΨb p)
      (norm_nonneg _) ((norm_nonneg _).trans (hMB p (Set.mem_univ p)))
  have hswap := MeasureTheory.integral_prod_symm
    (fun p : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G) ↦
      iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 p * Ψ p) hint
  refine hswap.trans (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_))
  have hstep : (∫ V : Link4D N → G,
        iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 (V, U) * Ψ (V, U) ∂(linkHaar4D G N)) =
      ∫ V : Link4D N → G, wilsonBoltzmann4D s β₀ U *
        (stapledBlockKer G (Nf := scaleBox4D 1 N) (Nc := N) s a U V * Ψ (V, U))
          ∂(linkHaar4D G N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    have e : iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 (V, U) =
        (1 * stapledBlockKer G (Nf := scaleBox4D 1 N) (Nc := N) s a U V) *
          wilsonBoltzmann4D s β₀ U := rfl
    change iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 (V, U) * Ψ (V, U) =
      wilsonBoltzmann4D s β₀ U *
        (stapledBlockKer G (Nf := scaleBox4D 1 N) (Nc := N) s a U V * Ψ (V, U))
    rw [e]
    ring
  exact hstep.trans (MeasureTheory.integral_const_mul _ _)

/-! ## Section 2. The union bound under the ladder of one block step -/

/-- **THE UNION BOUND.** A measurable set of pairs that is covered by finitely many measurable
    sets weighs, under the ladder of one block step, at most the sum of their weights. -/
theorem oneRung_indicator_le_sum
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β₀ : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {ι : Type*} (I : Finset ι)
    {E : Set ((Link4D N → G) × (Link4D (scaleBox4D 1 N) → G))}
    {A : ι → Set ((Link4D N → G) × (Link4D (scaleBox4D 1 N) → G))}
    (hE : MeasurableSet E) (hA : ∀ i ∈ I, MeasurableSet (A i))
    (hsub : ∀ p ∈ E, ∃ i ∈ I, p ∈ A i) :
    iterTowerExpect4D G s (fun _ ↦ a) β₀ N 1 (E.indicator fun _ ↦ (1 : ℝ)) ≤
      ∑ i ∈ I, iterTowerExpect4D G s (fun _ ↦ a) β₀ N 1
        ((A i).indicator fun _ ↦ (1 : ℝ)) := by
  classical
  have hind_nn : ∀ (i : ι) (p : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G)),
      0 ≤ (A i).indicator (fun _ ↦ (1 : ℝ)) p := fun i p ↦ by
    by_cases h : p ∈ A i
    · rw [Set.indicator_of_mem h]
      exact zero_le_one
    · rw [Set.indicator_of_notMem h]
  have hpt : ∀ p : (Link4D N → G) × (Link4D (scaleBox4D 1 N) → G),
      E.indicator (fun _ ↦ (1 : ℝ)) p ≤ ∑ i ∈ I, (A i).indicator (fun _ ↦ (1 : ℝ)) p :=
    fun p ↦ by
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]
        obtain ⟨i, hi, hpi⟩ := hsub p hp
        have h1 : (1 : ℝ) ≤ (A i).indicator (fun _ ↦ (1 : ℝ)) p := by
          rw [Set.indicator_of_mem hpi]
        exact h1.trans (Finset.single_le_sum (fun j _ ↦ hind_nn j p) hi)
      · rw [Set.indicator_of_notMem hp]
        exact Finset.sum_nonneg fun j _ ↦ hind_nn j p
  have hB_c : Continuous (iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1) :=
    (continuous_iterTowerKerProd G hs (fun _ ↦ a) N 1).mul
      ((continuous_wilsonBoltzmann4D G hs β₀).comp (continuous_towerTopConfig 1))
  have : IsProbabilityMeasure (towerHaar4D G N 1) := instIsProbTowerHaar4D G N 1
  have hint_ind : ∀ {S : Set ((Link4D N → G) × (Link4D (scaleBox4D 1 N) → G))},
      MeasurableSet S →
      Integrable (fun tr : ScaleTower4D G N 1 ↦
        iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr * S.indicator (fun _ ↦ (1 : ℝ)) tr)
        (towerHaar4D G N 1) := fun {S} hS ↦ by
    have heq : (fun tr : ScaleTower4D G N 1 ↦
          iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr * S.indicator (fun _ ↦ (1 : ℝ)) tr) =
        S.indicator (iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1) := by
      funext tr
      by_cases h : tr ∈ S
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hB_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hS
  have hZ_pos : 0 < ∫ tr : ScaleTower4D G N 1,
      iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr ∂(towerHaar4D G N 1) := by
    rw [iterTowerBoltzmann4D_partition_eq G hs (fun _ ↦ a) β₀ N 1]
    exact wilsonPartition4D_pos G hs β₀ (scaleBox4D 1 N)
  unfold iterTowerExpect4D
  simp_rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  have hint_sum : Integrable (fun tr : ScaleTower4D G N 1 ↦
      ∑ i ∈ I, iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr *
        (A i).indicator (fun _ ↦ (1 : ℝ)) tr) (towerHaar4D G N 1) :=
    MeasureTheory.integrable_finsetSum _ fun i hi ↦ hint_ind (hA i hi)
  have hmono := MeasureTheory.integral_mono (hint_ind hE) hint_sum fun tr ↦ by
    have hB_nn : 0 ≤ iterTowerBoltzmann4D G s (fun _ ↦ a) β₀ N 1 tr :=
      (mul_pos (iterTowerKerProd_pos G hs (fun _ ↦ a) N 1 tr) (Real.exp_pos _)).le
    have hm := mul_le_mul_of_nonneg_left (hpt tr) hB_nn
    simpa only [Finset.mul_sum] using hm
  refine hmono.trans_eq ?_
  exact MeasureTheory.integral_finsetSum _ fun i hi ↦ hint_ind (hA i hi)

/-! ## Section 3. The cells of a screen -/

/-- The cells within one step of the `(D₀ + 4)`-collar of the 3-collar of the stride group `q`
    around `z₀`: the cells where a bad cell is found under a screen that is not smooth. -/
abbrev screenCells {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n D₀ q : ℕ) :
    Finset (Site4D Nc) :=
  regCollarBlocks Nc 1
    (regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q)))

/-- The cells of two screens whose stride indices are at least `2 (D₀ + 2)` apart are
    disjoint. -/
theorem disjoint_screenCells {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n D₀ : ℕ) {q₁ q₂ : ℕ} (hstep : q₁ + 2 * (D₀ + 2) ≤ q₂) :
    Disjoint (screenCells z₀ n D₀ q₁) (screenCells z₀ n D₀ q₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨_, v₁, hv₁, hwv1⟩ := Finset.mem_filter.mp hw1
  obtain ⟨_, y₁, hy₁, hvy1⟩ := Finset.mem_filter.mp hv₁
  obtain ⟨_, x₁, hx₁, hyx1⟩ := Finset.mem_filter.mp hy₁
  obtain ⟨_, v₂, hv₂, hwv2⟩ := Finset.mem_filter.mp hw2
  obtain ⟨_, y₂, hy₂, hvy2⟩ := Finset.mem_filter.mp hv₂
  obtain ⟨_, x₂, hx₂, hyx2⟩ := Finset.mem_filter.mp hy₂
  have hd1_hi : siteInfDist z₀ x₁ ≤ q₁ * (n + 9) + (n + 1) := (Finset.mem_filter.mp hx₁).2.2
  have hd2_lo : q₂ * (n + 9) ≤ siteInfDist z₀ x₂ := (Finset.mem_filter.mp hx₂).2.1
  have hzw_hi : siteInfDist z₀ w ≤ q₁ * (n + 9) + (n + 1) + 3 + (D₀ + 4) + 1 := by
    have h1 := siteInfDist_triangle z₀ x₁ y₁
    have h2 := siteInfDist_triangle z₀ y₁ v₁
    have h3 := siteInfDist_triangle z₀ v₁ w
    rw [siteInfDist_symm y₁ x₁] at hyx1
    rw [siteInfDist_symm v₁ y₁] at hvy1
    rw [siteInfDist_symm w v₁] at hwv1
    omega
  have hzw_lo : q₂ * (n + 9) ≤ siteInfDist z₀ w + 1 + (D₀ + 4) + 3 := by
    have h1 := siteInfDist_triangle z₀ w v₂
    have h2 := siteInfDist_triangle z₀ v₂ y₂
    have h3 := siteInfDist_triangle z₀ y₂ x₂
    omega
  have hgap : q₁ * (n + 9) + 2 * (D₀ + 2) * (n + 9) ≤ q₂ * (n + 9) := by
    have h := Nat.mul_le_mul_right (n + 9) hstep
    rwa [Nat.add_mul] at h
  have h9 : 2 * (D₀ + 2) * (n + 9) = 2 * (D₀ + 2) * n + 2 * (D₀ + 2) * 9 := Nat.mul_add _ _ _
  have hn : n ≤ 2 * (D₀ + 2) * n := Nat.le_mul_of_pos_left n (by omega)
  omega

/-! ## Section 4. A screen that is not smooth holds a bad cell -/

/-- **A SCREEN THAT IS NOT SMOOTH HOLDS A BAD CELL.** At a coarse field whose screen `q` is
    not smooth at a threshold `T_c ≥ 64 δ_f + 24 δ_w`, and at every fine field, one of the
    cells of the screen is bad at `(δ_f, δ_w)`. -/
theorem exists_badCell_of_not_smoothScreen
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {δ_f δ_w T_c : ℝ} (hT : 64 * δ_f + 24 * δ_w ≤ T_c)
    (z₀ : Site4D Nc) (n D₀ q : ℕ) (V : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : V ∉ smoothScreenSet L z₀ n D₀ T_c q) :
    ∃ z ∈ screenCells z₀ n D₀ q, (V, U) ∈ cellBadStepEvent L hNf δ_f δ_w z := by
  have hex : ∃ P_c : Plaquette4D Nc,
      P_c.1 ∈ regCollarBlocks Nc (D₀ + 4)
        (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q)) ∧
      T_c < pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D V P_c) := by
    by_contra hno
    refine hV fun P_c hP ↦ ?_
    by_contra hgt
    exact hno ⟨P_c, hP, not_le.mp hgt⟩
  obtain ⟨P_c, hP, hgt⟩ := hex
  have hbig : 64 * δ_f + 24 * δ_w <
      (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D V P_c) := by
    have h := lt_of_le_of_lt hT hgt
    unfold pairDeficit at h
    rwa [inv_one, one_mul] at h
  have hmem : ∀ μ : Fin 4, shiftSite4D P_c.1 μ ∈ screenCells z₀ n D₀ q := fun μ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, P_c.1, hP, by
      rw [siteInfDist_symm]
      exact siteInfDist_shiftSite4D_le_one P_c.1 μ⟩
  rcases exists_badCell_of_coarsePlaquette_deficit_gt L hNf V U P_c hbig with h | h | h
  · exact ⟨P_c.1, subset_regCollarBlocks 1 _ hP, h⟩
  · exact ⟨_, hmem _, h⟩
  · exact ⟨_, hmem _, h⟩

/-- **FEW SMOOTH SCREENS GIVE MANY BAD CELLS.** At a coarse field with fewer than `K₀` smooth
    screens among the stride indices of `Q₀`, any two of them at least `2 (D₀ + 2)` apart, and
    at every fine field, there is a set of `card Q₀ + 1 - K₀` bad cells among the cells of the
    screens of `Q₀`. -/
theorem exists_badCellSet_of_not_manySmoothScreens
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {δ_f δ_w T_c : ℝ} (hT : 64 * δ_f + 24 * δ_w ≤ T_c)
    (z₀ : Site4D Nc) (n D₀ : ℕ) (Q₀ : Finset ℕ)
    (hQsep : ∀ q ∈ Q₀, ∀ q' ∈ Q₀, q < q' → q + 2 * (D₀ + 2) ≤ q') (K₀ : ℕ)
    (V : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : V ∉ manySmoothScreens L z₀ n D₀ T_c Q₀ K₀) :
    ∃ B ∈ (Q₀.biUnion (screenCells z₀ n D₀)).powersetCard (Q₀.card + 1 - K₀),
      ∀ z ∈ B, (V, U) ∈ cellBadStepEvent L hNf δ_f δ_w z := by
  classical
  have hSm : (Q₀.filter fun q ↦ V ∈ smoothScreenSet L z₀ n D₀ T_c q).card < K₀ := by
    by_contra hge
    obtain ⟨Q, hQs, hQc⟩ := Finset.exists_subset_card_eq (not_lt.mp hge)
    exact hV ⟨Q, hQs.trans (Finset.filter_subset _ _), hQc,
      fun q hq ↦ (Finset.mem_filter.mp (hQs hq)).2⟩
  have hcard : (Q₀.filter fun q ↦ V ∈ smoothScreenSet L z₀ n D₀ T_c q).card +
      (Q₀.filter fun q ↦ ¬ V ∈ smoothScreenSet L z₀ n D₀ T_c q).card = Q₀.card :=
    Finset.card_filter_add_card_filter_not _
  have hbad : ∀ q ∈ Q₀.filter (fun q ↦ ¬ V ∈ smoothScreenSet L z₀ n D₀ T_c q),
      ∃ z ∈ screenCells z₀ n D₀ q, (V, U) ∈ cellBadStepEvent L hNf δ_f δ_w z := fun q hq ↦
    exists_badCell_of_not_smoothScreen L hNf hT z₀ n D₀ q V U (Finset.mem_filter.mp hq).2
  choose zc hzc using hbad
  let zt : ℕ → Site4D Nc := fun q ↦
    if h : q ∈ Q₀.filter (fun q ↦ ¬ V ∈ smoothScreenSet L z₀ n D₀ T_c q) then zc q h else z₀
  have hzt : ∀ (q : ℕ) (h : q ∈ Q₀.filter (fun q ↦ ¬ V ∈ smoothScreenSet L z₀ n D₀ T_c q)),
      zt q ∈ screenCells z₀ n D₀ q ∧ (V, U) ∈ cellBadStepEvent L hNf δ_f δ_w (zt q) :=
    fun q h ↦ by
      have e : zt q = zc q h := dite_eq_left h
      rw [e]
      exact hzc q h
  have hinj : Set.InjOn zt
      ↑(Q₀.filter fun q ↦ ¬ V ∈ smoothScreenSet L z₀ n D₀ T_c q) := by
    intro q hq q' hq' heq
    by_contra hne
    have hq0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
    have hq0' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).1
    have h1 := (hzt q (Finset.mem_coe.mp hq)).1
    have h2 := (hzt q' (Finset.mem_coe.mp hq')).1
    rw [heq] at h1
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.disjoint_left.mp
        (disjoint_screenCells z₀ n D₀ (hQsep q hq0 q' hq0' hlt)) h1 h2
    · exact Finset.disjoint_left.mp
        (disjoint_screenCells z₀ n D₀ (hQsep q' hq0' q hq0 hgt)) h2 h1
  have himg := Finset.card_image_of_injOn hinj
  have hle : Q₀.card + 1 - K₀ ≤
      ((Q₀.filter fun q ↦ ¬ V ∈ smoothScreenSet L z₀ n D₀ T_c q).image zt).card := by
    rw [himg]
    omega
  obtain ⟨B, hBs, hBc⟩ := Finset.exists_subset_card_eq hle
  refine ⟨B, Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, hBc⟩, fun z hz ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hBs hz)
    exact Finset.mem_biUnion.mpr ⟨q, (Finset.mem_filter.mp hq).1, (hzt q hq).1⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hBs hz)
    exact (hzt q hq).2

/-! ## Section 5. The weight of the coarse fields with few smooth screens -/

/-- **THE WEIGHT OF THE COARSE FIELDS WITH FEW SMOOTH SCREENS.** Under the ladder of one block
    step at the sharpness `a_ker β` on a coarse box with even sides, the coarse fields with
    fewer than `K₀` smooth screens among the stride indices of `Q₀` weigh at most
    `(card Q₀ · g') ^ k₁ (C_bad exp (-(c_bad β))) ^ k₁`, `k₁ = card Q₀ + 1 - K₀`, with `g'` a
    bound of the numbers of cells of the screens. -/
theorem oneRung_fewSmoothScreens_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n' : Fin 4 → ℕ),
        (∀ μ, Nc μ = 2 * n' μ) →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ → ∀ {T_c : ℝ}, 64 * δ_f + 24 * δ_w ≤ T_c →
        ∀ (z₀ : Site4D Nc) (n D₀ : ℕ) (Q₀ : Finset ℕ),
          (∀ q ∈ Q₀, ∀ q' ∈ Q₀, q < q' → q + 2 * (D₀ + 2) ≤ q') →
        ∀ {g' : ℕ}, (∀ q ∈ Q₀, (screenCells z₀ n D₀ q).card ≤ g') → ∀ (K₀ : ℕ),
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
              (fun p : (Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G) ↦
                (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1) ≤
            ((Q₀.card * g' : ℕ) : ℝ) ^ (Q₀.card + 1 - K₀) *
              (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - K₀) := by
  classical
  obtain ⟨C_bad, c_bad, hCb, hcb, h869⟩ :=
    iterTowerExpect4D_badCellSet_joint_weight_allClasses_le L ha hδf hδw h512
  refine ⟨C_bad, c_bad, hCb, hcb,
    fun Nc _ n' hn' {β₀} hβ {T_c} hT z₀ n D₀ Q₀ hQsep {g'} hg' K₀ ↦ ?_⟩
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hNf : ∀ μ : Fin 4, scaleBox4D 1 Nc μ = 2 * Nc μ := fun _ ↦ rfl
  let E : Set ((Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G)) :=
    Prod.fst ⁻¹' (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ
  let A : Finset (Site4D Nc) → Set ((Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G)) :=
    fun B ↦ ⋂ z ∈ B, cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) δ_f δ_w z
  have hfun : (fun p : (Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G) ↦
        (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1) =
      E.indicator fun _ ↦ (1 : ℝ) := by
    funext p
    by_cases h : p.1 ∈ (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show p ∈ E from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show p ∉ E from h)]
  rw [hfun]
  have hE : MeasurableSet E :=
    measurable_fst (measurableSet_manySmoothScreens L z₀ n D₀ T_c Q₀ K₀).compl
  have hA : ∀ B ∈ (Q₀.biUnion (screenCells z₀ n D₀)).powersetCard (Q₀.card + 1 - K₀),
      MeasurableSet (A B) := fun B _ ↦
    Finset.measurableSet_biInter B fun z _ ↦
      measurableSet_cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) δ_f δ_w z
  have hsub : ∀ p ∈ E,
      ∃ B ∈ (Q₀.biUnion (screenCells z₀ n D₀)).powersetCard (Q₀.card + 1 - K₀), p ∈ A B :=
    fun p hp ↦ by
      obtain ⟨B, hB, hall⟩ := exists_badCellSet_of_not_manySmoothScreens L hNf
        (δ_f := δ_f) (δ_w := δ_w) hT z₀ n D₀ Q₀ hQsep K₀ p.1 p.2 hp
      exact ⟨B, hB, Set.mem_iInter₂.mpr fun z hz ↦ hall z hz⟩
  have hunion := oneRung_indicator_le_sum G hs (a_ker * β₀) β₀ Nc
    ((Q₀.biUnion (screenCells z₀ n D₀)).powersetCard (Q₀.card + 1 - K₀)) hE hA hsub
  have hp_nn : 0 ≤ C_bad * Real.exp (-c_bad * β₀) := (mul_pos hCb (Real.exp_pos _)).le
  have hterm : ∀ B ∈ (Q₀.biUnion (screenCells z₀ n D₀)).powersetCard (Q₀.card + 1 - K₀),
      iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
          ((A B).indicator fun _ ↦ (1 : ℝ)) ≤
        (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - K₀) := fun B hB ↦ by
    have h := h869 Nc n' hn' hβ B
    rw [(Finset.mem_powersetCard.mp hB).2] at h
    exact h
  have hcount : (((Q₀.biUnion (screenCells z₀ n D₀)).powersetCard
      (Q₀.card + 1 - K₀)).card : ℝ) ≤ ((Q₀.card * g' : ℕ) : ℝ) ^ (Q₀.card + 1 - K₀) := by
    have h1 : (Q₀.biUnion (screenCells z₀ n D₀)).card ≤ Q₀.card * g' :=
      Finset.card_biUnion_le.trans
        ((Finset.sum_le_card_nsmul Q₀ _ g' hg').trans_eq (smul_eq_mul _ _))
    have h2 : ((Q₀.biUnion (screenCells z₀ n D₀)).powersetCard (Q₀.card + 1 - K₀)).card ≤
        (Q₀.card * g') ^ (Q₀.card + 1 - K₀) := by
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h1 _)
    exact_mod_cast h2
  calc iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
        (E.indicator fun _ ↦ (1 : ℝ))
      ≤ ∑ B ∈ (Q₀.biUnion (screenCells z₀ n D₀)).powersetCard (Q₀.card + 1 - K₀),
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
            ((A B).indicator fun _ ↦ (1 : ℝ)) := hunion
    _ ≤ ∑ _B ∈ (Q₀.biUnion (screenCells z₀ n D₀)).powersetCard (Q₀.card + 1 - K₀),
          (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - K₀) :=
        Finset.sum_le_sum hterm
    _ = (((Q₀.biUnion (screenCells z₀ n D₀)).powersetCard (Q₀.card + 1 - K₀)).card : ℝ) *
          (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - K₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Q₀.card * g' : ℕ) : ℝ) ^ (Q₀.card + 1 - K₀) *
          (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - K₀) :=
        mul_le_mul_of_nonneg_right hcount (pow_nonneg hp_nn _)

/-- **WILSON'S MEAN OF THE KERNEL WEIGHT OF THE COARSE FIELDS WITH FEW SMOOTH SCREENS.** The
    bound of `oneRung_fewSmoothScreens_le` for Wilson's mean, on the doubled torus, of the
    kernel mean of the indicator of the complement of `manySmoothScreens`. -/
theorem ymExpect4D_kernelMean_fewSmoothScreens_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n' : Fin 4 → ℕ),
        (∀ μ, Nc μ = 2 * n' μ) →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ → ∀ {T_c : ℝ}, 64 * δ_f + 24 * δ_w ≤ T_c →
        ∀ (z₀ : Site4D Nc) (n D₀ : ℕ) (Q₀ : Finset ℕ),
          (∀ q ∈ Q₀, ∀ q' ∈ Q₀, q < q' → q + 2 * (D₀ + 2) ≤ q') →
        ∀ {g' : ℕ}, (∀ q ∈ Q₀, (screenCells z₀ n D₀ q).card ≤ g') → ∀ (K₀ : ℕ),
          ymExpect4D G L.carrier.wilsonPlaq β₀ (scaleBox4D 1 Nc)
              (kernelMean G (Nf := scaleBox4D 1 Nc) (Nc := Nc) L.carrier.wilsonPlaq
                (a_ker * β₀)
                ((manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator fun _ ↦ (1 : ℝ))) ≤
            ((Q₀.card * g' : ℕ) : ℝ) ^ (Q₀.card + 1 - K₀) *
              (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - K₀) := by
  obtain ⟨C_bad, c_bad, hCb, hcb, hw⟩ := oneRung_fewSmoothScreens_le L ha hδf hδw h512
  refine ⟨C_bad, c_bad, hCb, hcb,
    fun Nc _ n' hn' {β₀} hβ {T_c} hT z₀ n D₀ Q₀ hQsep {g'} hg' K₀ ↦ ?_⟩
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hmeas : Measurable (fun p : (Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G) ↦
      (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1) :=
    (measurable_const.indicator
      (measurableSet_manySmoothScreens L z₀ n D₀ T_c Q₀ K₀).compl).comp measurable_fst
  have hbd : ∀ p : (Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G),
      |(manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1| ≤ 1 :=
    fun p ↦ by
      by_cases h : p.1 ∈ (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ
      · rw [Set.indicator_of_mem h, abs_one]
      · rw [Set.indicator_of_notMem h, abs_zero]
        exact zero_le_one
  have e := oneRung_expect_eq_wilson_kernelMean_of_bdd G hs (a_ker * β₀) β₀ Nc hmeas hbd
  have e' : ymExpect4D G L.carrier.wilsonPlaq β₀ (scaleBox4D 1 Nc)
        (kernelMean G (Nf := scaleBox4D 1 Nc) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β₀)
          ((manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator fun _ ↦ (1 : ℝ))) =
      iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
        (fun p : (Link4D Nc → G) × (Link4D (scaleBox4D 1 Nc) → G) ↦
          (manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p.1) :=
    e.symm
  rw [e']
  exact hw Nc n' hn' hβ hT z₀ n D₀ Q₀ hQsep hg' K₀

/-- **(8) `ymExpect4D_kernelMean_fewSmoothScreens_le_of_double`.** The bound of (7) on every
    fine box `Nf` with `Nf μ = 2 Nc μ`. -/
theorem ymExpect4D_kernelMean_fewSmoothScreens_le_of_double
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n' : Fin 4 → ℕ),
        (∀ μ, Nc μ = 2 * n' μ) →
        ∀ (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)], (∀ μ, Nf μ = 2 * Nc μ) →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ → ∀ {T_c : ℝ}, 64 * δ_f + 24 * δ_w ≤ T_c →
        ∀ (z₀ : Site4D Nc) (n D₀ : ℕ) (Q₀ : Finset ℕ),
          (∀ q ∈ Q₀, ∀ q' ∈ Q₀, q < q' → q + 2 * (D₀ + 2) ≤ q') →
        ∀ {g' : ℕ}, (∀ q ∈ Q₀, (screenCells z₀ n D₀ q).card ≤ g') → ∀ (K₀ : ℕ),
          ymExpect4D G L.carrier.wilsonPlaq β₀ Nf
              (kernelMean G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
                (a_ker * β₀)
                ((manySmoothScreens L z₀ n D₀ T_c Q₀ K₀)ᶜ.indicator fun _ ↦ (1 : ℝ))) ≤
            ((Q₀.card * g' : ℕ) : ℝ) ^ (Q₀.card + 1 - K₀) *
              (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - K₀) := by
  obtain ⟨C_bad, c_bad, hCb, hcb, hw⟩ :=
    ymExpect4D_kernelMean_fewSmoothScreens_le L ha hδf hδw h512
  refine ⟨C_bad, c_bad, hCb, hcb, ?_⟩
  intro Nc _ n' hn' Nf _ hNf β₀ hβ T_c hT z₀ n D₀ Q₀ hQsep g' hg' K₀
  obtain rfl : Nf = scaleBox4D 1 Nc := funext hNf
  exact hw Nc n' hn' hβ hT z₀ n D₀ Q₀ hQsep hg' K₀

end

end Aperanton.WeightOfTheCoarseFieldsWithFewSmoothScreensUnderTheLawOfOneBlockStep4D
