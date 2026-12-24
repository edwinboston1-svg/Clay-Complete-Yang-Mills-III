/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D

/-!
# Moments of the annulus mean of a field less the kernel mean of a function of the block field

Namespace
`Aperanton.MomentsOfTheAnnulusMeanOfAFieldLessTheKernelMeanOfAFunctionOfTheBlockField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's mean `ymExpect4D` and Wilson's conditional mean over a ball `ballCondExpect` on the
torus `cube4 M`; the centred annulus mean `annulusCondCentred`; the stapled block kernel to any
coarse lattice with its kernel mean `kernelMean` (root 2357); the one-rung conditional mean
`stepSetCondExpect` over the links of a ball.

## What it proves

1. `add_pow_le_two_pow_mul`: `(x + y)^k ≤ 2^k (x^k + y^k)` for nonnegative `x`, `y`.
2. `kernelMean_indicator_mem_Icc`: the kernel weight of a measurable set of coarse fields lies
   in `[0, 1]` at every fine field.
3. `abs_annulusCondCentred_sub_le`: AT EVERY CONFIGURATION. For two site fields with the values
   `Φ` and `kernelMean m` at the origin: if at EVERY coarse field `V` and every outside the
   one-rung mean of `Φ` over the links of each ball of the radii `R + j`, `j < R`, is within
   `ε + C 1_Bad(V)` of `m V`, then at every configuration `U` the two centred annulus means
   differ by at most the mean over `j` of
   `2 ε + C (ballCondExpect (R + j) (kernelMean 1_Bad) U + E (kernelMean 1_Bad))`.
4. `ymExpect4D_abs_annulusCondCentred_sub_pow_le`: THE MOMENTS. Under the hypothesis of 3, for
   every `k ≥ 1`:
   `E |annulusCondCentred ψ - annulusCondCentred ψ'|^k ≤ (4 ε)^k + 2 (4 C)^k E (kernelMean 1_Bad)`.

## The row

Root 2357 holds 3 on the event of root 887 where the ball means of the kernel weight of `Bad`
are at most `t`, and the complement of that event is bounded by Markov's inequality, `R / t`
times Wilson's mean of the kernel weight. A moment asks less: the ball mean `P` of the kernel
weight lies in `[0, 1]`, so `P^k ≤ P`, and Wilson's mean of `P` is Wilson's mean of the kernel
weight (the tower rule). The `k`-th moment of the difference of the two annulus means is
therefore bounded by `(4 ε)^k` plus `2 (4 C)^k` times Wilson's mean of the kernel weight of
`Bad`, with no event and no bound of a conditional weight.

## The constant at the values its hypotheses force

With `ε = (b₀ - a₀) rate^K₀`, `C = b₀ - a₀` (the set 1223ws) and the weight
`w ≤ (card Q₀ g' C_bad exp (-(c_bad β)))^k₁` of the coarse fields with few smooth screens (the
set 1223wt): the moment is at most `(4 (b₀ - a₀))^k (rate^(k K₀) + 2 w)`. A bound
`C₁^k R^(-4k)` asks `rate^K₀ ≤ R^(-4)` and `w ≤ R^(-4k)`: at radii `R ≤ exp (c β)` of the window
the second holds once `k₁ c_bad ≥ 4 k c` up to the logarithm of `card Q₀ g' C_bad`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594) in the form of the moment bounds of `CoverAnnulusOrdersLayer2AHyp` (the set 1223wu): the
top step of the cell field. What the clause takes after this root: the moments of the annulus
mean of `kernelMean m`, a function of the block field (the levels below the top).

## The controls

With `Bad` empty the bound is `(4 ε)^k`. With `ε = 0`, `C = 0` the two annulus means agree at
every configuration.

## Domain of the theorems

A compact second-countable Hausdorff group, a continuous plaquette function, the torus
`cube4 M`, any coarse lattice `Nc`, `R ≥ 1`, `k ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheAnnulusMeanOfAFieldLessTheKernelMeanOfAFunctionOfTheBlockField4D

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

/-! ## Section 1. Two elementary bounds -/

/-- `(x + y)^k ≤ 2^k (x^k + y^k)` for nonnegative `x`, `y`. -/
theorem add_pow_le_two_pow_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (x + y) ^ k ≤ 2 ^ k * (x ^ k + y ^ k) := by
  have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  rcases le_total x y with h | h
  · calc (x + y) ^ k ≤ (2 * y) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * y ^ k := mul_pow 2 y k
      _ ≤ 2 ^ k * (x ^ k + y ^ k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hx k)) h2
  · calc (x + y) ^ k ≤ (2 * x) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * x ^ k := mul_pow 2 x k
      _ ≤ 2 ^ k * (x ^ k + y ^ k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hy k)) h2

/-- The kernel weight of a measurable set of coarse fields lies in `[0, 1]`. -/
theorem kernelMean_indicator_mem_Icc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) (U : Link4D Nf → G) :
    0 ≤ kernelMean G (Nf := Nf) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)) U ∧
      kernelMean G (Nf := Nf) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)) U ≤ 1 := by
  have hk0 : ∀ V : Link4D Nc → G, 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    fun V ↦ (stapledBlockKer_pos G hs a U V).le
  have hind : ∀ V : Link4D Nc → G, 0 ≤ Bad.indicator (fun _ ↦ (1 : ℝ)) V ∧
      Bad.indicator (fun _ ↦ (1 : ℝ)) V ≤ 1 := fun V ↦ by
    by_cases h : V ∈ Bad
    · rw [Set.indicator_of_mem h]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem h]
      exact ⟨le_rfl, zero_le_one⟩
  have hint := integrable_stapledBlockKer_mul_of_bdd G hs a U
    (f := Bad.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hBad) (Bf := 1)
    (fun V ↦ by
      rw [abs_of_nonneg (hind V).1]
      exact (hind V).2)
  have hone := integrable_stapledBlockKer_mul_of_bdd G hs a U
    (f := fun _ : Link4D Nc → G ↦ (1 : ℝ)) measurable_const (Bf := 1)
    (fun _ ↦ by rw [abs_one])
  unfold kernelMean
  refine ⟨integral_nonneg fun V ↦ mul_nonneg (hk0 V) (hind V).1, ?_⟩
  have h1 := integral_mono hint hone fun V ↦
    mul_le_mul_of_nonneg_left (hind V).2 (hk0 V)
  have h2 : (∫ V : Link4D Nc → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * 1
      ∂(linkHaar4D G Nc)) = 1 := by
    simp only [mul_one]
    exact integral_stapledBlockKer G hs a U
  rw [h2] at h1
  exact h1

/-! ## Section 2. The two centred annulus means at every configuration -/

/-- **THE TWO CENTRED ANNULUS MEANS AT EVERY CONFIGURATION.** For two site fields with the
    values `Φ` and `kernelMean m` at the origin, under the hypothesis `hdet` at the radii
    `R + j`: at every configuration the two centred annulus means differ by at most the mean
    over `j` of `2 ε + C (ballCondExpect (R + j) (kernelMean 1_Bad) U + E (kernelMean 1_Bad))`. -/
theorem abs_annulusCondCentred_sub_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) {M R : ℕ} [NeZero M]
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) {BΦ : ℝ} (hΦb : ∀ U, |Φ U| ≤ BΦ)
    {m : (Link4D Nc → G) → ℝ} (hm : Measurable m) {Bm : ℝ} (hmb : ∀ V, |m V| ≤ Bm)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) {ε C : ℝ} (hC : 0 ≤ C)
    {ψ ψ' : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ : ψ 0 = Φ) (hψ' : ψ' 0 = kernelMean G (Nf := cube4 M) (Nc := Nc) s a m)
    (hdet : ∀ (j : Fin R) (V : Link4D Nc → G) (U : Link4D (cube4 M) → G),
      |stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) s a β (ballLinkPred M (R + j.1) 0) Φ V U
          - m V| ≤ ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) V)
    (U : Link4D (cube4 M) → G) :
    |annulusCondCentred G s β M R ψ 0 U - annulusCondCentred G s β M R ψ' 0 U| ≤
      1 / (R : ℝ) * ∑ j : Fin R, (2 * ε + C *
        (ballCondExpect G s β M (R + j.1) 0
            (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) U +
          ymExpect4D G s β (cube4 M)
            (kernelMean G (Nf := cube4 M) (Nc := Nc) s a
              (Bad.indicator fun _ ↦ (1 : ℝ))))) := by
  have hw : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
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
        2 * ε + C *
          (ballCondExpect G s β M (R + j.1) 0
              (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) U +
            ymExpect4D G s β (cube4 M)
              (kernelMean G (Nf := cube4 M) (Nc := Nc) s a
                (Bad.indicator fun _ ↦ (1 : ℝ)))) := by
    intro j
    have h4 := abs_ballCondExpect_sub_kernelMean_le G hs a β (R + j.1) 0 hΦ hΦb hm hmb hBad
      hC (hdet j) U
    have hA := abs_ymExpect4D_sub_kernelMean_le G hs a β (R + j.1) 0 hΦ hΦb hm hmb hBad hC
      (hdet j)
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
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin R))) ↦ hterm j)) hw

/-! ## Section 3. The moments -/

/-- **THE MOMENTS OF THE DIFFERENCE OF THE TWO CENTRED ANNULUS MEANS.** Under the hypothesis
    `hdet` at the radii `R + j`, `j < R`, for every `k ≥ 1` the `k`-th moment of
    `annulusCondCentred ψ - annulusCondCentred ψ'` is at most
    `(4 ε)^k + 2 (4 C)^k E (kernelMean 1_Bad)`. -/
theorem ymExpect4D_abs_annulusCondCentred_sub_pow_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) {BΦ : ℝ} (hΦb : ∀ U, |Φ U| ≤ BΦ)
    {m : (Link4D Nc → G) → ℝ} (hm : Measurable m) {Bm : ℝ} (hmb : ∀ V, |m V| ≤ Bm)
    {Bad : Set (Link4D Nc → G)} (hBad : MeasurableSet Bad) {ε C : ℝ} (hε : 0 ≤ ε)
    (hC : 0 ≤ C)
    {ψ ψ' : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ : ψ 0 = Φ) (hψ' : ψ' 0 = kernelMean G (Nf := cube4 M) (Nc := Nc) s a m)
    (hdet : ∀ (j : Fin R) (V : Link4D Nc → G) (U : Link4D (cube4 M) → G),
      |stepSetCondExpect G (Nf := cube4 M) (Nc := Nc) s a β (ballLinkPred M (R + j.1) 0) Φ V U
          - m V| ≤ ε + C * Bad.indicator (fun _ ↦ (1 : ℝ)) V)
    {k : ℕ} (hk : 1 ≤ k) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ |annulusCondCentred G s β M R ψ 0 U -
          annulusCondCentred G s β M R ψ' 0 U| ^ k) ≤
      (4 * ε) ^ k + 2 * (4 * C) ^ k * ymExpect4D G s β (cube4 M)
        (kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ))) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR1 : 1 / (R : ℝ) * (R : ℝ) = 1 := by field_simp
  have hw0 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
  have hk0 : k ≠ 0 := by omega
  have hpw := abs_annulusCondCentred_sub_le G hs a β hΦ hΦb hm hmb hBad hC hψ hψ' hdet
  obtain ⟨b, hb⟩ : ∃ b : (Link4D (cube4 M) → G) → ℝ,
      b = kernelMean G (Nf := cube4 M) (Nc := Nc) s a (Bad.indicator fun _ ↦ (1 : ℝ)) :=
    ⟨_, rfl⟩
  rw [← hb] at hpw ⊢
  have hbc : Continuous b := by
    rw [hb]
    exact continuous_kernelMean_indicator G hs a hBad
  have hb01 : ∀ U, 0 ≤ b U ∧ b U ≤ 1 := fun U ↦ by
    rw [hb]
    exact kernelMean_indicator_mem_Icc G hs a hBad U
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
    exact continuous_kernelMean G hs a hm hmb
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

end

end Aperanton.MomentsOfTheAnnulusMeanOfAFieldLessTheKernelMeanOfAFunctionOfTheBlockField4D
