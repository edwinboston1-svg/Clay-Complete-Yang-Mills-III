/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DifferencesOfAHolomorphicFunctionOfAFamilyOnNodesByItsInterpolatingPolynomial4D

/-!
# The pair mean of the paths of a coarse link over one, two and three backgrounds

Namespace `Aperanton.PairMeanOfThePathsOverSeveralBackgrounds4D`.

## What it binds
The jets of finite differences `NormPair`, `jet2`, `jet3` (root 2037), the multiplier bound one
on the unitary matrices `matNormPair` and the jets of a link at one, two and three backgrounds
(root 2039), the stapled path in a monoid with a star `stapledPathStar` with its ten links
`stapledPathLinks` and its jet `sjet_stapledPathStar` (root 2046), the differences `mixed22`,
`mixed12`, `secondDiff3`, and the mean over the pairs of the paths of a coarse link
`pathPairMean` (root 2109).

## What it proves
* `normPair_nu_le_mu_mul`, `normPair_nu_sum_le`, `jet3_nu_parts_le`, `jet2_nu_parts_le`,
  `jet3_jet3_nu_one`, `jet2_jet3_nu_one`, `jet3_nu_one`: the norm of a pair is at most the
  multiplier bound times the norm of the unit; the norm of a finite sum; the parts of the norm
  of a jet; the norm of the unit of the families.
* `jet3_jet3_nu_readings`, `jet2_jet3_nu_readings`, `jet3_nu_readings`: THE READINGS OF THE
  NORM OF A JET. From the norm `J` of the nested jet of a family on three times three nodes at
  the parameters `s`, `t`: the middle value is at most `J` and the eight differences of the
  orders `(i, j)`, times `s ^ i t ^ j`, at most `2 J` or `4 J`; the like for two times three
  nodes and for three nodes.
* `pathPairSum`, `pathPairSum_apply_one`, `pathPairSum_apply_two`, `mu_pairProduct_le`,
  `nu_pathPairSum_le`: the sum over the pairs of the 192 paths of a coarse link of the adjoint
  of the first path times the second, in a ring with a star; a pair has the product of the
  bounds of its twenty links; the norm of the sum is at most `192 ^ 2` times a bound of the
  pairs times the norm of the unit.
* `pairTr`, `pairTr_sub`, `pairTr_add`, `abs_pairTr_le`, `matPairMean`,
  `pathPairMean_eq_matPairMean`: the mean over the pairs of the paths for a field of matrices,
  the real trace of the sum over the pairs divided by `192 ^ 2`; the mean over the pairs of a
  field of the matrix range is that of its matrices.
* `le_mul_of_inv_mul_le`, `le_mul_sq_of_inv_sq_mul_le`, `abs_pairTr_le_of_le`, `Diff33Le`,
  `Diff23Le`, `Diff3Le`, `diff33Le_of_jet`, `diff23Le_of_jet`, `diff3Le_of_jet`: a real family
  on three times three, two times three or three nodes with the bounds `2 D` or `4 D` times
  `σ ^ i a ^ j` of its differences; the real traces of a family of matrices with a bound of
  the norm of its jet are such a family.
* `diff33Le_matPairMean`, `diff23Le_matPairMean`, `diff3Le_matPairMean`: THE MEAN OVER THE
  PAIRS OF THE PATHS OVER THREE, TWO AND ONE BACKGROUNDS. For links `W x b * F x k` with
  background triples of the bounds `ε x`, `φ x` (or two backgrounds at the distances `δ x`, or
  one background) and chart triples of the bounds `2 n x`, `3 n x ^ 2`: when the sums of `ε`,
  `φ` (or `δ`) and `n` over the ten links of every path are at most `σ / 2`, `σ ^ 2 / 2`
  (`Δ / 2`) and `a / 2`, the family of the means over the pairs has the bounds of its
  differences at `D = d exp 5`.

## Its place
The radius of the paths of a coarse link is the root of half the mean over the pairs of its
paths, and the mean over the pairs is a mean of real traces of words of twenty links. In the
format of the frame that moves with the background (root 2046) the jets give, for that mean,
its middle value and all its differences on the nodes, each with the product of the sizes of
its orders. These are the hypotheses that root 2117 asks of a family to bound the differences
of a holomorphic function of it. It works towards the differences of the radius of the paths
and of its logarithm over two and three backgrounds, which the second differences of the
classical points of minimum over three coarse fields ask and, through them, the hypothesis
`hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066).

## Domain of the theorems
The readings for every ring with a multiplier bound and a norm; the sum over the pairs for
every ring with a star and all four-dimensional periodic lattices; the statements on the
matrices for the complex square matrices of every size.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.PairMeanOfThePathsOverSeveralBackgrounds4D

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
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D
open Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.MixedDifferencesBoundedByTheGeometricMeanOfTheFormsAndTermsWithNoLinearPart4D
open Aperanton.ParamagneticResolventFloorAndSpectralLogDetSplit4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
open Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
open Aperanton.JetsOfTheStapledPathAndItsDifferencesAtOneTwoAndThreeBackgrounds4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D

open Aperanton.SecondDifferenceOverThreeBackgroundsOfAPlaquetteTermOfTheChartField4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D

open Aperanton.JetsOfFiniteDifferencesInARingWithAMultiplierBoundAndANormAndTheirProducts4D
open Aperanton.MultiplierBoundOneOnTheUnitaryMatricesAndJetsOfALinkAtSeveralBackgrounds4D
open Aperanton.DifferencesOfAHolomorphicFunctionOfAFamilyOnNodes4D

noncomputable section

/-! ## Section 1. The norm of a jet: the unit, sums, and its readings -/

section Readings

variable {A : Type*} [Ring A]

/-- The norm is at most the multiplier bound times the norm of the unit. -/
theorem normPair_nu_le_mu_mul (P : NormPair A) (a : A) : P.nu a ≤ P.mu a * P.nu 1 := by
  have h := P.mu_nu_mul a 1
  rwa [mul_one] at h

/-- The norm of a finite sum is at most the sum of the norms. -/
theorem normPair_nu_sum_le (P : NormPair A) {ι : Type*} (s : Finset ι) (f : ι → A) :
    P.nu (∑ i ∈ s, f i) ≤ ∑ i ∈ s, P.nu (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.nu_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (P.nu_add _ _).trans (add_le_add le_rfl ih)

/-- The parts of the norm of a jet on three nodes. -/
theorem jet3_nu_parts_le (P : NormPair A) {t : ℝ} (ht : 0 ≤ t) (F : Fin 3 → A) :
    P.nu (F 0) ≤ (jet3 P t ht).nu F ∧ P.nu (F 1) ≤ (jet3 P t ht).nu F ∧
      P.nu (F 2) ≤ (jet3 P t ht).nu F ∧ t * P.nu (F 1 - F 0) ≤ (jet3 P t ht).nu F ∧
      t * P.nu (F 2 - F 1) ≤ (jet3 P t ht).nu F ∧
      t ^ 2 * P.nu (F 2 + F 0 - F 1 - F 1) / 2 ≤ (jet3 P t ht).nu F := by
  have h0 := le_top3_zero P.nu F
  have h1 := le_top3_one P.nu F
  have h2 := le_top3_two P.nu F
  have hn := top3_nonneg P.nu_nonneg F
  have e0 := mul_le_mul_of_nonneg_left (le_max_left (P.nu (F 1 - F 0)) (P.nu (F 2 - F 1))) ht
  have e1 := mul_le_mul_of_nonneg_left (le_max_right (P.nu (F 1 - F 0)) (P.nu (F 2 - F 1))) ht
  have hs : 0 ≤ t ^ 2 * P.nu (F 2 + F 0 - F 1 - F 1) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg t) (P.nu_nonneg _)) (by norm_num)
  have hte : 0 ≤ t * max (P.nu (F 1 - F 0)) (P.nu (F 2 - F 1)) :=
    mul_nonneg ht ((P.nu_nonneg _).trans (le_max_left _ _))
  have key : (jet3 P t ht).nu F = top3 P.nu F +
      t * max (P.nu (F 1 - F 0)) (P.nu (F 2 - F 1)) +
      t ^ 2 * P.nu (F 2 + F 0 - F 1 - F 1) / 2 := rfl
  rw [key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The parts of the norm of a jet on two nodes. -/
theorem jet2_nu_parts_le (P : NormPair A) {s : ℝ} (hs : 0 ≤ s) (F : Fin 2 → A) :
    P.nu (F 0) ≤ (jet2 P s hs).nu F ∧ P.nu (F 1) ≤ (jet2 P s hs).nu F ∧
      s * P.nu (F 1 - F 0) ≤ (jet2 P s hs).nu F := by
  have h0 := le_top2_zero P.nu F
  have h1 := le_top2_one P.nu F
  have he := mul_nonneg hs (P.nu_nonneg (F 1 - F 0))
  have hn := top2_nonneg P.nu_nonneg F
  have key : (jet2 P s hs).nu F = top2 P.nu F + s * P.nu (F 1 - F 0) := rfl
  rw [key]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The norm of the unit of the families on three times three nodes. -/
theorem jet3_jet3_nu_one (P : NormPair A) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (jet3 (jet3 P t ht) s hs).nu 1 = P.nu 1 :=
  ((jet3_const (jet3 P t ht) hs (1 : Fin 3 → A)).2).trans (jet3_const P ht (1 : A)).2

/-- The norm of the unit of the families on two times three nodes. -/
theorem jet2_jet3_nu_one (P : NormPair A) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (jet2 (jet3 P t ht) s hs).nu 1 = P.nu 1 :=
  ((jet2_const (jet3 P t ht) hs (1 : Fin 3 → A)).2).trans (jet3_const P ht (1 : A)).2

/-- The norm of the unit of the families on three nodes. -/
theorem jet3_nu_one (P : NormPair A) {t : ℝ} (ht : 0 ≤ t) : (jet3 P t ht).nu 1 = P.nu 1 :=
  (jet3_const P ht (1 : A)).2

/-- **THE READINGS OF THE NORM OF A JET ON THREE TIMES THREE NODES.** The middle value and the
    eight differences of the orders `(i, j)` of a family whose nested jet at the parameters
    `s`, `t` has the norm at most `J`. -/
theorem jet3_jet3_nu_readings (P : NormPair A) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (R : Fin 3 → Fin 3 → A) {J : ℝ} (hJ : (jet3 (jet3 P t ht) s hs).nu R ≤ J) :
    P.nu (R 1 1) ≤ J ∧ t * P.nu (R 1 2 - R 1 0) ≤ 2 * J ∧
      t ^ 2 * P.nu (R 1 2 + R 1 0 - R 1 1 - R 1 1) ≤ 2 * J ∧
      s * P.nu (R 2 1 - R 0 1) ≤ 2 * J ∧
      s * (t * P.nu ((R 2 2 - R 0 2) - (R 2 0 - R 0 0))) ≤ 4 * J ∧
      s * (t ^ 2 * P.nu ((R 2 2 + R 2 0 - R 2 1 - R 2 1) -
        (R 0 2 + R 0 0 - R 0 1 - R 0 1))) ≤ 4 * J ∧
      s ^ 2 * P.nu (R 2 1 + R 0 1 - R 1 1 - R 1 1) ≤ 2 * J ∧
      s ^ 2 * (t * P.nu ((R 2 2 + R 0 2 - R 1 2 - R 1 2) -
        (R 2 0 + R 0 0 - R 1 0 - R 1 0))) ≤ 4 * J ∧
      s ^ 2 * (t ^ 2 * P.nu (mixed22 R)) ≤ 4 * J := by
  obtain ⟨-, o1, -, oa, ob, o2⟩ := jet3_nu_parts_le (jet3 P t ht) hs R
  obtain ⟨-, i11, -, i1a, i1b, i12⟩ := jet3_nu_parts_le P ht (R 1)
  obtain ⟨-, a1, -, aa, ab, a2⟩ := jet3_nu_parts_le P ht (R 1 - R 0)
  obtain ⟨-, b1, -, ba, bb, b2⟩ := jet3_nu_parts_le P ht (R 2 - R 1)
  obtain ⟨-, c1, -, ca, cb, c2⟩ := jet3_nu_parts_le P ht (R 2 + R 0 - R 1 - R 1)
  -- the parts at the entries of the family
  have a1' : P.nu (R 1 1 - R 0 1) ≤ (jet3 P t ht).nu (R 1 - R 0) := a1
  have aa' : t * P.nu ((R 1 1 - R 0 1) - (R 1 0 - R 0 0)) ≤ (jet3 P t ht).nu (R 1 - R 0) := aa
  have ab' : t * P.nu ((R 1 2 - R 0 2) - (R 1 1 - R 0 1)) ≤ (jet3 P t ht).nu (R 1 - R 0) := ab
  have a2' : t ^ 2 * P.nu ((R 1 2 - R 0 2) + (R 1 0 - R 0 0) - (R 1 1 - R 0 1) -
      (R 1 1 - R 0 1)) / 2 ≤ (jet3 P t ht).nu (R 1 - R 0) := a2
  have b1' : P.nu (R 2 1 - R 1 1) ≤ (jet3 P t ht).nu (R 2 - R 1) := b1
  have ba' : t * P.nu ((R 2 1 - R 1 1) - (R 2 0 - R 1 0)) ≤ (jet3 P t ht).nu (R 2 - R 1) := ba
  have bb' : t * P.nu ((R 2 2 - R 1 2) - (R 2 1 - R 1 1)) ≤ (jet3 P t ht).nu (R 2 - R 1) := bb
  have b2' : t ^ 2 * P.nu ((R 2 2 - R 1 2) + (R 2 0 - R 1 0) - (R 2 1 - R 1 1) -
      (R 2 1 - R 1 1)) / 2 ≤ (jet3 P t ht).nu (R 2 - R 1) := b2
  have c1' : P.nu (R 2 1 + R 0 1 - R 1 1 - R 1 1) ≤
      (jet3 P t ht).nu (R 2 + R 0 - R 1 - R 1) := c1
  have ca' : t * P.nu ((R 2 1 + R 0 1 - R 1 1 - R 1 1) - (R 2 0 + R 0 0 - R 1 0 - R 1 0)) ≤
      (jet3 P t ht).nu (R 2 + R 0 - R 1 - R 1) := ca
  have cb' : t * P.nu ((R 2 2 + R 0 2 - R 1 2 - R 1 2) - (R 2 1 + R 0 1 - R 1 1 - R 1 1)) ≤
      (jet3 P t ht).nu (R 2 + R 0 - R 1 - R 1) := cb
  have c2' : t ^ 2 * P.nu (mixed22 R) / 2 ≤ (jet3 P t ht).nu (R 2 + R 0 - R 1 - R 1) := c2
  -- the outer parts
  have hp1 : (jet3 P t ht).nu (R 1) ≤ J := o1.trans hJ
  have hpa : s * (jet3 P t ht).nu (R 1 - R 0) ≤ J := oa.trans hJ
  have hpb : s * (jet3 P t ht).nu (R 2 - R 1) ≤ J := ob.trans hJ
  have hp2 : s ^ 2 * (jet3 P t ht).nu (R 2 + R 0 - R 1 - R 1) ≤ 2 * J := by
    linarith [o2.trans hJ]
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  refine ⟨i11.trans hp1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (0, 1)
    have e : R 1 2 - R 1 0 = (R 1 2 - R 1 1) + (R 1 1 - R 1 0) := by abel
    have h := mul_le_mul_of_nonneg_left (P.nu_add (R 1 2 - R 1 1) (R 1 1 - R 1 0)) ht
    rw [e]
    linarith
  · -- (0, 2)
    linarith
  · -- (1, 0)
    have e : R 2 1 - R 0 1 = (R 2 1 - R 1 1) + (R 1 1 - R 0 1) := by abel
    have h := mul_le_mul_of_nonneg_left (P.nu_add (R 2 1 - R 1 1) (R 1 1 - R 0 1)) hs
    have h1 := mul_le_mul_of_nonneg_left b1' hs
    have h2 := mul_le_mul_of_nonneg_left a1' hs
    rw [e]
    linarith
  · -- (1, 1)
    have e : (R 2 2 - R 0 2) - (R 2 0 - R 0 0) =
        ((R 2 2 - R 1 2) - (R 2 1 - R 1 1)) + ((R 2 1 - R 1 1) - (R 2 0 - R 1 0)) +
          ((R 1 2 - R 0 2) - (R 1 1 - R 0 1)) + ((R 1 1 - R 0 1) - (R 1 0 - R 0 0)) := by abel
    have h := mul_le_mul_of_nonneg_left (nu_add4_le P.nu_add
      ((R 2 2 - R 1 2) - (R 2 1 - R 1 1)) ((R 2 1 - R 1 1) - (R 2 0 - R 1 0))
      ((R 1 2 - R 0 2) - (R 1 1 - R 0 1)) ((R 1 1 - R 0 1) - (R 1 0 - R 0 0))) ht
    have h5 : t * P.nu ((R 2 2 - R 0 2) - (R 2 0 - R 0 0)) ≤
        2 * (jet3 P t ht).nu (R 2 - R 1) + 2 * (jet3 P t ht).nu (R 1 - R 0) := by
      rw [e]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hs
    linarith
  · -- (1, 2)
    have e : (R 2 2 + R 2 0 - R 2 1 - R 2 1) - (R 0 2 + R 0 0 - R 0 1 - R 0 1) =
        ((R 2 2 - R 1 2) + (R 2 0 - R 1 0) - (R 2 1 - R 1 1) - (R 2 1 - R 1 1)) +
          ((R 1 2 - R 0 2) + (R 1 0 - R 0 0) - (R 1 1 - R 0 1) - (R 1 1 - R 0 1)) := by abel
    have h := mul_le_mul_of_nonneg_left (P.nu_add
      ((R 2 2 - R 1 2) + (R 2 0 - R 1 0) - (R 2 1 - R 1 1) - (R 2 1 - R 1 1))
      ((R 1 2 - R 0 2) + (R 1 0 - R 0 0) - (R 1 1 - R 0 1) - (R 1 1 - R 0 1))) (sq_nonneg t)
    have h5 : t ^ 2 * P.nu ((R 2 2 + R 2 0 - R 2 1 - R 2 1) -
        (R 0 2 + R 0 0 - R 0 1 - R 0 1)) ≤
        2 * (jet3 P t ht).nu (R 2 - R 1) + 2 * (jet3 P t ht).nu (R 1 - R 0) := by
      rw [e]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hs
    linarith
  · -- (2, 0)
    have h := mul_le_mul_of_nonneg_left c1' hs2
    linarith
  · -- (2, 1)
    have e : (R 2 2 + R 0 2 - R 1 2 - R 1 2) - (R 2 0 + R 0 0 - R 1 0 - R 1 0) =
        ((R 2 2 + R 0 2 - R 1 2 - R 1 2) - (R 2 1 + R 0 1 - R 1 1 - R 1 1)) +
          ((R 2 1 + R 0 1 - R 1 1 - R 1 1) - (R 2 0 + R 0 0 - R 1 0 - R 1 0)) := by abel
    have h := mul_le_mul_of_nonneg_left (P.nu_add
      ((R 2 2 + R 0 2 - R 1 2 - R 1 2) - (R 2 1 + R 0 1 - R 1 1 - R 1 1))
      ((R 2 1 + R 0 1 - R 1 1 - R 1 1) - (R 2 0 + R 0 0 - R 1 0 - R 1 0))) ht
    have h5 : t * P.nu ((R 2 2 + R 0 2 - R 1 2 - R 1 2) -
        (R 2 0 + R 0 0 - R 1 0 - R 1 0)) ≤
        2 * (jet3 P t ht).nu (R 2 + R 0 - R 1 - R 1) := by
      rw [e]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hs2
    linarith
  · -- (2, 2)
    have h5 : t ^ 2 * P.nu (mixed22 R) ≤ 2 * (jet3 P t ht).nu (R 2 + R 0 - R 1 - R 1) := by
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hs2
    linarith

/-- **THE READINGS OF THE NORM OF A JET ON TWO TIMES THREE NODES.** -/
theorem jet2_jet3_nu_readings (P : NormPair A) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (R : Fin 2 → Fin 3 → A) {J : ℝ} (hJ : (jet2 (jet3 P t ht) s hs).nu R ≤ J) :
    P.nu (R 0 1) ≤ J ∧ t * P.nu (R 0 2 - R 0 0) ≤ 2 * J ∧
      t ^ 2 * P.nu (R 0 2 + R 0 0 - R 0 1 - R 0 1) ≤ 2 * J ∧
      s * P.nu (R 1 1 - R 0 1) ≤ J ∧
      s * (t * P.nu ((R 1 2 - R 0 2) - (R 1 0 - R 0 0))) ≤ 2 * J ∧
      s * (t ^ 2 * P.nu (mixed12 R)) ≤ 2 * J := by
  obtain ⟨o0, -, oa⟩ := jet2_nu_parts_le (jet3 P t ht) hs R
  obtain ⟨-, i01, -, i0a, i0b, i02⟩ := jet3_nu_parts_le P ht (R 0)
  obtain ⟨-, a1, -, aa, ab, a2⟩ := jet3_nu_parts_le P ht (R 1 - R 0)
  have a1' : P.nu (R 1 1 - R 0 1) ≤ (jet3 P t ht).nu (R 1 - R 0) := a1
  have aa' : t * P.nu ((R 1 1 - R 0 1) - (R 1 0 - R 0 0)) ≤ (jet3 P t ht).nu (R 1 - R 0) := aa
  have ab' : t * P.nu ((R 1 2 - R 0 2) - (R 1 1 - R 0 1)) ≤ (jet3 P t ht).nu (R 1 - R 0) := ab
  have a2' : t ^ 2 * P.nu (mixed12 R) / 2 ≤ (jet3 P t ht).nu (R 1 - R 0) := a2
  have hp0 : (jet3 P t ht).nu (R 0) ≤ J := o0.trans hJ
  have hpa : s * (jet3 P t ht).nu (R 1 - R 0) ≤ J := oa.trans hJ
  refine ⟨i01.trans hp0, ?_, ?_, ?_, ?_, ?_⟩
  · have e : R 0 2 - R 0 0 = (R 0 2 - R 0 1) + (R 0 1 - R 0 0) := by abel
    have h := mul_le_mul_of_nonneg_left (P.nu_add (R 0 2 - R 0 1) (R 0 1 - R 0 0)) ht
    rw [e]
    linarith
  · linarith
  · have h := mul_le_mul_of_nonneg_left a1' hs
    linarith
  · have e : (R 1 2 - R 0 2) - (R 1 0 - R 0 0) =
        ((R 1 2 - R 0 2) - (R 1 1 - R 0 1)) + ((R 1 1 - R 0 1) - (R 1 0 - R 0 0)) := by abel
    have h := mul_le_mul_of_nonneg_left (P.nu_add
      ((R 1 2 - R 0 2) - (R 1 1 - R 0 1)) ((R 1 1 - R 0 1) - (R 1 0 - R 0 0))) ht
    have h5 : t * P.nu ((R 1 2 - R 0 2) - (R 1 0 - R 0 0)) ≤
        2 * (jet3 P t ht).nu (R 1 - R 0) := by
      rw [e]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hs
    linarith
  · have h5 : t ^ 2 * P.nu (mixed12 R) ≤ 2 * (jet3 P t ht).nu (R 1 - R 0) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hs
    linarith

/-- **THE READINGS OF THE NORM OF A JET ON THREE NODES.** -/
theorem jet3_nu_readings (P : NormPair A) {t : ℝ} (ht : 0 ≤ t) (F : Fin 3 → A) {J : ℝ}
    (hJ : (jet3 P t ht).nu F ≤ J) :
    P.nu (F 1) ≤ J ∧ t * P.nu (F 2 - F 0) ≤ 2 * J ∧
      t ^ 2 * P.nu (secondDiff3 F) ≤ 2 * J := by
  obtain ⟨-, i1, -, ia, ib, i2⟩ := jet3_nu_parts_le P ht F
  have i2' : t ^ 2 * P.nu (secondDiff3 F) / 2 ≤ (jet3 P t ht).nu F := i2
  refine ⟨i1.trans hJ, ?_, ?_⟩
  · have e : F 2 - F 0 = (F 2 - F 1) + (F 1 - F 0) := by abel
    have h := mul_le_mul_of_nonneg_left (P.nu_add (F 2 - F 1) (F 1 - F 0)) ht
    rw [e]
    linarith
  · linarith

end Readings

/-! ## Section 2. The sum over the pairs of the paths of a coarse link -/

/-- The sum over the pairs of the 192 paths of a coarse link of the adjoint of the first path
    times the second, for a field of links in a ring with a star. -/
def pathPairSum {F : Type*} [Ring F] [StarRing F] {Nf Nc : Fin 4 → ℕ} (M : Link4D Nf → F)
    (ℓ : Link4D Nc) : F :=
  ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), ∑ η' ∈ faceOffsets4D ℓ.2,
    ∑ σ' : Equiv.Perm (Fin 4), star (stapledPathStar M ℓ η σ) * stapledPathStar M ℓ η' σ'

/-- The sum over the pairs of a field of families in one variable, at a point. -/
theorem pathPairSum_apply_one {F κ : Type*} [Ring F] [StarRing F] {Nf Nc : Fin 4 → ℕ}
    (M : Link4D Nf → κ → F) (ℓ : Link4D Nc) (k : κ) :
    pathPairSum M ℓ k = pathPairSum (fun x ↦ M x k) ℓ := by
  simp only [pathPairSum, Finset.sum_apply, Pi.mul_apply, Pi.star_apply, stapledPathStar_apply_one]

/-- The sum over the pairs of a field of families in two variables, at a point. -/
theorem pathPairSum_apply_two {F ι κ : Type*} [Ring F] [StarRing F] {Nf Nc : Fin 4 → ℕ}
    (M : Link4D Nf → ι → κ → F) (ℓ : Link4D Nc) (b : ι) (k : κ) :
    pathPairSum M ℓ b k = pathPairSum (fun x ↦ M x b k) ℓ := by
  simp only [pathPairSum, Finset.sum_apply, Pi.mul_apply, Pi.star_apply, stapledPathStar_apply_two]

/-- **THE PAIR OF TWO PATHS: THE PRODUCT OF THE BOUNDS OF THEIR TWENTY LINKS.** -/
theorem mu_pairProduct_le {F : Type*} [Ring F] [StarRing F] {Q : NormPair F}
    {Nf Nc : Fin 4 → ℕ} {M : Link4D Nf → F} {m : Link4D Nf → ℝ}
    (hM : ∀ e, SJet Q (M e) (m e)) (hm : ∀ e, 1 ≤ m e) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)) :
    Q.mu (star (stapledPathStar M ℓ η σ) * stapledPathStar M ℓ η' σ') ≤
      ((stapledPathLinks Nf ℓ η σ ++ stapledPathLinks Nf ℓ η' σ').map m).prod := by
  have h := (sjet_mul (sjet_star (sjet_stapledPathStar hM hm ℓ η σ))
    (sjet_stapledPathStar hM hm ℓ η' σ')).fwd
  rwa [← List.prod_append, ← List.map_append] at h

/-- **THE NORM OF THE SUM OVER THE PAIRS.** With `B` a bound of the multiplier bounds of the
    pairs: `192 ^ 2 (B ν(1))`. -/
theorem nu_pathPairSum_le {F : Type*} [Ring F] [StarRing F] (Q : NormPair F) {Nf Nc : Fin 4 → ℕ}
    (M : Link4D Nf → F) (ℓ : Link4D Nc) {B : ℝ}
    (hB : ∀ η σ η' σ',
      Q.mu (star (stapledPathStar M ℓ η σ) * stapledPathStar M ℓ η' σ') ≤ B) :
    Q.nu (pathPairSum M ℓ) ≤ 192 ^ 2 * (B * Q.nu 1) := by
  have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have h2 : ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
      ∑ _η' ∈ faceOffsets4D ℓ.2, ∑ _σ' : Equiv.Perm (Fin 4), B * Q.nu 1 =
      192 ^ 2 * (B * Q.nu 1) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, card_faceOffsets4D, nsmul_eq_mul]
    push_cast
    ring
  unfold pathPairSum
  refine ((normPair_nu_sum_le Q _ _).trans (Finset.sum_le_sum fun η _ ↦
    (normPair_nu_sum_le Q _ _).trans (Finset.sum_le_sum fun σ _ ↦
      (normPair_nu_sum_le Q _ _).trans (Finset.sum_le_sum fun η' _ ↦
        (normPair_nu_sum_le Q _ _).trans (Finset.sum_le_sum fun σ' _ ↦
          (normPair_nu_le_mu_mul Q _).trans
            (mul_le_mul_of_nonneg_right (hB η σ η' σ') (Q.nu_nonneg 1))))))).trans
    (le_of_eq h2)

/-! ## Section 3. The mean over the pairs of the paths of a field of matrices -/

/-- The real trace divided by the number of the pairs of the paths. -/
def pairTr {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℝ := 1 / 192 ^ 2 * (Matrix.trace X).re

theorem pairTr_sub {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    pairTr (X - Y) = pairTr X - pairTr Y := by
  unfold pairTr
  rw [Matrix.trace_sub, Complex.sub_re]
  ring

theorem pairTr_add {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    pairTr (X + Y) = pairTr X + pairTr Y := by
  unfold pairTr
  rw [Matrix.trace_add, Complex.add_re]
  ring

theorem abs_pairTr_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    |pairTr X| ≤ 1 / 192 ^ 2 * (Real.sqrt (d : ℝ) * frobNorm X) := by
  unfold pairTr
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192 ^ 2)]
  exact mul_le_mul_of_nonneg_left (abs_re_trace_le_sqrt_mul_frobNorm X) (by norm_num)

/-- The mean over the pairs of the paths of a coarse link, for a field of matrices. -/
def matPairMean {d : ℕ} {Nf Nc : Fin 4 → ℕ} (M : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Nc) : ℝ := pairTr (pathPairSum M ℓ)

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE MEAN OVER THE PAIRS OF THE PATHS OF A FIELD OF THE MATRIX RANGE IS THAT OF ITS
    MATRICES.** -/
theorem pathPairMean_eq_matPairMean (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) :
    pathPairMean (matrixPlaq L) U ℓ =
      matPairMean (fun e ↦ ((U e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ := by
  unfold pathPairMean matPairMean pairTr pathPairSum
  rw [Matrix.trace_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun η' _ ↦ ?_
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [← matrix_stapledPathHolonomy L U ℓ η' σ', ← matrix_stapledPath_inv_mul L U ℓ η σ
    (stapledPathHolonomy U ℓ η' σ')]
  rfl

end Lattice

/-! ## Section 4. Families with bounds of their differences, read off the jets -/

theorem le_mul_of_inv_mul_le {x c u : ℝ} (hu : 0 < u) (h : 1 / u * x ≤ c) : x ≤ c * u := by
  have h' := mul_le_mul_of_nonneg_left h hu.le
  rwa [← mul_assoc, mul_one_div_cancel hu.ne', one_mul, mul_comm] at h'

theorem le_mul_sq_of_inv_sq_mul_le {x c u : ℝ} (hu : 0 < u) (h : (1 / u) ^ 2 * x ≤ c) :
    x ≤ c * u ^ 2 := by
  have e : (1 / u) ^ 2 * x = 1 / u * (1 / u * x) := by ring
  rw [e] at h
  have h2 := le_mul_of_inv_mul_le hu (le_mul_of_inv_mul_le hu h)
  calc x ≤ c * u * u := h2
    _ = c * u ^ 2 := by ring

theorem abs_pairTr_le_of_le {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} {B : ℝ}
    (h : frobNorm X ≤ B) : |pairTr X| ≤ 1 / 192 ^ 2 * (Real.sqrt (d : ℝ) * B) :=
  (abs_pairTr_le X).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) (by norm_num))

/-- A real family on three times three nodes whose middle value is at most `D` and whose eight
    differences of the orders `(i, j)` are at most `2 D` or `4 D` times `σ ^ i a ^ j`. -/
structure Diff33Le (R : Fin 3 → Fin 3 → ℝ) (D σ a : ℝ) : Prop where
  mid : |R 1 1| ≤ D
  d01 : |R 1 2 - R 1 0| ≤ 2 * D * a
  d02 : |R 1 2 + R 1 0 - R 1 1 - R 1 1| ≤ 2 * D * a ^ 2
  d10 : |R 2 1 - R 0 1| ≤ 2 * D * σ
  d11 : |(R 2 2 - R 0 2) - (R 2 0 - R 0 0)| ≤ 4 * D * σ * a
  d12 : |(R 2 2 + R 2 0 - R 2 1 - R 2 1) - (R 0 2 + R 0 0 - R 0 1 - R 0 1)| ≤
    4 * D * σ * a ^ 2
  d20 : |R 2 1 + R 0 1 - R 1 1 - R 1 1| ≤ 2 * D * σ ^ 2
  d21 : |(R 2 2 + R 0 2 - R 1 2 - R 1 2) - (R 2 0 + R 0 0 - R 1 0 - R 1 0)| ≤
    4 * D * σ ^ 2 * a
  d22 : |mixed22 R| ≤ 4 * D * σ ^ 2 * a ^ 2

/-- A real family on two times three nodes with bounds of its five differences. -/
structure Diff23Le (R : Fin 2 → Fin 3 → ℝ) (D Δ a : ℝ) : Prop where
  mid : |R 0 1| ≤ D
  d01 : |R 0 2 - R 0 0| ≤ 2 * D * a
  d02 : |R 0 2 + R 0 0 - R 0 1 - R 0 1| ≤ 2 * D * a ^ 2
  d10 : |R 1 1 - R 0 1| ≤ D * Δ
  d11 : |(R 1 2 - R 0 2) - (R 1 0 - R 0 0)| ≤ 2 * D * Δ * a
  d12 : |mixed12 R| ≤ 2 * D * Δ * a ^ 2

/-- A real family on three nodes with bounds of its two differences. -/
structure Diff3Le (F : Fin 3 → ℝ) (D a : ℝ) : Prop where
  mid : |F 1| ≤ D
  d1 : |F 2 - F 0| ≤ 2 * D * a
  d2 : |secondDiff3 F| ≤ 2 * D * a ^ 2

/-- The real traces of a family of matrices on three times three nodes whose nested jet at the
    parameters `1 / σ`, `1 / a` has the norm at most `J`. -/
theorem diff33Le_of_jet {d : ℕ} (X : Fin 3 → Fin 3 → Matrix (Fin d) (Fin d) ℂ) {σ a J : ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hs : (0 : ℝ) ≤ 1 / σ) (ht : (0 : ℝ) ≤ 1 / a)
    (hJ : (jet3 (jet3 (matNormPair d) (1 / a) ht) (1 / σ) hs).nu X ≤ J) :
    Diff33Le (fun b k ↦ pairTr (X b k)) (1 / 192 ^ 2 * (Real.sqrt (d : ℝ) * J)) σ a := by
  obtain ⟨r00, r01, r02, r10, r11, r12, r20, r21, r22⟩ :=
    jet3_jet3_nu_readings (matNormPair d) hs ht X hJ
  have f00 : frobNorm (X 1 1) ≤ J := r00
  have f01 : frobNorm (X 1 2 - X 1 0) ≤ 2 * J * a := le_mul_of_inv_mul_le ha r01
  have f02 : frobNorm (X 1 2 + X 1 0 - X 1 1 - X 1 1) ≤ 2 * J * a ^ 2 :=
    le_mul_sq_of_inv_sq_mul_le ha r02
  have f10 : frobNorm (X 2 1 - X 0 1) ≤ 2 * J * σ := le_mul_of_inv_mul_le hσ r10
  have f11 : frobNorm ((X 2 2 - X 0 2) - (X 2 0 - X 0 0)) ≤ 4 * J * σ * a :=
    le_mul_of_inv_mul_le ha (le_mul_of_inv_mul_le hσ r11)
  have f12 : frobNorm ((X 2 2 + X 2 0 - X 2 1 - X 2 1) - (X 0 2 + X 0 0 - X 0 1 - X 0 1)) ≤
      4 * J * σ * a ^ 2 := le_mul_sq_of_inv_sq_mul_le ha (le_mul_of_inv_mul_le hσ r12)
  have f20 : frobNorm (X 2 1 + X 0 1 - X 1 1 - X 1 1) ≤ 2 * J * σ ^ 2 :=
    le_mul_sq_of_inv_sq_mul_le hσ r20
  have f21 : frobNorm ((X 2 2 + X 0 2 - X 1 2 - X 1 2) - (X 2 0 + X 0 0 - X 1 0 - X 1 0)) ≤
      4 * J * σ ^ 2 * a := le_mul_of_inv_mul_le ha (le_mul_sq_of_inv_sq_mul_le hσ r21)
  have f22 : frobNorm (mixed22 X) ≤ 4 * J * σ ^ 2 * a ^ 2 :=
    le_mul_sq_of_inv_sq_mul_le ha (le_mul_sq_of_inv_sq_mul_le hσ r22)
  refine ⟨abs_pairTr_le_of_le f00, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [← pairTr_sub]
    exact (abs_pairTr_le_of_le f01).trans (le_of_eq (by ring))
  · simp only [← pairTr_sub, ← pairTr_add]
    exact (abs_pairTr_le_of_le f02).trans (le_of_eq (by ring))
  · simp only [← pairTr_sub]
    exact (abs_pairTr_le_of_le f10).trans (le_of_eq (by ring))
  · simp only [← pairTr_sub]
    exact (abs_pairTr_le_of_le f11).trans (le_of_eq (by ring))
  · simp only [← pairTr_sub, ← pairTr_add]
    exact (abs_pairTr_le_of_le f12).trans (le_of_eq (by ring))
  · simp only [← pairTr_sub, ← pairTr_add]
    exact (abs_pairTr_le_of_le f20).trans (le_of_eq (by ring))
  · simp only [← pairTr_sub, ← pairTr_add]
    exact (abs_pairTr_le_of_le f21).trans (le_of_eq (by ring))
  · simp only [mixed22, ← pairTr_sub, ← pairTr_add]
    exact (abs_pairTr_le_of_le f22).trans (le_of_eq (by ring))

/-- The real traces of a family of matrices on two times three nodes whose nested jet at the
    parameters `1 / Δ`, `1 / a` has the norm at most `J`. -/
theorem diff23Le_of_jet {d : ℕ} (X : Fin 2 → Fin 3 → Matrix (Fin d) (Fin d) ℂ) {Δ a J : ℝ}
    (hΔ : 0 < Δ) (ha : 0 < a) (hs : (0 : ℝ) ≤ 1 / Δ) (ht : (0 : ℝ) ≤ 1 / a)
    (hJ : (jet2 (jet3 (matNormPair d) (1 / a) ht) (1 / Δ) hs).nu X ≤ J) :
    Diff23Le (fun b k ↦ pairTr (X b k)) (1 / 192 ^ 2 * (Real.sqrt (d : ℝ) * J)) Δ a := by
  obtain ⟨r00, r01, r02, r10, r11, r12⟩ :=
    jet2_jet3_nu_readings (matNormPair d) hs ht X hJ
  have f00 : frobNorm (X 0 1) ≤ J := r00
  have f01 : frobNorm (X 0 2 - X 0 0) ≤ 2 * J * a := le_mul_of_inv_mul_le ha r01
  have f02 : frobNorm (X 0 2 + X 0 0 - X 0 1 - X 0 1) ≤ 2 * J * a ^ 2 :=
    le_mul_sq_of_inv_sq_mul_le ha r02
  have f10 : frobNorm (X 1 1 - X 0 1) ≤ J * Δ := le_mul_of_inv_mul_le hΔ r10
  have f11 : frobNorm ((X 1 2 - X 0 2) - (X 1 0 - X 0 0)) ≤ 2 * J * Δ * a :=
    le_mul_of_inv_mul_le ha (le_mul_of_inv_mul_le hΔ r11)
  have f12 : frobNorm (mixed12 X) ≤ 2 * J * Δ * a ^ 2 :=
    le_mul_sq_of_inv_sq_mul_le ha (le_mul_of_inv_mul_le hΔ r12)
  refine ⟨abs_pairTr_le_of_le f00, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [← pairTr_sub]
    exact (abs_pairTr_le_of_le f01).trans (le_of_eq (by ring))
  · simp only [← pairTr_sub, ← pairTr_add]
    exact (abs_pairTr_le_of_le f02).trans (le_of_eq (by ring))
  · simp only [← pairTr_sub]
    exact (abs_pairTr_le_of_le f10).trans (le_of_eq (by ring))
  · simp only [← pairTr_sub]
    exact (abs_pairTr_le_of_le f11).trans (le_of_eq (by ring))
  · simp only [mixed12, ← pairTr_sub, ← pairTr_add]
    exact (abs_pairTr_le_of_le f12).trans (le_of_eq (by ring))

/-- The real traces of a family of matrices on three nodes whose jet at the parameter `1 / a`
    has the norm at most `J`. -/
theorem diff3Le_of_jet {d : ℕ} (X : Fin 3 → Matrix (Fin d) (Fin d) ℂ) {a J : ℝ}
    (ha : 0 < a) (ht : (0 : ℝ) ≤ 1 / a) (hJ : (jet3 (matNormPair d) (1 / a) ht).nu X ≤ J) :
    Diff3Le (fun k ↦ pairTr (X k)) (1 / 192 ^ 2 * (Real.sqrt (d : ℝ) * J)) a := by
  obtain ⟨r0, r1, r2⟩ := jet3_nu_readings (matNormPair d) ht X hJ
  have f0 : frobNorm (X 1) ≤ J := r0
  have f1 : frobNorm (X 2 - X 0) ≤ 2 * J * a := le_mul_of_inv_mul_le ha r1
  have f2 : frobNorm (secondDiff3 X) ≤ 2 * J * a ^ 2 := le_mul_sq_of_inv_sq_mul_le ha r2
  refine ⟨abs_pairTr_le_of_le f0, ?_, ?_⟩
  · simp only [← pairTr_sub]
    exact (abs_pairTr_le_of_le f1).trans (le_of_eq (by ring))
  · simp only [secondDiff3, ← pairTr_sub, ← pairTr_add]
    exact (abs_pairTr_le_of_le f2).trans (le_of_eq (by ring))

/-! ## Section 5. The mean over the pairs of the paths over three, two and one backgrounds -/

/-- **THREE BACKGROUNDS AND THREE POINTS OF THE CHART.** For links `W x b * F x k` with
    background triples of the bounds `ε x`, `φ x` and chart triples of the bounds `2 n x`,
    `3 n x ^ 2`: when the sums of `ε`, `φ` and `n` over the ten links of every path are at most
    `σ / 2`, `σ ^ 2 / 2` and `a / 2`, the mean over the pairs of the paths of the coarse link is
    a family on three times three nodes with the bounds of its differences at `D = d exp 5`. -/
theorem diff33Le_matPairMean {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (ε φ n : Link4D Nf → ℝ)
    (hW : ∀ x, UTriple (W x 2) (W x 1) (W x 0) (ε x) (φ x))
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (h1 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map ε).sum ≤ σ / 2)
    (h2 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map φ).sum ≤ σ ^ 2 / 2)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2) :
    Diff33Le (fun b k ↦ matPairMean (fun x ↦ W x b * F x k) ℓ) ((d : ℝ) * Real.exp 5) σ a := by
  have hs : (0 : ℝ) ≤ 1 / σ := by positivity
  have ht : (0 : ℝ) ≤ 1 / a := by positivity
  have hn : ∀ x, 0 ≤ n x := fun x ↦ by
    have h := utriple_first_nonneg (hF x)
    linarith
  have hM : ∀ x, SJet (jet3 (jet3 (matNormPair d) (1 / a) ht) (1 / σ) hs)
      (fun (b k : Fin 3) ↦ W x b * F x k)
      ((1 + 1 / σ * ε x + (1 / σ) ^ 2 * φ x / 2) *
        (1 + 1 / a * (2 * n x) + (1 / a) ^ 2 * (3 * n x ^ 2) / 2)) :=
    fun x ↦ sjet_link_three (hW x) (hF x) hs ht
  have hm : ∀ x, 1 ≤ (1 + 1 / σ * ε x + (1 / σ) ^ 2 * φ x / 2) *
      (1 + 1 / a * (2 * n x) + (1 / a) ^ 2 * (3 * n x ^ 2) / 2) := fun x ↦
    one_le_mul_of_parts
      (one_le_jetNumber hs (utriple_first_nonneg (hW x)) (utriple_second_nonneg (hW x)))
      (one_le_jetNumber ht (utriple_first_nonneg (hF x)) (utriple_second_nonneg (hF x)))
  have hB : ∀ η τ η' τ', (jet3 (jet3 (matNormPair d) (1 / a) ht) (1 / σ) hs).mu
      (star (stapledPathStar (fun x (b k : Fin 3) ↦ W x b * F x k) ℓ η τ) *
        stapledPathStar (fun x (b k : Fin 3) ↦ W x b * F x k) ℓ η' τ') ≤ Real.exp 5 := by
    intro η τ η' τ'
    refine (mu_pairProduct_le hM hm ℓ η τ η' τ').trans ?_
    have hsε : ((stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ').map ε).sum ≤ σ := by
      rw [List.map_append, List.sum_append]
      linarith [h1 η τ, h1 η' τ']
    have hsφ : ((stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ').map φ).sum ≤
        σ ^ 2 := by
      rw [List.map_append, List.sum_append]
      linarith [h2 η τ, h2 η' τ']
    have hsn : ((stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ').map n).sum ≤ a := by
      rw [List.map_append, List.sum_append]
      linarith [h3 η τ, h3 η' τ']
    have hS := list_sum_map_nonneg
      (stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ') n fun x _ ↦ hn x
    have hc := list_chart_sums
      (stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ') n fun x _ ↦ hn x
    have hsq := pow_le_pow_left₀ hS hsn 2
    exact list_jetProd_le_exp_five _ ε φ (fun x ↦ 2 * n x) (fun x ↦ 3 * n x ^ 2)
      (fun x _ ↦ utriple_first_nonneg (hW x)) (fun x _ ↦ utriple_second_nonneg (hW x))
      (fun x _ ↦ utriple_first_nonneg (hF x)) (fun x _ ↦ utriple_second_nonneg (hF x)) hσ ha
      hsε hsφ (hc.1.trans (by linarith)) (hc.2.trans (by linarith))
  have hnu := nu_pathPairSum_le (jet3 (jet3 (matNormPair d) (1 / a) ht) (1 / σ) hs)
    (fun x (b k : Fin 3) ↦ W x b * F x k) ℓ hB
  have h1' : (jet3 (jet3 (matNormPair d) (1 / a) ht) (1 / σ) hs).nu 1 = Real.sqrt (d : ℝ) := by
    rw [jet3_jet3_nu_one]
    exact frobNorm_one d
  rw [h1'] at hnu
  have key := diff33Le_of_jet (pathPairSum (fun x (b k : Fin 3) ↦ W x b * F x k) ℓ) hσ ha hs ht hnu
  have hD : 1 / 192 ^ 2 * (Real.sqrt (d : ℝ) * (192 ^ 2 * (Real.exp 5 * Real.sqrt (d : ℝ)))) =
      (d : ℝ) * Real.exp 5 := by
    have h := Real.mul_self_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
    linear_combination Real.exp 5 * h
  rw [hD] at key
  have e : (fun (b k : Fin 3) ↦ matPairMean (fun x ↦ W x b * F x k) ℓ) =
      fun b k ↦ pairTr (pathPairSum (fun x (b k : Fin 3) ↦ W x b * F x k) ℓ b k) := by
    funext b k
    rw [pathPairSum_apply_two]
    rfl
  rw [e]
  exact key

/-- **TWO BACKGROUNDS AND THREE POINTS OF THE CHART.** For links `W x b * F x k` with unitary
    backgrounds at the distances `δ x` and chart triples of the bounds `2 n x`, `3 n x ^ 2`:
    when the sums of `δ` and `n` over the ten links of every path are at most `Δ / 2` and
    `a / 2`, the mean over the pairs of the paths is a family on two times three nodes with the
    bounds of its differences at `D = d exp 5`. -/
theorem diff23Le_matPairMean {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W : Link4D Nf → Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (δ n : Link4D Nf → ℝ)
    (hW0 : ∀ x, W x 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW1 : ∀ x, W x 1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hδ : ∀ x, frobNorm (W x 1 - W x 0) ≤ δ x)
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {Δ a : ℝ} (hΔ : 0 < Δ) (ha : 0 < a)
    (h1 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map δ).sum ≤ Δ / 2)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2) :
    Diff23Le (fun b k ↦ matPairMean (fun x ↦ W x b * F x k) ℓ) ((d : ℝ) * Real.exp 5) Δ a := by
  have hs : (0 : ℝ) ≤ 1 / Δ := by positivity
  have ht : (0 : ℝ) ≤ 1 / a := by positivity
  have hn : ∀ x, 0 ≤ n x := fun x ↦ by
    have h := utriple_first_nonneg (hF x)
    linarith
  have hδ0 : ∀ x, 0 ≤ δ x := fun x ↦ (frobNorm_nonneg _).trans (hδ x)
  have hM : ∀ x, SJet (jet2 (jet3 (matNormPair d) (1 / a) ht) (1 / Δ) hs)
      (fun (b : Fin 2) (k : Fin 3) ↦ W x b * F x k)
      ((1 + 1 / Δ * δ x) * (1 + 1 / a * (2 * n x) + (1 / a) ^ 2 * (3 * n x ^ 2) / 2)) :=
    fun x ↦ sjet_link_two (hW0 x) (hW1 x) (hδ x) (hF x) hs ht
  have hm : ∀ x, 1 ≤ (1 + 1 / Δ * δ x) *
      (1 + 1 / a * (2 * n x) + (1 / a) ^ 2 * (3 * n x ^ 2) / 2) := fun x ↦
    one_le_mul_of_parts (by nlinarith [mul_nonneg hs (hδ0 x)])
      (one_le_jetNumber ht (utriple_first_nonneg (hF x)) (utriple_second_nonneg (hF x)))
  have hB : ∀ η τ η' τ', (jet2 (jet3 (matNormPair d) (1 / a) ht) (1 / Δ) hs).mu
      (star (stapledPathStar (fun x (b : Fin 2) (k : Fin 3) ↦ W x b * F x k) ℓ η τ) *
        stapledPathStar (fun x (b : Fin 2) (k : Fin 3) ↦ W x b * F x k) ℓ η' τ') ≤
      Real.exp 5 := by
    intro η τ η' τ'
    refine (mu_pairProduct_le hM hm ℓ η τ η' τ').trans ?_
    have hsδ : ((stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ').map δ).sum ≤ Δ := by
      rw [List.map_append, List.sum_append]
      linarith [h1 η τ, h1 η' τ']
    have hsn : ((stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ').map n).sum ≤ a := by
      rw [List.map_append, List.sum_append]
      linarith [h3 η τ, h3 η' τ']
    have hS := list_sum_map_nonneg
      (stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ') n fun x _ ↦ hn x
    have hc := list_chart_sums
      (stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ') n fun x _ ↦ hn x
    have hsq := pow_le_pow_left₀ hS hsn 2
    have hnum := list_jetProd_le_exp_five
      (stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ') δ (fun _ ↦ 0)
      (fun x ↦ 2 * n x) (fun x ↦ 3 * n x ^ 2) (fun x _ ↦ hδ0 x) (fun _ _ ↦ le_rfl)
      (fun x _ ↦ utriple_first_nonneg (hF x)) (fun x _ ↦ utriple_second_nonneg (hF x)) hΔ ha
      hsδ (by rw [list_sum_map_zero]; positivity) (hc.1.trans (by linarith))
      (hc.2.trans (by linarith))
    simp only [mul_zero, zero_div, add_zero] at hnum
    exact hnum
  have hnu := nu_pathPairSum_le (jet2 (jet3 (matNormPair d) (1 / a) ht) (1 / Δ) hs)
    (fun x (b : Fin 2) (k : Fin 3) ↦ W x b * F x k) ℓ hB
  have h1' : (jet2 (jet3 (matNormPair d) (1 / a) ht) (1 / Δ) hs).nu 1 = Real.sqrt (d : ℝ) := by
    rw [jet2_jet3_nu_one]
    exact frobNorm_one d
  rw [h1'] at hnu
  have key := diff23Le_of_jet
    (pathPairSum (fun x (b : Fin 2) (k : Fin 3) ↦ W x b * F x k) ℓ) hΔ ha hs ht hnu
  have hD : 1 / 192 ^ 2 * (Real.sqrt (d : ℝ) * (192 ^ 2 * (Real.exp 5 * Real.sqrt (d : ℝ)))) =
      (d : ℝ) * Real.exp 5 := by
    have h := Real.mul_self_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
    linear_combination Real.exp 5 * h
  rw [hD] at key
  have e : (fun (b : Fin 2) (k : Fin 3) ↦ matPairMean (fun x ↦ W x b * F x k) ℓ) =
      fun b k ↦ pairTr (pathPairSum (fun x (b : Fin 2) (k : Fin 3) ↦ W x b * F x k) ℓ b k) := by
    funext b k
    rw [pathPairSum_apply_two]
    rfl
  rw [e]
  exact key

/-- **ONE BACKGROUND AND THREE POINTS OF THE CHART.** For links `W x * F x k` with unitary
    backgrounds and chart triples of the bounds `2 n x`, `3 n x ^ 2`: when the sum of `n` over
    the ten links of every path is at most `a / 2`, the mean over the pairs of the paths is a
    family on three nodes with the bounds of its differences at `D = d exp 5`. -/
theorem diff3Le_matPairMean {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (n : Link4D Nf → ℝ)
    (hW : ∀ x, W x ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {a : ℝ} (ha : 0 < a)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2) :
    Diff3Le (fun k ↦ matPairMean (fun x ↦ W x * F x k) ℓ) ((d : ℝ) * Real.exp 5) a := by
  have ht : (0 : ℝ) ≤ 1 / a := by positivity
  have hn : ∀ x, 0 ≤ n x := fun x ↦ by
    have h := utriple_first_nonneg (hF x)
    linarith
  have hM : ∀ x, SJet (jet3 (matNormPair d) (1 / a) ht) (fun (k : Fin 3) ↦ W x * F x k)
      (1 + 1 / a * (2 * n x) + (1 / a) ^ 2 * (3 * n x ^ 2) / 2) :=
    fun x ↦ sjet_link_one (hW x) (hF x) ht
  have hm : ∀ x, 1 ≤ 1 + 1 / a * (2 * n x) + (1 / a) ^ 2 * (3 * n x ^ 2) / 2 := fun x ↦
    one_le_jetNumber ht (utriple_first_nonneg (hF x)) (utriple_second_nonneg (hF x))
  have hB : ∀ η τ η' τ', (jet3 (matNormPair d) (1 / a) ht).mu
      (star (stapledPathStar (fun x (k : Fin 3) ↦ W x * F x k) ℓ η τ) *
        stapledPathStar (fun x (k : Fin 3) ↦ W x * F x k) ℓ η' τ') ≤ Real.exp 5 := by
    intro η τ η' τ'
    refine (mu_pairProduct_le hM hm ℓ η τ η' τ').trans ?_
    have hsn : ((stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ').map n).sum ≤ a := by
      rw [List.map_append, List.sum_append]
      linarith [h3 η τ, h3 η' τ']
    have hS := list_sum_map_nonneg
      (stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ') n fun x _ ↦ hn x
    have hc := list_chart_sums
      (stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ') n fun x _ ↦ hn x
    have hsq := pow_le_pow_left₀ hS hsn 2
    have hnum := list_jetProd_le_exp_five
      (stapledPathLinks Nf ℓ η τ ++ stapledPathLinks Nf ℓ η' τ') (fun _ ↦ 0) (fun _ ↦ 0)
      (fun x ↦ 2 * n x) (fun x ↦ 3 * n x ^ 2) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (fun x _ ↦ utriple_first_nonneg (hF x)) (fun x _ ↦ utriple_second_nonneg (hF x)) one_pos
      ha (by rw [list_sum_map_zero]; exact zero_le_one)
      (by rw [list_sum_map_zero]; positivity) (hc.1.trans (by linarith))
      (hc.2.trans (by linarith))
    simp only [mul_zero, zero_div, add_zero, one_mul] at hnum
    exact hnum
  have hnu := nu_pathPairSum_le (jet3 (matNormPair d) (1 / a) ht)
    (fun x (k : Fin 3) ↦ W x * F x k) ℓ hB
  have h1' : (jet3 (matNormPair d) (1 / a) ht).nu 1 = Real.sqrt (d : ℝ) := by
    rw [jet3_nu_one]
    exact frobNorm_one d
  rw [h1'] at hnu
  have key := diff3Le_of_jet (pathPairSum (fun x (k : Fin 3) ↦ W x * F x k) ℓ) ha ht hnu
  have hD : 1 / 192 ^ 2 * (Real.sqrt (d : ℝ) * (192 ^ 2 * (Real.exp 5 * Real.sqrt (d : ℝ)))) =
      (d : ℝ) * Real.exp 5 := by
    have h := Real.mul_self_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
    linear_combination Real.exp 5 * h
  rw [hD] at key
  have e : (fun (k : Fin 3) ↦ matPairMean (fun x ↦ W x * F x k) ℓ) =
      fun k ↦ pairTr (pathPairSum (fun x (k : Fin 3) ↦ W x * F x k) ℓ k) := by
    funext k
    rw [pathPairSum_apply_one]
    rfl
  rw [e]
  exact key


end

end Aperanton.PairMeanOfThePathsOverSeveralBackgrounds4D
