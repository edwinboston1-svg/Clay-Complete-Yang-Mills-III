/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RadiusOfThePathsOfACoarseLinkAndItsLogarithmOverOneTwoAndThreeBackgrounds4D

/-!
# The lower orders of the differences of the radius of the paths over two and three backgrounds

Namespace `Aperanton.LowerOrdersOfTheRadiusOfThePathsOverSeveralBackgrounds4D`.

## What it binds
The iterated differences on a gauge ball and the interpolating polynomials of a family on nodes
(root 2117), the families with bounds of their differences `Diff33Le`, `Diff23Le` and the mean
over the pairs of the paths `matPairMean` (root 2122), the root of half and its logarithm on a
disc, the radius of the paths for a field of matrices `matPathRadius` and the radius of the
paths `rangePathRadius` of a field of the matrix range (roots 2126, 2109).

## What it proves
* `iterDiff_one_one`, `iterDiff_two_zero`, `iterDiff_two_one`, `norm_mixed11_comp_le`,
  `norm_second20_comp_le`, `norm_mixed21_comp_le`, `abs_mixed11_comp_le`,
  `abs_second20_comp_le`, `abs_mixed21_comp_le`: THE LOWER ORDERS OF A HOLOMORPHIC FUNCTION OF A
  FAMILY. For `g` differentiable and at most `M` on a disc and a family whose interpolating
  polynomial maps a polydisc of the radii `T₁`, `T₂` into it: the orders one and one of `g` of
  the family on two times three nodes are at most `48 M / (T₁ T₂)`, the second order in the
  rows on three times three nodes at most `64 M / T₁ ^ 2`, the orders two and one at most
  `1152 M / (T₁ ^ 2 T₂)`.
* `half_le_of_diff33`, `half_le_of_diff23`, `abs_mixed11_comp_of_diff23`,
  `abs_second20_comp_of_diff33`, `abs_mixed21_comp_of_diff33`: the same for a real family with
  `Diff23Le R D Δ a` or `Diff33Le R D σ a` in the window `72 D Δ ≤ 1`, `72 D a ≤ 1`:
  `48 M (6 D) ^ 2 Δ a`, `64 M (6 D) ^ 2 σ ^ 2`, `1152 M (6 D) ^ 3 σ ^ 2 a`; every value of
  such a family is at least `1 / 2`.
* `half_le_sqrt_half`, `abs_sqrt_half_sub_le`, `abs_log_sub_log_le_of_half_le`,
  `abs_diff10_sqrt_half_of_diff23`: THE FIRST ORDER BY A DIRECT BOUND. The roots of half of two
  reals at least `1 / 2` differ by at most half their distance, the logarithms of two reals at
  least `1 / 2` by at most twice their distance; for a family with `Diff23Le R D Δ a`, the
  middle value of the first row at least `1` and `D Δ ≤ 1 / 2`, the roots of half the middle
  values of the two rows differ by at most `D Δ / 2` and their logarithms by at most `D Δ`.
* `abs_mixed11_sqrt_half_of_diff23`, `abs_mixed11_log_sqrt_half_of_diff23`,
  `abs_second20_sqrt_half_of_diff33`, `abs_second20_log_sqrt_half_of_diff33`,
  `abs_mixed21_sqrt_half_of_diff33`, `abs_mixed21_log_sqrt_half_of_diff33`: the orders
  one-one, two-zero and two-one of the root of half a family and of the logarithm of that
  root.
* `abs_diff10_matPathRadius_le`, `abs_mixed11_matPathRadius_le`,
  `abs_second20_matPathRadius_le`, `abs_mixed21_matPathRadius_le`,
  `abs_lower_rangePathRadius_two_le`, `abs_lower_rangePathRadius_three_le`: THE LOWER ORDERS OF
  THE RADIUS OF THE PATHS AND OF ITS LOGARITHM. Over two backgrounds at the distances `δ x`
  with sums at most `Δ / 2` over the ten links of every path: the first difference over the
  backgrounds at most `d exp 5 Δ / 2` (the logarithm: `d exp 5 Δ`) and its change between the
  outer points of the chart at most a number times `Δ a`; over three backgrounds: the second
  difference over the backgrounds at most a number times `σ ^ 2` and its change between the
  outer points of the chart at most a number times `σ ^ 2 a`; for fields of matrices and for
  fields of the matrix range of a compact connected simple Lie group.

## Its place
The system for the second difference of the frames of three coarse fields reads the first
variation of the classical part along one chart step over three backgrounds, and the changes
of the first order in the step of the coarse field. For the radius of the paths of an active
coarse link and for its logarithm these are the orders one-zero and one-one over two
backgrounds and the orders two-zero and two-one over three; the orders zero-two, one-two and
two-two are in root 2126. They work towards the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066).

## Domain of the theorems
The scalar statements for every real family; the statements on the matrices for the complex
square matrices of every size and all four-dimensional periodic lattices; the last statements
for every compact connected simple Lie group in its carrier.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.LowerOrdersOfTheRadiusOfThePathsOverSeveralBackgrounds4D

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

open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.PairMeanOfThePathsOverSeveralBackgrounds4D

open Aperanton.RadiusOfThePathsOverSeveralBackgrounds4D

noncomputable section

/-! ## Section 1. Iterated differences of the lower orders at the nodes -/

theorem norm_two_complex : ‖(2 : ℂ)‖ = 2 := RCLike.norm_ofNat 2

/-- The iterated difference of the orders one and one of a function of the plane, the step of
    the second variable from the node `-1` to the node `1`. -/
theorem iterDiff_one_one (W : ℂ × ℂ → ℂ) :
    iterDiff [((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (2 : ℂ))] W ((0 : ℂ), (-1 : ℂ)) =
      (W (1, 1) - W (0, 1)) - (W (1, -1) - W (0, -1)) := by
  simp only [iterDiff, Prod.mk_add_mk]
  norm_num

/-- The iterated difference of the second order in the first variable, at the middle node of
    the second. -/
theorem iterDiff_two_zero (W : ℂ × ℂ → ℂ) :
    iterDiff [((1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))] W ((-1 : ℂ), (0 : ℂ)) =
      W (1, 0) + W (-1, 0) - W (0, 0) - W (0, 0) := by
  simp only [iterDiff, Prod.mk_add_mk]
  norm_num
  ring

/-- The iterated difference of the orders two and one of a function of the plane, the step of
    the second variable from the node `-1` to the node `1`. -/
theorem iterDiff_two_one (W : ℂ × ℂ → ℂ) :
    iterDiff [((1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (2 : ℂ))] W
        ((-1 : ℂ), (-1 : ℂ)) =
      (W (1, 1) + W (-1, 1) - W (0, 1) - W (0, 1)) -
        (W (1, -1) + W (-1, -1) - W (0, -1) - W (0, -1)) := by
  simp only [iterDiff, Prod.mk_add_mk]
  norm_num
  ring

/-! ## Section 2. The lower orders of a holomorphic function of a family -/

/-- **TWO TIMES THREE NODES, THE ORDERS ONE AND ONE.** For `g` differentiable and at most `M` on
    the disc of the radius `r` around `c`, and a family whose interpolating polynomial maps the
    polydisc of the radii `T₁ ≥ 4`, `T₂ ≥ 12` into that disc: the change over the two rows of
    the difference of the outer values is at most `48 M / (T₁ T₂)`. -/
theorem norm_mixed11_comp_le (R : Fin 2 → Fin 3 → ℂ) (g : ℂ → ℂ) (c : ℂ) {r M T₁ T₂ : ℝ}
    (hT₁ : 4 ≤ T₁) (hT₂ : 12 ≤ T₂)
    (hg : ∀ w : ℂ, ‖w - c‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hp : ∀ w₁ w₂ : ℂ, ‖w₁‖ ≤ T₁ → ‖w₂‖ ≤ T₂ → ‖interp23 R w₁ w₂ - c‖ ≤ r) :
    ‖(g (R 1 2) - g (R 0 2)) - (g (R 1 0) - g (R 0 0))‖ ≤ 48 * M / (T₁ * T₂) := by
  have h₁ : 0 < T₁ := by linarith
  have h₂ : 0 < T₂ := by linarith
  have hW : ∀ z : ℂ × ℂ, polyGauge T₁ T₂ z ≤ 1 →
      DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ g (interp23 R z.1 z.2)) z := fun z hz ↦ by
    obtain ⟨a1, a2⟩ := norm_le_of_polyGauge_le_one h₁ h₂ hz
    exact (hg _ (hp _ _ a1 a2)).1.comp z (differentiable_interp23 R z)
  have hM : ∀ z : ℂ × ℂ, polyGauge T₁ T₂ z ≤ 1 → ‖g (interp23 R z.1 z.2)‖ ≤ M := fun z hz ↦ by
    obtain ⟨a1, a2⟩ := norm_le_of_polyGauge_le_one h₁ h₂ hz
    exact (hg _ (hp _ _ a1 a2)).2
  have e2 : (1 : ℝ) / T₂ ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hT₂
  have c1 : T₁ / 2 * (1 / T₁) = 1 / 2 := by
    rw [div_mul_eq_mul_div, mul_one_div_cancel h₁.ne']
  have c2 : T₂ / 6 * (2 / T₂) = 1 / 3 := by
    field_simp
    norm_num
  have key := norm_iterDiff_le_of_gauge (N := polyGauge T₁ T₂) polyGauge_smul
    (polyGauge_nonneg h₁) (polyGauge_add_le h₁ h₂)
    [(((1 : ℂ), (0 : ℂ)), T₁ / 2), (((0 : ℂ), (2 : ℂ)), T₂ / 6)]
    (fun z : ℂ × ℂ ↦ g (interp23 R z.1 z.2)) 1 M hW hM
    (fun p hp ↦ by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with h | h <;> rw [h] <;> dsimp only <;> linarith)
    ((0 : ℂ), (-1 : ℂ))
    (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, polyGauge_mk,
        norm_neg, norm_one, norm_zero, norm_two_complex, zero_div, add_zero]
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ 1 / T₁),
        max_eq_right (by positivity : (0 : ℝ) ≤ 1 / T₂),
        max_eq_right (by positivity : (0 : ℝ) ≤ 2 / T₂), c1, c2]
      linarith)
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.prod_cons,
    List.prod_nil] at key
  rw [iterDiff_one_one] at key
  simp only [interp23_one, interp23_zero, interp3_one, interp3_neg_one] at key
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · rfl
  · ring

/-- **THREE TIMES THREE NODES, THE SECOND ORDER IN THE FIRST VARIABLE.** With the polydisc of
    the radii `T₁ ≥ 8`, `T₂ > 0`: the second difference over the three rows of the middle
    values is at most `64 M / T₁ ^ 2`. -/
theorem norm_second20_comp_le (R : Fin 3 → Fin 3 → ℂ) (g : ℂ → ℂ) (c : ℂ) {r M T₁ T₂ : ℝ}
    (hT₁ : 8 ≤ T₁) (h₂ : 0 < T₂)
    (hg : ∀ w : ℂ, ‖w - c‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hp : ∀ w₁ w₂ : ℂ, ‖w₁‖ ≤ T₁ → ‖w₂‖ ≤ T₂ → ‖interp33 R w₁ w₂ - c‖ ≤ r) :
    ‖g (R 2 1) + g (R 0 1) - g (R 1 1) - g (R 1 1)‖ ≤ 64 * M / T₁ ^ 2 := by
  have h₁ : 0 < T₁ := by linarith
  have hW : ∀ z : ℂ × ℂ, polyGauge T₁ T₂ z ≤ 1 →
      DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ g (interp33 R z.1 z.2)) z := fun z hz ↦ by
    obtain ⟨a1, a2⟩ := norm_le_of_polyGauge_le_one h₁ h₂ hz
    exact (hg _ (hp _ _ a1 a2)).1.comp z (differentiable_interp33 R z)
  have hM : ∀ z : ℂ × ℂ, polyGauge T₁ T₂ z ≤ 1 → ‖g (interp33 R z.1 z.2)‖ ≤ M := fun z hz ↦ by
    obtain ⟨a1, a2⟩ := norm_le_of_polyGauge_le_one h₁ h₂ hz
    exact (hg _ (hp _ _ a1 a2)).2
  have e1 : (1 : ℝ) / T₁ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hT₁
  have c1 : T₁ / 4 * (1 / T₁) = 1 / 4 := by
    rw [div_mul_eq_mul_div, mul_one_div_cancel h₁.ne']
  have key := norm_iterDiff_le_of_gauge (N := polyGauge T₁ T₂) polyGauge_smul
    (polyGauge_nonneg h₁) (polyGauge_add_le h₁ h₂)
    [(((1 : ℂ), (0 : ℂ)), T₁ / 4), (((1 : ℂ), (0 : ℂ)), T₁ / 4)]
    (fun z : ℂ × ℂ ↦ g (interp33 R z.1 z.2)) 1 M hW hM
    (fun p hp ↦ by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with h | h <;> rw [h] <;> dsimp only <;> linarith)
    ((-1 : ℂ), (0 : ℂ))
    (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, polyGauge_mk,
        norm_neg, norm_one, norm_zero, zero_div, add_zero]
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ 1 / T₁), c1]
      linarith)
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.prod_cons,
    List.prod_nil] at key
  rw [iterDiff_two_zero] at key
  simp only [interp33_one, interp33_neg_one, interp33_zero, interp3_zero] at key
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · rfl
  · ring

/-- **THREE TIMES THREE NODES, THE ORDERS TWO AND ONE.** With the polydisc of the radii
    `T₁, T₂ ≥ 12`: the second difference over the three rows of the difference of the outer
    values is at most `1152 M / (T₁ ^ 2 T₂)`. -/
theorem norm_mixed21_comp_le (R : Fin 3 → Fin 3 → ℂ) (g : ℂ → ℂ) (c : ℂ) {r M T₁ T₂ : ℝ}
    (hT₁ : 12 ≤ T₁) (hT₂ : 12 ≤ T₂)
    (hg : ∀ w : ℂ, ‖w - c‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hp : ∀ w₁ w₂ : ℂ, ‖w₁‖ ≤ T₁ → ‖w₂‖ ≤ T₂ → ‖interp33 R w₁ w₂ - c‖ ≤ r) :
    ‖(g (R 2 2) + g (R 0 2) - g (R 1 2) - g (R 1 2)) -
        (g (R 2 0) + g (R 0 0) - g (R 1 0) - g (R 1 0))‖ ≤ 1152 * M / (T₁ ^ 2 * T₂) := by
  have h₁ : 0 < T₁ := by linarith
  have h₂ : 0 < T₂ := by linarith
  have hW : ∀ z : ℂ × ℂ, polyGauge T₁ T₂ z ≤ 1 →
      DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ g (interp33 R z.1 z.2)) z := fun z hz ↦ by
    obtain ⟨a1, a2⟩ := norm_le_of_polyGauge_le_one h₁ h₂ hz
    exact (hg _ (hp _ _ a1 a2)).1.comp z (differentiable_interp33 R z)
  have hM : ∀ z : ℂ × ℂ, polyGauge T₁ T₂ z ≤ 1 → ‖g (interp33 R z.1 z.2)‖ ≤ M := fun z hz ↦ by
    obtain ⟨a1, a2⟩ := norm_le_of_polyGauge_le_one h₁ h₂ hz
    exact (hg _ (hp _ _ a1 a2)).2
  have e1 : (1 : ℝ) / T₁ ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hT₁
  have e2 : (1 : ℝ) / T₂ ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hT₂
  have c1 : T₁ / 6 * (1 / T₁) = 1 / 6 := by
    rw [div_mul_eq_mul_div, mul_one_div_cancel h₁.ne']
  have c2 : T₂ / 4 * (2 / T₂) = 1 / 2 := by
    field_simp
    norm_num
  have key := norm_iterDiff_le_of_gauge (N := polyGauge T₁ T₂) polyGauge_smul
    (polyGauge_nonneg h₁) (polyGauge_add_le h₁ h₂)
    [(((1 : ℂ), (0 : ℂ)), T₁ / 6), (((1 : ℂ), (0 : ℂ)), T₁ / 6),
      (((0 : ℂ), (2 : ℂ)), T₂ / 4)]
    (fun z : ℂ × ℂ ↦ g (interp33 R z.1 z.2)) 1 M hW hM
    (fun p hp ↦ by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with h | h | h <;> rw [h] <;> dsimp only <;> linarith)
    ((-1 : ℂ), (-1 : ℂ))
    (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, polyGauge_mk,
        norm_neg, norm_one, norm_zero, norm_two_complex, zero_div, add_zero]
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ 1 / T₁),
        max_eq_right (by positivity : (0 : ℝ) ≤ 2 / T₂), c1, c2]
      have hmax : max (1 / T₁) (1 / T₂) ≤ 1 / 12 := max_le e1 e2
      linarith)
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.prod_cons,
    List.prod_nil] at key
  rw [iterDiff_two_one] at key
  simp only [interp33_one, interp33_neg_one, interp33_zero, interp3_one, interp3_neg_one] at key
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · rfl
  · ring

/-! ## Section 3. Real families -/

/-- The orders one and one of a function of a real family on two times three nodes, with the
    hypotheses of `abs_mixed12_comp_le` of root 2117: at most `48 M / (T₁ T₂)`. -/
theorem abs_mixed11_comp_le (R : Fin 2 → Fin 3 → ℝ) (gr : ℝ → ℝ) (g : ℂ → ℂ)
    {r M T₁ T₂ n₀₁ n₀₂ m₁₀ m₁₁ m₁₂ : ℝ} (hT₁ : 4 ≤ T₁) (hT₂ : 12 ≤ T₂)
    (hg : ∀ w : ℂ, ‖w - ((R 0 1 : ℝ) : ℂ)‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ b k, g ((R b k : ℝ) : ℂ) = ((gr (R b k) : ℝ) : ℂ))
    (h01 : |R 0 2 - R 0 0| ≤ n₀₁) (h02 : |R 0 2 + R 0 0 - R 0 1 - R 0 1| ≤ n₀₂)
    (h10 : |R 1 1 - R 0 1| ≤ m₁₀) (h11 : |(R 1 2 - R 0 2) - (R 1 0 - R 0 0)| ≤ m₁₁)
    (h12 : |mixed12 R| ≤ m₁₂)
    (hsum : n₀₁ / 2 * T₂ + n₀₂ / 2 * T₂ ^ 2 +
      T₁ * (m₁₀ + m₁₁ / 2 * T₂ + m₁₂ / 2 * T₂ ^ 2) ≤ r) :
    |(gr (R 1 2) - gr (R 0 2)) - (gr (R 1 0) - gr (R 0 0))| ≤ 48 * M / (T₁ * T₂) := by
  have key := norm_mixed11_comp_le (fun b k ↦ ((R b k : ℝ) : ℂ)) g ((R 0 1 : ℝ) : ℂ) hT₁ hT₂ hg
    (fun w₁ w₂ hw₁ hw₂ ↦ (norm_interp23_ofReal_sub_le R hw₁ hw₂ h01 h02 h10 h11 h12).trans hsum)
  simpa only [hreal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using key

/-- The second order in the rows of a function of a real family on three times three nodes,
    with the hypotheses of `abs_mixed22_comp_le` of root 2117: at most `64 M / T₁ ^ 2`. -/
theorem abs_second20_comp_le (R : Fin 3 → Fin 3 → ℝ) (gr : ℝ → ℝ) (g : ℂ → ℂ)
    {r M T₁ T₂ n₀₁ n₀₂ n₁₀ n₁₁ n₁₂ n₂₀ n₂₁ n₂₂ : ℝ} (hT₁ : 8 ≤ T₁) (hT₂ : 0 < T₂)
    (hg : ∀ w : ℂ, ‖w - ((R 1 1 : ℝ) : ℂ)‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ b k, g ((R b k : ℝ) : ℂ) = ((gr (R b k) : ℝ) : ℂ))
    (h01 : |R 1 2 - R 1 0| ≤ n₀₁) (h02 : |R 1 2 + R 1 0 - R 1 1 - R 1 1| ≤ n₀₂)
    (h10 : |R 2 1 - R 0 1| ≤ n₁₀) (h11 : |(R 2 2 - R 0 2) - (R 2 0 - R 0 0)| ≤ n₁₁)
    (h12 : |(R 2 2 + R 2 0 - R 2 1 - R 2 1) - (R 0 2 + R 0 0 - R 0 1 - R 0 1)| ≤ n₁₂)
    (h20 : |R 2 1 + R 0 1 - R 1 1 - R 1 1| ≤ n₂₀)
    (h21 : |(R 2 2 + R 0 2 - R 1 2 - R 1 2) - (R 2 0 + R 0 0 - R 1 0 - R 1 0)| ≤ n₂₁)
    (h22 : |mixed22 R| ≤ n₂₂)
    (hsum : n₀₁ / 2 * T₂ + n₀₂ / 2 * T₂ ^ 2 +
      (n₁₀ + n₁₁ / 2 * T₂ + n₁₂ / 2 * T₂ ^ 2) / 2 * T₁ +
      (n₂₀ + n₂₁ / 2 * T₂ + n₂₂ / 2 * T₂ ^ 2) / 2 * T₁ ^ 2 ≤ r) :
    |gr (R 2 1) + gr (R 0 1) - gr (R 1 1) - gr (R 1 1)| ≤ 64 * M / T₁ ^ 2 := by
  have key := norm_second20_comp_le (fun b k ↦ ((R b k : ℝ) : ℂ)) g ((R 1 1 : ℝ) : ℂ) hT₁ hT₂ hg
    (fun w₁ w₂ hw₁ hw₂ ↦ (norm_interp33_ofReal_sub_le R hw₁ hw₂ h01 h02 h10 h11 h12 h20 h21
      h22).trans hsum)
  simpa only [hreal, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs] using key

/-- The orders two and one of a function of a real family on three times three nodes: at most
    `1152 M / (T₁ ^ 2 T₂)`. -/
theorem abs_mixed21_comp_le (R : Fin 3 → Fin 3 → ℝ) (gr : ℝ → ℝ) (g : ℂ → ℂ)
    {r M T₁ T₂ n₀₁ n₀₂ n₁₀ n₁₁ n₁₂ n₂₀ n₂₁ n₂₂ : ℝ} (hT₁ : 12 ≤ T₁) (hT₂ : 12 ≤ T₂)
    (hg : ∀ w : ℂ, ‖w - ((R 1 1 : ℝ) : ℂ)‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ b k, g ((R b k : ℝ) : ℂ) = ((gr (R b k) : ℝ) : ℂ))
    (h01 : |R 1 2 - R 1 0| ≤ n₀₁) (h02 : |R 1 2 + R 1 0 - R 1 1 - R 1 1| ≤ n₀₂)
    (h10 : |R 2 1 - R 0 1| ≤ n₁₀) (h11 : |(R 2 2 - R 0 2) - (R 2 0 - R 0 0)| ≤ n₁₁)
    (h12 : |(R 2 2 + R 2 0 - R 2 1 - R 2 1) - (R 0 2 + R 0 0 - R 0 1 - R 0 1)| ≤ n₁₂)
    (h20 : |R 2 1 + R 0 1 - R 1 1 - R 1 1| ≤ n₂₀)
    (h21 : |(R 2 2 + R 0 2 - R 1 2 - R 1 2) - (R 2 0 + R 0 0 - R 1 0 - R 1 0)| ≤ n₂₁)
    (h22 : |mixed22 R| ≤ n₂₂)
    (hsum : n₀₁ / 2 * T₂ + n₀₂ / 2 * T₂ ^ 2 +
      (n₁₀ + n₁₁ / 2 * T₂ + n₁₂ / 2 * T₂ ^ 2) / 2 * T₁ +
      (n₂₀ + n₂₁ / 2 * T₂ + n₂₂ / 2 * T₂ ^ 2) / 2 * T₁ ^ 2 ≤ r) :
    |(gr (R 2 2) + gr (R 0 2) - gr (R 1 2) - gr (R 1 2)) -
        (gr (R 2 0) + gr (R 0 0) - gr (R 1 0) - gr (R 1 0))| ≤ 1152 * M / (T₁ ^ 2 * T₂) := by
  have key := norm_mixed21_comp_le (fun b k ↦ ((R b k : ℝ) : ℂ)) g ((R 1 1 : ℝ) : ℂ) hT₁ hT₂ hg
    (fun w₁ w₂ hw₁ hw₂ ↦ (norm_interp33_ofReal_sub_le R hw₁ hw₂ h01 h02 h10 h11 h12 h20 h21
      h22).trans hsum)
  simpa only [hreal, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs] using key

/-! ## Section 4. Families with bounds of their differences -/

/-- Every value of a family with `Diff33Le`, the middle value at least `1` and the window
    `72 D σ ≤ 1`, `72 D a ≤ 1`, is at least `1 / 2`. -/
theorem half_le_of_diff33 {R : Fin 3 → Fin 3 → ℝ} {D σ a : ℝ} (hR : Diff33Le R D σ a)
    (hσ : 0 < σ) (ha : 0 < a) (hσ' : 72 * D * σ ≤ 1) (ha' : 72 * D * a ≤ 1)
    (hmid : 1 ≤ R 1 1) (b k : Fin 3) : 1 / 2 ≤ R b k := by
  have hD : 1 ≤ D := hmid.trans ((le_abs_self _).trans hR.mid)
  obtain ⟨hv, hv0, hv6, hT₁⟩ := inv_six_facts hD hσ hσ'
  obtain ⟨-, -, -, hT₂⟩ := inv_six_facts hD ha ha'
  have hsum := diff33_sum_le hσ ha hv hv0 hv6
  have h := (norm_interp33_ofReal_sub_le R
    ((norm_nodeC_le b).trans (by linarith : (1 : ℝ) ≤ 1 / (6 * D) / σ))
    ((norm_nodeC_le k).trans (by linarith : (1 : ℝ) ≤ 1 / (6 * D) / a))
    hR.d01 hR.d02 hR.d10 hR.d11 hR.d12 hR.d20 hR.d21 hR.d22).trans hsum
  rw [interp33_nodeC] at h
  have h' : ‖((R b k - R 1 1 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.ofReal_sub]
    exact h
  rw [Complex.norm_real, Real.norm_eq_abs] at h'
  linarith [(abs_le.mp h').1]

/-- The same for a family with `Diff23Le`. -/
theorem half_le_of_diff23 {R : Fin 2 → Fin 3 → ℝ} {D Δ a : ℝ} (hR : Diff23Le R D Δ a)
    (hΔ : 0 < Δ) (ha : 0 < a) (hΔ' : 72 * D * Δ ≤ 1) (ha' : 72 * D * a ≤ 1)
    (hmid : 1 ≤ R 0 1) (b : Fin 2) (k : Fin 3) : 1 / 2 ≤ R b k := by
  have hD : 1 ≤ D := hmid.trans ((le_abs_self _).trans hR.mid)
  obtain ⟨hv, hv0, hv6, hT₁⟩ := inv_six_facts hD hΔ hΔ'
  obtain ⟨-, -, -, hT₂⟩ := inv_six_facts hD ha ha'
  have hsum := diff23_sum_le hΔ ha hv hv0 hv6
  have h := (norm_interp23_ofReal_sub_le R
    ((norm_nodeB_le b).trans (by linarith : (1 : ℝ) ≤ 1 / (6 * D) / Δ))
    ((norm_nodeC_le k).trans (by linarith : (1 : ℝ) ≤ 1 / (6 * D) / a))
    hR.d01 hR.d02 hR.d10 hR.d11 hR.d12).trans hsum
  rw [interp23_node] at h
  have h' : ‖((R b k - R 0 1 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.ofReal_sub]
    exact h
  rw [Complex.norm_real, Real.norm_eq_abs] at h'
  linarith [(abs_le.mp h').1]

/-- **TWO TIMES THREE NODES, THE ORDERS ONE AND ONE.** For a real family with
    `Diff23Le R D Δ a`, the middle value of the first row at least `1`, `72 D Δ ≤ 1`,
    `72 D a ≤ 1`, and a function differentiable and at most `M` on the disc of the radius
    `1 / 2` around that value: at most `48 M (6 D) ^ 2 Δ a`. -/
theorem abs_mixed11_comp_of_diff23 {R : Fin 2 → Fin 3 → ℝ} {D Δ a M : ℝ}
    (hR : Diff23Le R D Δ a) (hΔ : 0 < Δ) (ha : 0 < a) (hΔ' : 72 * D * Δ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (gr : ℝ → ℝ) (g : ℂ → ℂ)
    (hg : ∀ w : ℂ, ‖w - ((R 0 1 : ℝ) : ℂ)‖ ≤ 1 / 2 → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ p : ℝ, 1 / 2 ≤ p → g ((p : ℝ) : ℂ) = ((gr p : ℝ) : ℂ)) (hmid : 1 ≤ R 0 1) :
    |(gr (R 1 2) - gr (R 0 2)) - (gr (R 1 0) - gr (R 0 0))| ≤
      48 * M * (6 * D) ^ 2 * Δ * a := by
  have hD : 1 ≤ D := hmid.trans ((le_abs_self _).trans hR.mid)
  have hD0 : 0 < D := by linarith
  obtain ⟨hv, hv0, hv6, hT₁⟩ := inv_six_facts hD hΔ hΔ'
  obtain ⟨-, -, -, hT₂⟩ := inv_six_facts hD ha ha'
  have hsum := diff23_sum_le hΔ ha hv hv0 hv6
  have hnode := half_le_of_diff23 hR hΔ ha hΔ' ha' hmid
  have key := abs_mixed11_comp_le R gr g (by linarith : (4 : ℝ) ≤ 1 / (6 * D) / Δ) hT₂ hg
    (fun b k ↦ hreal (R b k) (hnode b k)) hR.d01 hR.d02 hR.d10 hR.d11 hR.d12 hsum
  refine key.trans (le_of_eq ?_)
  field_simp

/-- **THREE TIMES THREE NODES, THE SECOND ORDER IN THE ROWS.** For a real family with
    `Diff33Le R D σ a` in the window: at most `64 M (6 D) ^ 2 σ ^ 2`. -/
theorem abs_second20_comp_of_diff33 {R : Fin 3 → Fin 3 → ℝ} {D σ a M : ℝ}
    (hR : Diff33Le R D σ a) (hσ : 0 < σ) (ha : 0 < a) (hσ' : 72 * D * σ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (gr : ℝ → ℝ) (g : ℂ → ℂ)
    (hg : ∀ w : ℂ, ‖w - ((R 1 1 : ℝ) : ℂ)‖ ≤ 1 / 2 → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ p : ℝ, 1 / 2 ≤ p → g ((p : ℝ) : ℂ) = ((gr p : ℝ) : ℂ)) (hmid : 1 ≤ R 1 1) :
    |gr (R 2 1) + gr (R 0 1) - gr (R 1 1) - gr (R 1 1)| ≤ 64 * M * (6 * D) ^ 2 * σ ^ 2 := by
  have hD : 1 ≤ D := hmid.trans ((le_abs_self _).trans hR.mid)
  have hD0 : 0 < D := by linarith
  obtain ⟨hv, hv0, hv6, hT₁⟩ := inv_six_facts hD hσ hσ'
  obtain ⟨-, -, -, hT₂⟩ := inv_six_facts hD ha ha'
  have hsum := diff33_sum_le hσ ha hv hv0 hv6
  have hnode := half_le_of_diff33 hR hσ ha hσ' ha' hmid
  have key := abs_second20_comp_le R gr g (by linarith : (8 : ℝ) ≤ 1 / (6 * D) / σ)
    (by linarith : (0 : ℝ) < 1 / (6 * D) / a) hg
    (fun b k ↦ hreal (R b k) (hnode b k))
    hR.d01 hR.d02 hR.d10 hR.d11 hR.d12 hR.d20 hR.d21 hR.d22 hsum
  refine key.trans (le_of_eq ?_)
  field_simp

/-- **THREE TIMES THREE NODES, THE ORDERS TWO AND ONE.** For a real family with
    `Diff33Le R D σ a` in the window: at most `1152 M (6 D) ^ 3 σ ^ 2 a`. -/
theorem abs_mixed21_comp_of_diff33 {R : Fin 3 → Fin 3 → ℝ} {D σ a M : ℝ}
    (hR : Diff33Le R D σ a) (hσ : 0 < σ) (ha : 0 < a) (hσ' : 72 * D * σ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (gr : ℝ → ℝ) (g : ℂ → ℂ)
    (hg : ∀ w : ℂ, ‖w - ((R 1 1 : ℝ) : ℂ)‖ ≤ 1 / 2 → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ p : ℝ, 1 / 2 ≤ p → g ((p : ℝ) : ℂ) = ((gr p : ℝ) : ℂ)) (hmid : 1 ≤ R 1 1) :
    |(gr (R 2 2) + gr (R 0 2) - gr (R 1 2) - gr (R 1 2)) -
        (gr (R 2 0) + gr (R 0 0) - gr (R 1 0) - gr (R 1 0))| ≤
      1152 * M * (6 * D) ^ 3 * σ ^ 2 * a := by
  have hD : 1 ≤ D := hmid.trans ((le_abs_self _).trans hR.mid)
  have hD0 : 0 < D := by linarith
  obtain ⟨hv, hv0, hv6, hT₁⟩ := inv_six_facts hD hσ hσ'
  obtain ⟨-, -, -, hT₂⟩ := inv_six_facts hD ha ha'
  have hsum := diff33_sum_le hσ ha hv hv0 hv6
  have hnode := half_le_of_diff33 hR hσ ha hσ' ha' hmid
  have key := abs_mixed21_comp_le R gr g hT₁ hT₂ hg
    (fun b k ↦ hreal (R b k) (hnode b k))
    hR.d01 hR.d02 hR.d10 hR.d11 hR.d12 hR.d20 hR.d21 hR.d22 hsum
  refine key.trans (le_of_eq ?_)
  field_simp

/-! ## Section 5. The root of half and its logarithm: the first order by a direct bound -/

theorem half_le_sqrt_half {p : ℝ} (hp : 1 / 2 ≤ p) : 1 / 2 ≤ Real.sqrt (p / 2) := by
  have h : Real.sqrt ((1 / 2 : ℝ) ^ 2) ≤ Real.sqrt (p / 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h

/-- The roots of half of two reals at least `1 / 2` differ by at most half their distance. -/
theorem abs_sqrt_half_sub_le {p q : ℝ} (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) :
    |Real.sqrt (p / 2) - Real.sqrt (q / 2)| ≤ |p - q| / 2 := by
  have hu := half_le_sqrt_half hp
  have hv := half_le_sqrt_half hq
  have hsu : Real.sqrt (p / 2) ^ 2 = p / 2 := Real.sq_sqrt (by linarith)
  have hsv : Real.sqrt (q / 2) ^ 2 = q / 2 := Real.sq_sqrt (by linarith)
  have hprod : (Real.sqrt (p / 2) - Real.sqrt (q / 2)) *
      (Real.sqrt (p / 2) + Real.sqrt (q / 2)) = (p - q) / 2 := by
    have e : (Real.sqrt (p / 2) - Real.sqrt (q / 2)) *
        (Real.sqrt (p / 2) + Real.sqrt (q / 2)) =
        Real.sqrt (p / 2) ^ 2 - Real.sqrt (q / 2) ^ 2 := by ring
    rw [e, hsu, hsv]
    ring
  have hpos : 0 ≤ Real.sqrt (p / 2) + Real.sqrt (q / 2) := by linarith
  have habs : |Real.sqrt (p / 2) - Real.sqrt (q / 2)| *
      (Real.sqrt (p / 2) + Real.sqrt (q / 2)) = |p - q| / 2 := by
    have h := congrArg abs hprod
    rw [abs_mul, abs_of_nonneg hpos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  have hle : |Real.sqrt (p / 2) - Real.sqrt (q / 2)| ≤
      |Real.sqrt (p / 2) - Real.sqrt (q / 2)| * (Real.sqrt (p / 2) + Real.sqrt (q / 2)) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  linarith

/-- The logarithms of two reals at least `1 / 2` differ by at most twice their distance. -/
theorem abs_log_sub_log_le_of_half_le {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) :
    |Real.log u - Real.log v| ≤ 2 * |u - v| := by
  have key : ∀ {x y : ℝ}, 1 / 2 ≤ x → 1 / 2 ≤ y →
      Real.log x - Real.log y ≤ 2 * |x - y| := by
    intro x y hx hy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at h
    have e : x / y - 1 = (x - y) / y := by field_simp
    rw [e] at h
    have h2 : (x - y) / y ≤ |x - y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy0.le
    have h3 : |x - y| / y ≤ 2 * |x - y| := by
      rw [div_le_iff₀ hy0]
      have h4 := mul_nonneg (abs_nonneg (x - y)) (sub_nonneg.mpr hy)
      linarith
    linarith
  have h1 := key hu hv
  have h2 := key hv hu
  rw [abs_sub_comm v u] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **TWO TIMES THREE NODES, THE FIRST ORDER, BY A DIRECT BOUND.** For a real family with
    `Diff23Le R D Δ a`, the middle value of the first row at least `1` and `D Δ ≤ 1 / 2`: the
    roots of half the middle values of the two rows differ by at most `D Δ / 2`, their
    logarithms by at most `D Δ`. -/
theorem abs_diff10_sqrt_half_of_diff23 {R : Fin 2 → Fin 3 → ℝ} {D Δ a : ℝ}
    (hR : Diff23Le R D Δ a) (hΔ' : D * Δ ≤ 1 / 2) (hmid : 1 ≤ R 0 1) :
    |Real.sqrt (R 1 1 / 2) - Real.sqrt (R 0 1 / 2)| ≤ D * Δ / 2 ∧
      |Real.log (Real.sqrt (R 1 1 / 2)) - Real.log (Real.sqrt (R 0 1 / 2))| ≤ D * Δ := by
  have h10 := hR.d10
  have h1 : 1 / 2 ≤ R 1 1 := by linarith [(abs_le.mp h10).1]
  have h0 : 1 / 2 ≤ R 0 1 := by linarith
  have hs := abs_sqrt_half_sub_le h1 h0
  have hl := abs_log_sub_log_le_of_half_le (half_le_sqrt_half h1) (half_le_sqrt_half h0)
  exact ⟨by linarith, by linarith⟩

/-! ## Section 6. The root of half and its logarithm: the orders one-one, two-zero, two-one -/

theorem abs_mixed11_sqrt_half_of_diff23 {R : Fin 2 → Fin 3 → ℝ} {D Δ a : ℝ}
    (hR : Diff23Le R D Δ a) (hΔ : 0 < Δ) (ha : 0 < a) (hΔ' : 72 * D * Δ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ R 0 1) :
    |(Real.sqrt (R 1 2 / 2) - Real.sqrt (R 0 2 / 2)) -
        (Real.sqrt (R 1 0 / 2) - Real.sqrt (R 0 0 / 2))| ≤
      48 * Real.sqrt ((D + 1 / 2) / 2) * (6 * D) ^ 2 * Δ * a :=
  abs_mixed11_comp_of_diff23 hR hΔ ha hΔ' ha' (fun p ↦ Real.sqrt (p / 2)) rootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hR.mid) hw).1)
    (fun _ hp ↦ rootHalf_ofReal (by linarith)) hmid

theorem abs_mixed11_log_sqrt_half_of_diff23 {R : Fin 2 → Fin 3 → ℝ} {D Δ a : ℝ}
    (hR : Diff23Le R D Δ a) (hΔ : 0 < Δ) (ha : 0 < a) (hΔ' : 72 * D * Δ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ R 0 1) :
    |(Real.log (Real.sqrt (R 1 2 / 2)) - Real.log (Real.sqrt (R 0 2 / 2))) -
        (Real.log (Real.sqrt (R 1 0 / 2)) - Real.log (Real.sqrt (R 0 0 / 2)))| ≤
      48 * (((D + 1 / 2) / 2 + 8) / 2) * (6 * D) ^ 2 * Δ * a :=
  abs_mixed11_comp_of_diff23 hR hΔ ha hΔ' ha' (fun p ↦ Real.log (Real.sqrt (p / 2)))
    logRootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hR.mid) hw).2)
    (fun _ hp ↦ logRootHalf_ofReal (by linarith)) hmid

theorem abs_second20_sqrt_half_of_diff33 {R : Fin 3 → Fin 3 → ℝ} {D σ a : ℝ}
    (hR : Diff33Le R D σ a) (hσ : 0 < σ) (ha : 0 < a) (hσ' : 72 * D * σ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ R 1 1) :
    |Real.sqrt (R 2 1 / 2) + Real.sqrt (R 0 1 / 2) - Real.sqrt (R 1 1 / 2) -
        Real.sqrt (R 1 1 / 2)| ≤ 64 * Real.sqrt ((D + 1 / 2) / 2) * (6 * D) ^ 2 * σ ^ 2 :=
  abs_second20_comp_of_diff33 hR hσ ha hσ' ha' (fun p ↦ Real.sqrt (p / 2)) rootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hR.mid) hw).1)
    (fun _ hp ↦ rootHalf_ofReal (by linarith)) hmid

theorem abs_second20_log_sqrt_half_of_diff33 {R : Fin 3 → Fin 3 → ℝ} {D σ a : ℝ}
    (hR : Diff33Le R D σ a) (hσ : 0 < σ) (ha : 0 < a) (hσ' : 72 * D * σ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ R 1 1) :
    |Real.log (Real.sqrt (R 2 1 / 2)) + Real.log (Real.sqrt (R 0 1 / 2)) -
        Real.log (Real.sqrt (R 1 1 / 2)) - Real.log (Real.sqrt (R 1 1 / 2))| ≤
      64 * (((D + 1 / 2) / 2 + 8) / 2) * (6 * D) ^ 2 * σ ^ 2 :=
  abs_second20_comp_of_diff33 hR hσ ha hσ' ha' (fun p ↦ Real.log (Real.sqrt (p / 2)))
    logRootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hR.mid) hw).2)
    (fun _ hp ↦ logRootHalf_ofReal (by linarith)) hmid

theorem abs_mixed21_sqrt_half_of_diff33 {R : Fin 3 → Fin 3 → ℝ} {D σ a : ℝ}
    (hR : Diff33Le R D σ a) (hσ : 0 < σ) (ha : 0 < a) (hσ' : 72 * D * σ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ R 1 1) :
    |(Real.sqrt (R 2 2 / 2) + Real.sqrt (R 0 2 / 2) - Real.sqrt (R 1 2 / 2) -
          Real.sqrt (R 1 2 / 2)) -
        (Real.sqrt (R 2 0 / 2) + Real.sqrt (R 0 0 / 2) - Real.sqrt (R 1 0 / 2) -
          Real.sqrt (R 1 0 / 2))| ≤
      1152 * Real.sqrt ((D + 1 / 2) / 2) * (6 * D) ^ 3 * σ ^ 2 * a :=
  abs_mixed21_comp_of_diff33 hR hσ ha hσ' ha' (fun p ↦ Real.sqrt (p / 2)) rootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hR.mid) hw).1)
    (fun _ hp ↦ rootHalf_ofReal (by linarith)) hmid

theorem abs_mixed21_log_sqrt_half_of_diff33 {R : Fin 3 → Fin 3 → ℝ} {D σ a : ℝ}
    (hR : Diff33Le R D σ a) (hσ : 0 < σ) (ha : 0 < a) (hσ' : 72 * D * σ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ R 1 1) :
    |(Real.log (Real.sqrt (R 2 2 / 2)) + Real.log (Real.sqrt (R 0 2 / 2)) -
          Real.log (Real.sqrt (R 1 2 / 2)) - Real.log (Real.sqrt (R 1 2 / 2))) -
        (Real.log (Real.sqrt (R 2 0 / 2)) + Real.log (Real.sqrt (R 0 0 / 2)) -
          Real.log (Real.sqrt (R 1 0 / 2)) - Real.log (Real.sqrt (R 1 0 / 2)))| ≤
      1152 * (((D + 1 / 2) / 2 + 8) / 2) * (6 * D) ^ 3 * σ ^ 2 * a :=
  abs_mixed21_comp_of_diff33 hR hσ ha hσ' ha' (fun p ↦ Real.log (Real.sqrt (p / 2)))
    logRootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hR.mid) hw).2)
    (fun _ hp ↦ logRootHalf_ofReal (by linarith)) hmid

/-! ## Section 7. The radius of the paths of a coarse link: the lower orders -/

/-- **TWO BACKGROUNDS, THE FIRST ORDER.** With the hypotheses of `diff23Le_matPairMean`, the
    mean over the pairs at the first background and the middle point at least `1`, and
    `d exp 5 Δ ≤ 1 / 2`: the radii of the paths at the two backgrounds differ by at most
    `d exp 5 Δ / 2`, their logarithms by at most `d exp 5 Δ`. -/
theorem abs_diff10_matPathRadius_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W : Link4D Nf → Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (δ n : Link4D Nf → ℝ)
    (hW0 : ∀ x, W x 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW1 : ∀ x, W x 1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hδ : ∀ x, frobNorm (W x 1 - W x 0) ≤ δ x)
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {Δ a : ℝ} (hΔ : 0 < Δ) (ha : 0 < a)
    (h1 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map δ).sum ≤ Δ / 2)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (hΔ' : pairConst d * Δ ≤ 1 / 2)
    (hmid : 1 ≤ matPairMean (fun x ↦ W x 0 * F x 1) ℓ) :
    |matPathRadius (fun x ↦ W x 1 * F x 1) ℓ - matPathRadius (fun x ↦ W x 0 * F x 1) ℓ| ≤
        pairConst d * Δ / 2 ∧
      |Real.log (matPathRadius (fun x ↦ W x 1 * F x 1) ℓ) -
          Real.log (matPathRadius (fun x ↦ W x 0 * F x 1) ℓ)| ≤ pairConst d * Δ := by
  have hD := diff23Le_matPairMean W F δ n hW0 hW1 hδ hF ℓ hΔ ha h1 h3
  have k := abs_diff10_sqrt_half_of_diff23 hD hΔ' hmid
  exact k

/-- **TWO BACKGROUNDS, THE ORDERS ONE AND ONE.** With the hypotheses of
    `abs_mixed12_matPathRadius_le` of root 2126: the change over the two backgrounds of the
    difference of the radius of the paths between the outer points of the chart is at most a
    number times `Δ a`, and the same for its logarithm. -/
theorem abs_mixed11_matPathRadius_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W : Link4D Nf → Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (δ n : Link4D Nf → ℝ)
    (hW0 : ∀ x, W x 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW1 : ∀ x, W x 1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hδ : ∀ x, frobNorm (W x 1 - W x 0) ≤ δ x)
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {Δ a : ℝ} (hΔ : 0 < Δ) (ha : 0 < a)
    (h1 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map δ).sum ≤ Δ / 2)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (hΔ' : 72 * pairConst d * Δ ≤ 1) (ha' : 72 * pairConst d * a ≤ 1)
    (hmid : 1 ≤ matPairMean (fun x ↦ W x 0 * F x 1) ℓ) :
    |(matPathRadius (fun x ↦ W x 1 * F x 2) ℓ - matPathRadius (fun x ↦ W x 0 * F x 2) ℓ) -
          (matPathRadius (fun x ↦ W x 1 * F x 0) ℓ -
            matPathRadius (fun x ↦ W x 0 * F x 0) ℓ)| ≤
        48 * Real.sqrt ((pairConst d + 1 / 2) / 2) * (6 * pairConst d) ^ 2 * Δ * a ∧
      |(Real.log (matPathRadius (fun x ↦ W x 1 * F x 2) ℓ) -
            Real.log (matPathRadius (fun x ↦ W x 0 * F x 2) ℓ)) -
          (Real.log (matPathRadius (fun x ↦ W x 1 * F x 0) ℓ) -
            Real.log (matPathRadius (fun x ↦ W x 0 * F x 0) ℓ))| ≤
        48 * (((pairConst d + 1 / 2) / 2 + 8) / 2) * (6 * pairConst d) ^ 2 * Δ * a := by
  have hD := diff23Le_matPairMean W F δ n hW0 hW1 hδ hF ℓ hΔ ha h1 h3
  have k1 := abs_mixed11_sqrt_half_of_diff23 hD hΔ ha hΔ' ha' hmid
  have k2 := abs_mixed11_log_sqrt_half_of_diff23 hD hΔ ha hΔ' ha' hmid
  exact ⟨k1, k2⟩

/-- **THREE BACKGROUNDS, THE SECOND ORDER IN THE BACKGROUNDS.** With the hypotheses of
    `abs_mixed22_matPathRadius_le` of root 2126: the second difference over the three
    backgrounds of the radius of the paths at the middle point of the chart is at most a number
    times `σ ^ 2`, and the same for its logarithm. -/
theorem abs_second20_matPathRadius_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (ε φ n : Link4D Nf → ℝ)
    (hW : ∀ x, UTriple (W x 2) (W x 1) (W x 0) (ε x) (φ x))
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (h1 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map ε).sum ≤ σ / 2)
    (h2 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map φ).sum ≤ σ ^ 2 / 2)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (hσ' : 72 * pairConst d * σ ≤ 1) (ha' : 72 * pairConst d * a ≤ 1)
    (hmid : 1 ≤ matPairMean (fun x ↦ W x 1 * F x 1) ℓ) :
    |matPathRadius (fun x ↦ W x 2 * F x 1) ℓ + matPathRadius (fun x ↦ W x 0 * F x 1) ℓ -
          matPathRadius (fun x ↦ W x 1 * F x 1) ℓ -
          matPathRadius (fun x ↦ W x 1 * F x 1) ℓ| ≤
        64 * Real.sqrt ((pairConst d + 1 / 2) / 2) * (6 * pairConst d) ^ 2 * σ ^ 2 ∧
      |Real.log (matPathRadius (fun x ↦ W x 2 * F x 1) ℓ) +
          Real.log (matPathRadius (fun x ↦ W x 0 * F x 1) ℓ) -
          Real.log (matPathRadius (fun x ↦ W x 1 * F x 1) ℓ) -
          Real.log (matPathRadius (fun x ↦ W x 1 * F x 1) ℓ)| ≤
        64 * (((pairConst d + 1 / 2) / 2 + 8) / 2) * (6 * pairConst d) ^ 2 * σ ^ 2 := by
  have hD := diff33Le_matPairMean W F ε φ n hW hF ℓ hσ ha h1 h2 h3
  have k1 := abs_second20_sqrt_half_of_diff33 hD hσ ha hσ' ha' hmid
  have k2 := abs_second20_log_sqrt_half_of_diff33 hD hσ ha hσ' ha' hmid
  exact ⟨k1, k2⟩

/-- **THREE BACKGROUNDS, THE ORDERS TWO AND ONE.** With the same hypotheses: the second
    difference over the three backgrounds of the difference of the radius of the paths between
    the outer points of the chart is at most a number times `σ ^ 2 a`, and the same for its
    logarithm. -/
theorem abs_mixed21_matPathRadius_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (ε φ n : Link4D Nf → ℝ)
    (hW : ∀ x, UTriple (W x 2) (W x 1) (W x 0) (ε x) (φ x))
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (h1 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map ε).sum ≤ σ / 2)
    (h2 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map φ).sum ≤ σ ^ 2 / 2)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (hσ' : 72 * pairConst d * σ ≤ 1) (ha' : 72 * pairConst d * a ≤ 1)
    (hmid : 1 ≤ matPairMean (fun x ↦ W x 1 * F x 1) ℓ) :
    |(matPathRadius (fun x ↦ W x 2 * F x 2) ℓ + matPathRadius (fun x ↦ W x 0 * F x 2) ℓ -
            matPathRadius (fun x ↦ W x 1 * F x 2) ℓ -
            matPathRadius (fun x ↦ W x 1 * F x 2) ℓ) -
          (matPathRadius (fun x ↦ W x 2 * F x 0) ℓ + matPathRadius (fun x ↦ W x 0 * F x 0) ℓ -
            matPathRadius (fun x ↦ W x 1 * F x 0) ℓ -
            matPathRadius (fun x ↦ W x 1 * F x 0) ℓ)| ≤
        1152 * Real.sqrt ((pairConst d + 1 / 2) / 2) * (6 * pairConst d) ^ 3 * σ ^ 2 * a ∧
      |(Real.log (matPathRadius (fun x ↦ W x 2 * F x 2) ℓ) +
            Real.log (matPathRadius (fun x ↦ W x 0 * F x 2) ℓ) -
            Real.log (matPathRadius (fun x ↦ W x 1 * F x 2) ℓ) -
            Real.log (matPathRadius (fun x ↦ W x 1 * F x 2) ℓ)) -
          (Real.log (matPathRadius (fun x ↦ W x 2 * F x 0) ℓ) +
            Real.log (matPathRadius (fun x ↦ W x 0 * F x 0) ℓ) -
            Real.log (matPathRadius (fun x ↦ W x 1 * F x 0) ℓ) -
            Real.log (matPathRadius (fun x ↦ W x 1 * F x 0) ℓ))| ≤
        1152 * (((pairConst d + 1 / 2) / 2 + 8) / 2) * (6 * pairConst d) ^ 3 * σ ^ 2 * a := by
  have hD := diff33Le_matPairMean W F ε φ n hW hF ℓ hσ ha h1 h2 h3
  have k1 := abs_mixed21_sqrt_half_of_diff33 hD hσ ha hσ' ha' hmid
  have k2 := abs_mixed21_log_sqrt_half_of_diff33 hD hσ ha hσ' ha' hmid
  exact ⟨k1, k2⟩

/-! ## Section 8. Fields of the matrix range -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **TWO BACKGROUNDS, FIELDS OF THE MATRIX RANGE: THE ORDERS ONE-ZERO AND ONE-ONE.** For six
    fields `U b k` of the matrix range whose links are the products `W x b * F x k`, with the
    hypotheses of root 2126 over two backgrounds: the first difference over the backgrounds of
    the radius of the paths and of its logarithm, and its change between the outer points of the
    chart. -/
theorem abs_lower_rangePathRadius_two_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Fin 2 → Fin 3 → Link4D Nf → carrierRange L)
    (W : Link4D Nf → Fin 2 → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (F : Link4D Nf → Fin 3 → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hU : ∀ b k x, ((U b k x).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = W x b * F x k)
    (δ n : Link4D Nf → ℝ)
    (hW0 : ∀ x, W x 0 ∈ Matrix.unitaryGroup (Fin L.repDim) ℂ)
    (hW1 : ∀ x, W x 1 ∈ Matrix.unitaryGroup (Fin L.repDim) ℂ)
    (hδ : ∀ x, frobNorm (W x 1 - W x 0) ≤ δ x)
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {Δ a : ℝ} (hΔ : 0 < Δ) (ha : 0 < a)
    (h1 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map δ).sum ≤ Δ / 2)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (hΔ' : 72 * pairConst L.repDim * Δ ≤ 1) (ha' : 72 * pairConst L.repDim * a ≤ 1)
    (hmid : 1 ≤ pathPairMean (matrixPlaq L) (U 0 1) ℓ) :
    (|rangePathRadius L (U 1 1) ℓ - rangePathRadius L (U 0 1) ℓ| ≤
        pairConst L.repDim * Δ / 2 ∧
      |Real.log (rangePathRadius L (U 1 1) ℓ) - Real.log (rangePathRadius L (U 0 1) ℓ)| ≤
        pairConst L.repDim * Δ) ∧
      |(rangePathRadius L (U 1 2) ℓ - rangePathRadius L (U 0 2) ℓ) -
          (rangePathRadius L (U 1 0) ℓ - rangePathRadius L (U 0 0) ℓ)| ≤
        48 * Real.sqrt ((pairConst L.repDim + 1 / 2) / 2) * (6 * pairConst L.repDim) ^ 2 *
          Δ * a ∧
      |(Real.log (rangePathRadius L (U 1 2) ℓ) - Real.log (rangePathRadius L (U 0 2) ℓ)) -
          (Real.log (rangePathRadius L (U 1 0) ℓ) - Real.log (rangePathRadius L (U 0 0) ℓ))| ≤
        48 * (((pairConst L.repDim + 1 / 2) / 2 + 8) / 2) * (6 * pairConst L.repDim) ^ 2 *
          Δ * a := by
  have e : ∀ b k, rangePathRadius L (U b k) ℓ = matPathRadius (fun x ↦ W x b * F x k) ℓ :=
    fun b k ↦ rangePathRadius_eq_of_matrices L (U b k) _ (hU b k) ℓ
  have hm : 1 ≤ matPairMean (fun x ↦ W x 0 * F x 1) ℓ := by
    rw [← pathPairMean_eq_of_matrices L (U 0 1) _ (hU 0 1) ℓ]
    exact hmid
  have hΔ2 : pairConst L.repDim * Δ ≤ 1 / 2 := by linarith
  simp only [e]
  exact ⟨abs_diff10_matPathRadius_le W F δ n hW0 hW1 hδ hF ℓ hΔ ha h1 h3 hΔ2 hm,
    abs_mixed11_matPathRadius_le W F δ n hW0 hW1 hδ hF ℓ hΔ ha h1 h3 hΔ' ha' hm⟩

/-- **THREE BACKGROUNDS, FIELDS OF THE MATRIX RANGE: THE ORDERS TWO-ZERO AND TWO-ONE.** For nine
    fields `U b k` of the matrix range whose links are the products `W x b * F x k`, with the
    hypotheses of root 2126 over three backgrounds: the second difference over the backgrounds
    of the radius of the paths and of its logarithm, and its change between the outer points of
    the chart. -/
theorem abs_lower_rangePathRadius_three_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Fin 3 → Fin 3 → Link4D Nf → carrierRange L)
    (W F : Link4D Nf → Fin 3 → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hU : ∀ b k x, ((U b k x).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = W x b * F x k)
    (ε φ n : Link4D Nf → ℝ)
    (hW : ∀ x, UTriple (W x 2) (W x 1) (W x 0) (ε x) (φ x))
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (h1 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map ε).sum ≤ σ / 2)
    (h2 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map φ).sum ≤ σ ^ 2 / 2)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (hσ' : 72 * pairConst L.repDim * σ ≤ 1) (ha' : 72 * pairConst L.repDim * a ≤ 1)
    (hmid : 1 ≤ pathPairMean (matrixPlaq L) (U 1 1) ℓ) :
    (|rangePathRadius L (U 2 1) ℓ + rangePathRadius L (U 0 1) ℓ -
            rangePathRadius L (U 1 1) ℓ - rangePathRadius L (U 1 1) ℓ| ≤
          64 * Real.sqrt ((pairConst L.repDim + 1 / 2) / 2) * (6 * pairConst L.repDim) ^ 2 *
            σ ^ 2 ∧
        |Real.log (rangePathRadius L (U 2 1) ℓ) + Real.log (rangePathRadius L (U 0 1) ℓ) -
            Real.log (rangePathRadius L (U 1 1) ℓ) -
            Real.log (rangePathRadius L (U 1 1) ℓ)| ≤
          64 * (((pairConst L.repDim + 1 / 2) / 2 + 8) / 2) * (6 * pairConst L.repDim) ^ 2 *
            σ ^ 2) ∧
      |(rangePathRadius L (U 2 2) ℓ + rangePathRadius L (U 0 2) ℓ -
            rangePathRadius L (U 1 2) ℓ - rangePathRadius L (U 1 2) ℓ) -
          (rangePathRadius L (U 2 0) ℓ + rangePathRadius L (U 0 0) ℓ -
            rangePathRadius L (U 1 0) ℓ - rangePathRadius L (U 1 0) ℓ)| ≤
        1152 * Real.sqrt ((pairConst L.repDim + 1 / 2) / 2) * (6 * pairConst L.repDim) ^ 3 *
          σ ^ 2 * a ∧
      |(Real.log (rangePathRadius L (U 2 2) ℓ) + Real.log (rangePathRadius L (U 0 2) ℓ) -
            Real.log (rangePathRadius L (U 1 2) ℓ) -
            Real.log (rangePathRadius L (U 1 2) ℓ)) -
          (Real.log (rangePathRadius L (U 2 0) ℓ) + Real.log (rangePathRadius L (U 0 0) ℓ) -
            Real.log (rangePathRadius L (U 1 0) ℓ) -
            Real.log (rangePathRadius L (U 1 0) ℓ))| ≤
        1152 * (((pairConst L.repDim + 1 / 2) / 2 + 8) / 2) * (6 * pairConst L.repDim) ^ 3 *
          σ ^ 2 * a := by
  have e : ∀ b k, rangePathRadius L (U b k) ℓ = matPathRadius (fun x ↦ W x b * F x k) ℓ :=
    fun b k ↦ rangePathRadius_eq_of_matrices L (U b k) _ (hU b k) ℓ
  have hm : 1 ≤ matPairMean (fun x ↦ W x 1 * F x 1) ℓ := by
    rw [← pathPairMean_eq_of_matrices L (U 1 1) _ (hU 1 1) ℓ]
    exact hmid
  simp only [e]
  exact ⟨abs_second20_matPathRadius_le W F ε φ n hW hF ℓ hσ ha h1 h2 h3 hσ' ha' hm,
    abs_mixed21_matPathRadius_le W F ε φ n hW hF ℓ hσ ha h1 h2 h3 hσ' ha' hm⟩

end Lattice


end

end Aperanton.LowerOrdersOfTheRadiusOfThePathsOverSeveralBackgrounds4D
