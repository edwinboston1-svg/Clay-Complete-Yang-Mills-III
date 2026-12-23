/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NormaliserOfSU2AtTheChartFieldInClosedFormAndThePairsOfThePathsAsTracesOfWords4D
import Aperanton.JetsOfTheStapledPathAndItsDifferencesAtOneTwoAndThreeBackgrounds4D

/-!
# Differences of a holomorphic function of a family on nodes, by its interpolating polynomial

Namespace `Aperanton.DifferencesOfAHolomorphicFunctionOfAFamilyOnNodes4D`.

## What it binds
The first difference on a gauge ball of a complex chart `norm_sub_le_of_gauge` (root 2109);
the differences of a family on nodes in the format of the frame that moves with the
background: `mixed22` (three times three nodes, root 2042), `mixed12` (two times three nodes)
and `secondDiff3` (three nodes, root 2046).

## What it proves
* `iterDiff`, `iterDiff_nil`, `iterDiff_cons`, `norm_iterDiff_le_of_gauge`: THE ITERATED
  DIFFERENCE ON A GAUGE BALL. For `W` differentiable at every point where a gauge `N` is at most
  `r₀` and at most `M` there, and steps `v_i` with radii `ρ_i ≥ 2`: the iterated difference
  along the steps at `x` is at most `2 ^ n M / (ρ_1 ⋯ ρ_n)` for
  `N x + ρ_1 N v_1 + ⋯ + ρ_n N v_n ≤ r₀`.
* `polyGauge`, `polyGauge_nonneg`, `polyGauge_smul`, `polyGauge_add_le`,
  `norm_le_of_polyGauge_le_one`, `polyGauge_mk`, `discGauge`, `discGauge_nonneg`,
  `discGauge_smul`, `discGauge_add_le`: the gauges of a polydisc of two complex variables and
  of a disc of one.
* `norm_quad_le`, `interp3`, `interp3_neg_one`, `interp3_zero`, `interp3_one`,
  `differentiable_interp3`, `norm_interp3_sub_le`: the polynomial of the second degree through
  the values of a family at the nodes `-1`, `0`, `1`, and its distance from the middle value on
  a disc of the radius `T`.
* `interp33`, `interp33_neg_one`, `interp33_zero`, `interp33_one`, `differentiable_interp33`,
  `norm_interp33_sub_le`: THE POLYNOMIAL THROUGH THREE TIMES THREE VALUES ON A POLYDISC. With
  bounds `n_ij` of the eight differences of the orders `(i, j)` of the family it is within
  `n₀₁ / 2 T₂ + n₀₂ / 2 T₂ ^ 2 + (n₁₀ + n₁₁ / 2 T₂ + n₁₂ / 2 T₂ ^ 2) / 2 T₁ +
  (n₂₀ + n₂₁ / 2 T₂ + n₂₂ / 2 T₂ ^ 2) / 2 T₁ ^ 2` of the middle value.
* `interp23`, `interp23_zero`, `interp23_one`, `differentiable_interp23`,
  `norm_interp23_sub_le`: the same for two times three nodes.
* `iterDiff_two_two`, `iterDiff_one_two`, `iterDiff_two`: the iterated differences at the
  nodes.
* `norm_mixed22_comp_le`, `norm_mixed12_comp_le`, `norm_secondDiff3_comp_le`: THE DIFFERENCES
  OF A HOLOMORPHIC FUNCTION OF A FAMILY. For `g` differentiable and at most `M` on the disc of
  the radius `r` around `c`, and a family whose interpolating polynomial maps the polydisc of
  the radii `T₁`, `T₂` into that disc: `‖mixed22 (g ∘ R)‖ ≤ 20736 M / (T₁ ^ 2 T₂ ^ 2)`
  (`T₁, T₂ ≥ 12`), `‖mixed12 (g ∘ R)‖ ≤ 576 M / (T₁ T₂ ^ 2)` (`T₁ ≥ 4`, `T₂ ≥ 12`),
  `‖secondDiff3 (g ∘ F)‖ ≤ 64 M / T ^ 2` (`T ≥ 8`).
* `norm_interp33_ofReal_sub_le`, `norm_interp23_ofReal_sub_le`, `norm_interp3_ofReal_sub_le`,
  `abs_mixed22_comp_le`, `abs_mixed12_comp_le`, `abs_secondDiff3_comp_le`: the same for real
  families and a real function that is the restriction of `g`, from the bounds of the
  differences of the family.

## Its place
The frame of the block step that moves with the background asks, of every term of the chart
potential, its differences of the orders `(0, 2)`, `(1, 2)` and `(2, 2)` over one, two and
three backgrounds. Root 2046 reads them off the jets for words of matrices. The radius of the
paths of a coarse link is the root of half a mean of real traces of words, and its logarithm
enters the normaliser of SU(2): a holomorphic function of a family whose differences are
known. The differences of such a function at the nodes are differences of a holomorphic
function of two complex variables, the function of the interpolating polynomial of the
family, and those are Cauchy estimates on a polydisc whose radii are the inverses of the
sizes of the differences of the family. It works towards the differences of the radius and of
its logarithm over two and three backgrounds, which the second differences of the classical
points of minimum over three coarse fields ask and, through them, the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066).

## Domain of the theorems
The iterated difference for every complex normed space and every gauge; the statements on
the interpolating polynomials and on the differences of a function for every family of
complex or real numbers on the nodes and every function of the complex line with the stated
bounds.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.DifferencesOfAHolomorphicFunctionOfAFamilyOnNodes4D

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

noncomputable section

/-! ## Section 1. Iterated differences on a gauge ball -/

section Iter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The iterated difference of a function along a list of steps; the difference along the
    first step of the list is taken first. -/
def iterDiff : List E → (E → ℂ) → E → ℂ
  | [], W => W
  | v :: vs, W => iterDiff vs (fun y ↦ W (y + v) - W y)

omit [NormedSpace ℂ E] in
theorem iterDiff_nil (W : E → ℂ) : iterDiff ([] : List E) W = W := rfl

omit [NormedSpace ℂ E] in
theorem iterDiff_cons (v : E) (vs : List E) (W : E → ℂ) :
    iterDiff (v :: vs) W = iterDiff vs (fun y ↦ W (y + v) - W y) := rfl

/-- **THE ITERATED DIFFERENCE ON A GAUGE BALL.** For `W` differentiable at every point where
    the gauge `N` is at most `r₀` and at most `M` there, and steps `v_i` with radii `ρ_i ≥ 2`:
    the iterated difference along the steps at `x` is at most `2 ^ n M / (ρ_1 ⋯ ρ_n)` for
    `N x + ρ_1 N v_1 + ⋯ + ρ_n N v_n ≤ r₀`. -/
theorem norm_iterDiff_le_of_gauge {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') (l : List (E × ℝ)) :
    ∀ (W : E → ℂ) (r₀ M : ℝ), (∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y) →
      (∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) → (∀ p ∈ l, (2 : ℝ) ≤ p.2) →
      ∀ x : E, N x + (l.map fun p ↦ p.2 * N p.1).sum ≤ r₀ →
        ‖iterDiff (l.map Prod.fst) W x‖ ≤ 2 ^ l.length * M / (l.map Prod.snd).prod := by
  induction l with
  | nil =>
    intro W r₀ M _ hM _ x hx
    simp only [List.map_nil, List.sum_nil, add_zero] at hx
    simp only [List.map_nil, List.length_nil, pow_zero, List.prod_nil, div_one, one_mul,
      iterDiff_nil]
    exact hM x hx
  | cons p l ih =>
    intro W r₀ M hW hM hρ x hx
    have hρ1 : (2 : ℝ) ≤ p.2 := hρ p (List.mem_cons.mpr (Or.inl rfl))
    have hρl : ∀ q ∈ l, (2 : ℝ) ≤ q.2 := fun q hq ↦ hρ q (List.mem_cons.mpr (Or.inr hq))
    have hNv := hN0 p.1
    have hρv : 0 ≤ p.2 * N p.1 := mul_nonneg (by linarith) hNv
    have hv1 : N p.1 ≤ p.2 * N p.1 := le_mul_of_one_le_left hNv (by linarith)
    simp only [List.map_cons, List.sum_cons] at hx
    simp only [List.map_cons, List.length_cons, List.prod_cons, iterDiff_cons]
    have hW' : ∀ y : E, N y ≤ r₀ - p.2 * N p.1 →
        DifferentiableAt ℂ (fun y ↦ W (y + p.1) - W y) y := by
      intro y hy
      have h1 : N y ≤ r₀ := by linarith
      have h2 : N (y + p.1) ≤ r₀ := by
        have h := hNadd y p.1
        linarith
      have d1 : DifferentiableAt ℂ (fun y ↦ W (y + p.1)) y :=
        (hW (y + p.1) h2).comp y (differentiableAt_id.add_const p.1)
      exact d1.sub (hW y h1)
    have hM' : ∀ y : E, N y ≤ r₀ - p.2 * N p.1 → ‖W (y + p.1) - W y‖ ≤ 2 * M / p.2 :=
      fun y hy ↦ norm_sub_le_of_gauge hN hN0 hNadd hW hM hρ1 y p.1 (by linarith)
    have key := ih (fun y ↦ W (y + p.1) - W y) (r₀ - p.2 * N p.1) (2 * M / p.2) hW' hM' hρl x
      (by linarith)
    calc ‖iterDiff (l.map Prod.fst) (fun y ↦ W (y + p.1) - W y) x‖
        ≤ 2 ^ l.length * (2 * M / p.2) / (l.map Prod.snd).prod := key
      _ = 2 ^ (l.length + 1) * M / (p.2 * (l.map Prod.snd).prod) := by
          rw [pow_succ]
          ring

end Iter

/-! ## Section 2. The gauge of a polydisc of the plane of two complex variables -/

/-- The gauge of the polydisc of the radii `T₁`, `T₂`. -/
def polyGauge (T₁ T₂ : ℝ) (z : ℂ × ℂ) : ℝ := max (‖z.1‖ / T₁) (‖z.2‖ / T₂)

theorem polyGauge_nonneg {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (z : ℂ × ℂ) : 0 ≤ polyGauge T₁ T₂ z :=
  (div_nonneg (norm_nonneg _) h₁.le).trans (le_max_left _ _)

theorem polyGauge_smul {T₁ T₂ : ℝ} (c : ℂ) (z : ℂ × ℂ) :
    polyGauge T₁ T₂ (c • z) = ‖c‖ * polyGauge T₁ T₂ z := by
  change max (‖c * z.1‖ / T₁) (‖c * z.2‖ / T₂) = ‖c‖ * max (‖z.1‖ / T₁) (‖z.2‖ / T₂)
  rw [norm_mul, norm_mul, mul_div_assoc, mul_div_assoc]
  exact (mul_max_of_nonneg _ _ (norm_nonneg c)).symm

theorem polyGauge_add_le {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂) (z z' : ℂ × ℂ) :
    polyGauge T₁ T₂ (z + z') ≤ polyGauge T₁ T₂ z + polyGauge T₁ T₂ z' := by
  change max (‖z.1 + z'.1‖ / T₁) (‖z.2 + z'.2‖ / T₂) ≤
    max (‖z.1‖ / T₁) (‖z.2‖ / T₂) + max (‖z'.1‖ / T₁) (‖z'.2‖ / T₂)
  have a1 : ‖z.1 + z'.1‖ / T₁ ≤ ‖z.1‖ / T₁ + ‖z'.1‖ / T₁ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) h₁.le
  have a2 : ‖z.2 + z'.2‖ / T₂ ≤ ‖z.2‖ / T₂ + ‖z'.2‖ / T₂ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) h₂.le
  exact max_le (a1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (a2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- A point of the gauge ball of the radius one lies in the polydisc. -/
theorem norm_le_of_polyGauge_le_one {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂) {z : ℂ × ℂ}
    (hz : polyGauge T₁ T₂ z ≤ 1) : ‖z.1‖ ≤ T₁ ∧ ‖z.2‖ ≤ T₂ :=
  ⟨(div_le_one h₁).mp ((le_max_left _ _).trans hz),
    (div_le_one h₂).mp ((le_max_right _ _).trans hz)⟩

theorem polyGauge_mk {T₁ T₂ : ℝ} (a b : ℂ) :
    polyGauge T₁ T₂ (a, b) = max (‖a‖ / T₁) (‖b‖ / T₂) := rfl

/-- The gauge of a disc of the radius `T` of the complex line. -/
def discGauge (T : ℝ) (z : ℂ) : ℝ := ‖z‖ / T

theorem discGauge_nonneg {T : ℝ} (h : 0 < T) (z : ℂ) : 0 ≤ discGauge T z :=
  div_nonneg (norm_nonneg _) h.le

theorem discGauge_smul {T : ℝ} (c z : ℂ) : discGauge T (c • z) = ‖c‖ * discGauge T z := by
  change ‖c * z‖ / T = ‖c‖ * (‖z‖ / T)
  rw [norm_mul, mul_div_assoc]

theorem discGauge_add_le {T : ℝ} (h : 0 < T) (z z' : ℂ) :
    discGauge T (z + z') ≤ discGauge T z + discGauge T z' := by
  change ‖z + z'‖ / T ≤ ‖z‖ / T + ‖z'‖ / T
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) h.le

/-! ## Section 3. The interpolating polynomials of a family on three nodes -/

/-- A polynomial of the second degree with coefficients of given sizes, on a disc. -/
theorem norm_quad_le {a b c w : ℂ} {α β γ T : ℝ} (hw : ‖w‖ ≤ T) (ha : ‖a‖ ≤ α)
    (hb : ‖b‖ ≤ β) (hc : ‖c‖ ≤ γ) :
    ‖a + b / 2 * w + c / 2 * w ^ 2‖ ≤ α + β / 2 * T + γ / 2 * T ^ 2 := by
  have hT : 0 ≤ T := (norm_nonneg w).trans hw
  have hβ : 0 ≤ β := (norm_nonneg b).trans hb
  have hγ : 0 ≤ γ := (norm_nonneg c).trans hc
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have n1 : ‖b / 2 * w‖ ≤ β / 2 * T := by
    rw [norm_mul, norm_div, h2]
    exact mul_le_mul (div_le_div_of_nonneg_right hb (by norm_num)) hw (norm_nonneg _)
      (by positivity)
  have n2 : ‖c / 2 * w ^ 2‖ ≤ γ / 2 * T ^ 2 := by
    rw [norm_mul, norm_div, h2, norm_pow]
    exact mul_le_mul (div_le_div_of_nonneg_right hc (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity) (by positivity)
  calc ‖a + b / 2 * w + c / 2 * w ^ 2‖
      ≤ ‖a + b / 2 * w‖ + ‖c / 2 * w ^ 2‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ‖b / 2 * w‖ + ‖c / 2 * w ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ α + β / 2 * T + γ / 2 * T ^ 2 := add_le_add (add_le_add ha n1) n2

/-- The polynomial of the second degree through the values of a family at the three nodes
    `-1`, `0`, `1`. -/
def interp3 (F : Fin 3 → ℂ) (w : ℂ) : ℂ :=
  F 1 + (F 2 - F 0) / 2 * w + (F 2 + F 0 - F 1 - F 1) / 2 * w ^ 2

theorem interp3_neg_one (F : Fin 3 → ℂ) : interp3 F (-1) = F 0 := by
  unfold interp3
  ring

theorem interp3_zero (F : Fin 3 → ℂ) : interp3 F 0 = F 1 := by
  unfold interp3
  ring

theorem interp3_one (F : Fin 3 → ℂ) : interp3 F 1 = F 2 := by
  unfold interp3
  ring

theorem differentiable_interp3 (F : Fin 3 → ℂ) : Differentiable ℂ (interp3 F) := by
  unfold interp3
  fun_prop

/-- On the disc of the radius `T` the polynomial through three values is within
    `n₁ / 2 T + n₂ / 2 T ^ 2` of the value at the middle node, `n₁` and `n₂` bounds of the
    difference of the outer values and of the second difference. -/
theorem norm_interp3_sub_le (F : Fin 3 → ℂ) {w : ℂ} {T n₁ n₂ : ℝ} (hw : ‖w‖ ≤ T)
    (h1 : ‖F 2 - F 0‖ ≤ n₁) (h2 : ‖F 2 + F 0 - F 1 - F 1‖ ≤ n₂) :
    ‖interp3 F w - F 1‖ ≤ n₁ / 2 * T + n₂ / 2 * T ^ 2 := by
  have e : interp3 F w - F 1 = 0 + (F 2 - F 0) / 2 * w + (F 2 + F 0 - F 1 - F 1) / 2 * w ^ 2 := by
    unfold interp3
    ring
  have h := norm_quad_le (a := 0) (α := 0) hw norm_zero.le h1 h2
  rw [e]
  linarith

/-- The polynomial of the second degree in each of two variables through the values of a
    family at the three times three nodes. -/
def interp33 (R : Fin 3 → Fin 3 → ℂ) (w₁ w₂ : ℂ) : ℂ :=
  interp3 (R 1) w₂ + (interp3 (R 2) w₂ - interp3 (R 0) w₂) / 2 * w₁ +
    (interp3 (R 2) w₂ + interp3 (R 0) w₂ - interp3 (R 1) w₂ - interp3 (R 1) w₂) / 2 * w₁ ^ 2

theorem interp33_neg_one (R : Fin 3 → Fin 3 → ℂ) (w₂ : ℂ) :
    interp33 R (-1) w₂ = interp3 (R 0) w₂ := by
  unfold interp33
  ring

theorem interp33_zero (R : Fin 3 → Fin 3 → ℂ) (w₂ : ℂ) :
    interp33 R 0 w₂ = interp3 (R 1) w₂ := by
  unfold interp33
  ring

theorem interp33_one (R : Fin 3 → Fin 3 → ℂ) (w₂ : ℂ) :
    interp33 R 1 w₂ = interp3 (R 2) w₂ := by
  unfold interp33
  ring

theorem differentiable_interp33 (R : Fin 3 → Fin 3 → ℂ) :
    Differentiable ℂ (fun z : ℂ × ℂ ↦ interp33 R z.1 z.2) := by
  unfold interp33 interp3
  fun_prop

/-- **THE POLYNOMIAL THROUGH THREE TIMES THREE VALUES ON A POLYDISC.** With bounds `n_ij` of the
    eight differences of the orders `(i, j)` of the family, the polynomial is within
    `n₀₁ / 2 T₂ + n₀₂ / 2 T₂ ^ 2 + (n₁₀ + n₁₁ / 2 T₂ + n₁₂ / 2 T₂ ^ 2) / 2 T₁ +
    (n₂₀ + n₂₁ / 2 T₂ + n₂₂ / 2 T₂ ^ 2) / 2 T₁ ^ 2` of the value at the middle node on the
    polydisc of the radii `T₁`, `T₂`. -/
theorem norm_interp33_sub_le (R : Fin 3 → Fin 3 → ℂ) {w₁ w₂ : ℂ}
    {T₁ T₂ n₀₁ n₀₂ n₁₀ n₁₁ n₁₂ n₂₀ n₂₁ n₂₂ : ℝ} (hw₁ : ‖w₁‖ ≤ T₁) (hw₂ : ‖w₂‖ ≤ T₂)
    (h01 : ‖R 1 2 - R 1 0‖ ≤ n₀₁) (h02 : ‖R 1 2 + R 1 0 - R 1 1 - R 1 1‖ ≤ n₀₂)
    (h10 : ‖R 2 1 - R 0 1‖ ≤ n₁₀) (h11 : ‖(R 2 2 - R 0 2) - (R 2 0 - R 0 0)‖ ≤ n₁₁)
    (h12 : ‖(R 2 2 + R 2 0 - R 2 1 - R 2 1) - (R 0 2 + R 0 0 - R 0 1 - R 0 1)‖ ≤ n₁₂)
    (h20 : ‖R 2 1 + R 0 1 - R 1 1 - R 1 1‖ ≤ n₂₀)
    (h21 : ‖(R 2 2 + R 0 2 - R 1 2 - R 1 2) - (R 2 0 + R 0 0 - R 1 0 - R 1 0)‖ ≤ n₂₁)
    (h22 : ‖mixed22 R‖ ≤ n₂₂) :
    ‖interp33 R w₁ w₂ - R 1 1‖ ≤
      n₀₁ / 2 * T₂ + n₀₂ / 2 * T₂ ^ 2 + (n₁₀ + n₁₁ / 2 * T₂ + n₁₂ / 2 * T₂ ^ 2) / 2 * T₁ +
        (n₂₀ + n₂₁ / 2 * T₂ + n₂₂ / 2 * T₂ ^ 2) / 2 * T₁ ^ 2 := by
  have e0 : interp3 (R 1) w₂ - R 1 1 =
      0 + (R 1 2 - R 1 0) / 2 * w₂ + (R 1 2 + R 1 0 - R 1 1 - R 1 1) / 2 * w₂ ^ 2 := by
    unfold interp3
    ring
  have e1 : interp3 (R 2) w₂ - interp3 (R 0) w₂ =
      (R 2 1 - R 0 1) + ((R 2 2 - R 0 2) - (R 2 0 - R 0 0)) / 2 * w₂ +
        ((R 2 2 + R 2 0 - R 2 1 - R 2 1) - (R 0 2 + R 0 0 - R 0 1 - R 0 1)) / 2 * w₂ ^ 2 := by
    unfold interp3
    ring
  have e2 : interp3 (R 2) w₂ + interp3 (R 0) w₂ - interp3 (R 1) w₂ - interp3 (R 1) w₂ =
      (R 2 1 + R 0 1 - R 1 1 - R 1 1) +
        ((R 2 2 + R 0 2 - R 1 2 - R 1 2) - (R 2 0 + R 0 0 - R 1 0 - R 1 0)) / 2 * w₂ +
        mixed22 R / 2 * w₂ ^ 2 := by
    unfold interp3 mixed22
    ring
  have b0 := norm_quad_le (a := 0) (α := 0) hw₂ norm_zero.le h01 h02
  have b1 := norm_quad_le hw₂ h10 h11 h12
  have b2 := norm_quad_le hw₂ h20 h21 h22
  rw [← e0] at b0
  rw [← e1] at b1
  rw [← e2] at b2
  have e : interp33 R w₁ w₂ - R 1 1 =
      (interp3 (R 1) w₂ - R 1 1) + (interp3 (R 2) w₂ - interp3 (R 0) w₂) / 2 * w₁ +
        (interp3 (R 2) w₂ + interp3 (R 0) w₂ - interp3 (R 1) w₂ - interp3 (R 1) w₂) / 2 *
          w₁ ^ 2 := by
    unfold interp33
    ring
  have key := norm_quad_le hw₁ b0 b1 b2
  rw [e]
  linarith

/-- The polynomial of the first degree in the first variable and of the second in the second
    through the values of a family at two times three nodes (the nodes `0`, `1` and
    `-1`, `0`, `1`). -/
def interp23 (R : Fin 2 → Fin 3 → ℂ) (w₁ w₂ : ℂ) : ℂ :=
  interp3 (R 0) w₂ + w₁ * (interp3 (R 1) w₂ - interp3 (R 0) w₂)

theorem interp23_zero (R : Fin 2 → Fin 3 → ℂ) (w₂ : ℂ) :
    interp23 R 0 w₂ = interp3 (R 0) w₂ := by
  unfold interp23
  ring

theorem interp23_one (R : Fin 2 → Fin 3 → ℂ) (w₂ : ℂ) :
    interp23 R 1 w₂ = interp3 (R 1) w₂ := by
  unfold interp23
  ring

theorem differentiable_interp23 (R : Fin 2 → Fin 3 → ℂ) :
    Differentiable ℂ (fun z : ℂ × ℂ ↦ interp23 R z.1 z.2) := by
  unfold interp23 interp3
  fun_prop

/-- **THE POLYNOMIAL THROUGH TWO TIMES THREE VALUES ON A POLYDISC.** -/
theorem norm_interp23_sub_le (R : Fin 2 → Fin 3 → ℂ) {w₁ w₂ : ℂ}
    {T₁ T₂ n₀₁ n₀₂ m₁₀ m₁₁ m₁₂ : ℝ} (hw₁ : ‖w₁‖ ≤ T₁) (hw₂ : ‖w₂‖ ≤ T₂)
    (h01 : ‖R 0 2 - R 0 0‖ ≤ n₀₁) (h02 : ‖R 0 2 + R 0 0 - R 0 1 - R 0 1‖ ≤ n₀₂)
    (h10 : ‖R 1 1 - R 0 1‖ ≤ m₁₀) (h11 : ‖(R 1 2 - R 0 2) - (R 1 0 - R 0 0)‖ ≤ m₁₁)
    (h12 : ‖mixed12 R‖ ≤ m₁₂) :
    ‖interp23 R w₁ w₂ - R 0 1‖ ≤
      n₀₁ / 2 * T₂ + n₀₂ / 2 * T₂ ^ 2 + T₁ * (m₁₀ + m₁₁ / 2 * T₂ + m₁₂ / 2 * T₂ ^ 2) := by
  have b0 := norm_interp3_sub_le (R 0) hw₂ h01 h02
  have e1 : interp3 (R 1) w₂ - interp3 (R 0) w₂ =
      (R 1 1 - R 0 1) + ((R 1 2 - R 0 2) - (R 1 0 - R 0 0)) / 2 * w₂ +
        mixed12 R / 2 * w₂ ^ 2 := by
    unfold interp3 mixed12
    ring
  have b1 := norm_quad_le hw₂ h10 h11 h12
  rw [← e1] at b1
  have hT₁ : 0 ≤ T₁ := (norm_nonneg w₁).trans hw₁
  have e : interp23 R w₁ w₂ - R 0 1 =
      (interp3 (R 0) w₂ - R 0 1) + w₁ * (interp3 (R 1) w₂ - interp3 (R 0) w₂) := by
    unfold interp23
    ring
  rw [e]
  calc ‖(interp3 (R 0) w₂ - R 0 1) + w₁ * (interp3 (R 1) w₂ - interp3 (R 0) w₂)‖
      ≤ ‖interp3 (R 0) w₂ - R 0 1‖ + ‖w₁ * (interp3 (R 1) w₂ - interp3 (R 0) w₂)‖ :=
        norm_add_le _ _
    _ = ‖interp3 (R 0) w₂ - R 0 1‖ + ‖w₁‖ * ‖interp3 (R 1) w₂ - interp3 (R 0) w₂‖ := by
        rw [norm_mul]
    _ ≤ n₀₁ / 2 * T₂ + n₀₂ / 2 * T₂ ^ 2 + T₁ * (m₁₀ + m₁₁ / 2 * T₂ + m₁₂ / 2 * T₂ ^ 2) :=
        add_le_add b0 (mul_le_mul hw₁ b1 (norm_nonneg _) hT₁)

/-! ## Section 4. The differences of a holomorphic function of a family -/

/-- The iterated difference of the orders two and two of a function of the plane, at the
    three times three nodes. -/
theorem iterDiff_two_two (W : ℂ × ℂ → ℂ) :
    iterDiff [((1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ)), ((0 : ℂ), (1 : ℂ))] W
        ((-1 : ℂ), (-1 : ℂ)) =
      (W (1, 1) + W (-1, 1) - W (0, 1) - W (0, 1)) +
        (W (1, -1) + W (-1, -1) - W (0, -1) - W (0, -1)) -
        (W (1, 0) + W (-1, 0) - W (0, 0) - W (0, 0)) -
        (W (1, 0) + W (-1, 0) - W (0, 0) - W (0, 0)) := by
  simp only [iterDiff, Prod.mk_add_mk]
  norm_num
  ring

/-- The iterated difference of the orders one and two of a function of the plane, at the two
    times three nodes. -/
theorem iterDiff_one_two (W : ℂ × ℂ → ℂ) :
    iterDiff [((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ)), ((0 : ℂ), (1 : ℂ))] W
        ((0 : ℂ), (-1 : ℂ)) =
      (W (1, 1) - W (0, 1)) + (W (1, -1) - W (0, -1)) - (W (1, 0) - W (0, 0)) -
        (W (1, 0) - W (0, 0)) := by
  simp only [iterDiff, Prod.mk_add_mk]
  norm_num
  ring

/-- The iterated difference of the second order of a function of one variable, at the three
    nodes. -/
theorem iterDiff_two (W : ℂ → ℂ) :
    iterDiff [(1 : ℂ), (1 : ℂ)] W (-1 : ℂ) = W 1 + W (-1) - W 0 - W 0 := by
  simp only [iterDiff]
  norm_num
  ring

/-- **THREE TIMES THREE NODES: THE SECOND DIFFERENCE IN BOTH VARIABLES OF A HOLOMORPHIC FUNCTION
    OF A FAMILY.** For `g` differentiable and at most `M` on the disc of the radius `r` around
    `c`, and a family whose interpolating polynomial maps the polydisc of the radii
    `T₁, T₂ ≥ 12` into that disc: `‖mixed22 (g ∘ R)‖ ≤ 20736 M / (T₁ ^ 2 T₂ ^ 2)`. -/
theorem norm_mixed22_comp_le (R : Fin 3 → Fin 3 → ℂ) (g : ℂ → ℂ) (c : ℂ) {r M T₁ T₂ : ℝ}
    (hT₁ : 12 ≤ T₁) (hT₂ : 12 ≤ T₂)
    (hg : ∀ w : ℂ, ‖w - c‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hp : ∀ w₁ w₂ : ℂ, ‖w₁‖ ≤ T₁ → ‖w₂‖ ≤ T₂ → ‖interp33 R w₁ w₂ - c‖ ≤ r) :
    ‖mixed22 (fun b k ↦ g (R b k))‖ ≤ 20736 * M / (T₁ ^ 2 * T₂ ^ 2) := by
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
  have c2 : T₂ / 6 * (1 / T₂) = 1 / 6 := by
    rw [div_mul_eq_mul_div, mul_one_div_cancel h₂.ne']
  have key := norm_iterDiff_le_of_gauge (N := polyGauge T₁ T₂) polyGauge_smul
    (polyGauge_nonneg h₁) (polyGauge_add_le h₁ h₂)
    [(((1 : ℂ), (0 : ℂ)), T₁ / 6), (((1 : ℂ), (0 : ℂ)), T₁ / 6),
      (((0 : ℂ), (1 : ℂ)), T₂ / 6), (((0 : ℂ), (1 : ℂ)), T₂ / 6)]
    (fun z : ℂ × ℂ ↦ g (interp33 R z.1 z.2)) 1 M hW hM
    (fun p hp ↦ by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with h | h | h | h <;> rw [h] <;> dsimp only <;> linarith)
    ((-1 : ℂ), (-1 : ℂ))
    (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, polyGauge_mk,
        norm_neg, norm_one, norm_zero, zero_div, add_zero]
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ 1 / T₁),
        max_eq_right (by positivity : (0 : ℝ) ≤ 1 / T₂), c1, c2]
      have hmax : max (1 / T₁) (1 / T₂) ≤ 1 / 12 := max_le e1 e2
      linarith)
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.prod_cons,
    List.prod_nil] at key
  rw [iterDiff_two_two] at key
  simp only [interp33_one, interp33_neg_one, interp33_zero, interp3_one, interp3_neg_one,
    interp3_zero] at key
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · rfl
  · ring

/-- **TWO TIMES THREE NODES: THE SECOND DIFFERENCE IN THE SECOND VARIABLE OF THE CHANGE OF A
    HOLOMORPHIC FUNCTION OF A FAMILY.** For `g` differentiable and at most `M` on the disc of the
    radius `r` around `c`, and a family whose interpolating polynomial maps the polydisc of the
    radii `T₁ ≥ 4`, `T₂ ≥ 12` into that disc: `‖mixed12 (g ∘ R)‖ ≤ 576 M / (T₁ T₂ ^ 2)`. -/
theorem norm_mixed12_comp_le (R : Fin 2 → Fin 3 → ℂ) (g : ℂ → ℂ) (c : ℂ) {r M T₁ T₂ : ℝ}
    (hT₁ : 4 ≤ T₁) (hT₂ : 12 ≤ T₂)
    (hg : ∀ w : ℂ, ‖w - c‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hp : ∀ w₁ w₂ : ℂ, ‖w₁‖ ≤ T₁ → ‖w₂‖ ≤ T₂ → ‖interp23 R w₁ w₂ - c‖ ≤ r) :
    ‖mixed12 (fun b k ↦ g (R b k))‖ ≤ 576 * M / (T₁ * T₂ ^ 2) := by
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
  have c2 : T₂ / 6 * (1 / T₂) = 1 / 6 := by
    rw [div_mul_eq_mul_div, mul_one_div_cancel h₂.ne']
  have key := norm_iterDiff_le_of_gauge (N := polyGauge T₁ T₂) polyGauge_smul
    (polyGauge_nonneg h₁) (polyGauge_add_le h₁ h₂)
    [(((1 : ℂ), (0 : ℂ)), T₁ / 2), (((0 : ℂ), (1 : ℂ)), T₂ / 6), (((0 : ℂ), (1 : ℂ)), T₂ / 6)]
    (fun z : ℂ × ℂ ↦ g (interp23 R z.1 z.2)) 1 M hW hM
    (fun p hp ↦ by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with h | h | h <;> rw [h] <;> dsimp only <;> linarith)
    ((0 : ℂ), (-1 : ℂ))
    (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, polyGauge_mk,
        norm_neg, norm_one, norm_zero, zero_div, add_zero]
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ 1 / T₁),
        max_eq_right (by positivity : (0 : ℝ) ≤ 1 / T₂), c1, c2]
      linarith)
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.prod_cons,
    List.prod_nil] at key
  rw [iterDiff_one_two] at key
  simp only [interp23_one, interp23_zero, interp3_one, interp3_neg_one, interp3_zero] at key
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · rfl
  · ring

/-- **THREE NODES: THE SECOND DIFFERENCE OF A HOLOMORPHIC FUNCTION OF A FAMILY.** For `g`
    differentiable and at most `M` on the disc of the radius `r` around `c`, and a family whose
    interpolating polynomial maps the disc of the radius `T ≥ 8` into that disc:
    `‖secondDiff3 (g ∘ F)‖ ≤ 64 M / T ^ 2`. -/
theorem norm_secondDiff3_comp_le (F : Fin 3 → ℂ) (g : ℂ → ℂ) (c : ℂ) {r M T : ℝ} (hT : 8 ≤ T)
    (hg : ∀ w : ℂ, ‖w - c‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hp : ∀ w : ℂ, ‖w‖ ≤ T → ‖interp3 F w - c‖ ≤ r) :
    ‖secondDiff3 (fun k ↦ g (F k))‖ ≤ 64 * M / T ^ 2 := by
  have h₁ : 0 < T := by linarith
  have hW : ∀ z : ℂ, discGauge T z ≤ 1 →
      DifferentiableAt ℂ (fun z : ℂ ↦ g (interp3 F z)) z := fun z hz ↦
    (hg _ (hp _ ((div_le_one h₁).mp hz))).1.comp z (differentiable_interp3 F z)
  have hM : ∀ z : ℂ, discGauge T z ≤ 1 → ‖g (interp3 F z)‖ ≤ M := fun z hz ↦
    (hg _ (hp _ ((div_le_one h₁).mp hz))).2
  have e1 : (1 : ℝ) / T ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hT
  have c1 : T / 4 * (1 / T) = 1 / 4 := by
    rw [div_mul_eq_mul_div, mul_one_div_cancel h₁.ne']
  have key := norm_iterDiff_le_of_gauge (N := discGauge T) discGauge_smul
    (discGauge_nonneg h₁) (discGauge_add_le h₁)
    [((1 : ℂ), T / 4), ((1 : ℂ), T / 4)]
    (fun z : ℂ ↦ g (interp3 F z)) 1 M hW hM
    (fun p hp ↦ by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with h | h <;> rw [h] <;> dsimp only <;> linarith)
    (-1 : ℂ)
    (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, discGauge,
        norm_neg, norm_one, add_zero]
      rw [c1]
      linarith)
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.prod_cons,
    List.prod_nil] at key
  rw [iterDiff_two] at key
  simp only [interp3_one, interp3_neg_one, interp3_zero] at key
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · rfl
  · ring

/-! ## Section 5. Real families -/

/-- The polynomial through three times three real values on a polydisc, with bounds of the
    eight differences of the real family. -/
theorem norm_interp33_ofReal_sub_le (R : Fin 3 → Fin 3 → ℝ) {w₁ w₂ : ℂ}
    {T₁ T₂ n₀₁ n₀₂ n₁₀ n₁₁ n₁₂ n₂₀ n₂₁ n₂₂ : ℝ} (hw₁ : ‖w₁‖ ≤ T₁) (hw₂ : ‖w₂‖ ≤ T₂)
    (h01 : |R 1 2 - R 1 0| ≤ n₀₁) (h02 : |R 1 2 + R 1 0 - R 1 1 - R 1 1| ≤ n₀₂)
    (h10 : |R 2 1 - R 0 1| ≤ n₁₀) (h11 : |(R 2 2 - R 0 2) - (R 2 0 - R 0 0)| ≤ n₁₁)
    (h12 : |(R 2 2 + R 2 0 - R 2 1 - R 2 1) - (R 0 2 + R 0 0 - R 0 1 - R 0 1)| ≤ n₁₂)
    (h20 : |R 2 1 + R 0 1 - R 1 1 - R 1 1| ≤ n₂₀)
    (h21 : |(R 2 2 + R 0 2 - R 1 2 - R 1 2) - (R 2 0 + R 0 0 - R 1 0 - R 1 0)| ≤ n₂₁)
    (h22 : |mixed22 R| ≤ n₂₂) :
    ‖interp33 (fun b k ↦ ((R b k : ℝ) : ℂ)) w₁ w₂ - ((R 1 1 : ℝ) : ℂ)‖ ≤
      n₀₁ / 2 * T₂ + n₀₂ / 2 * T₂ ^ 2 + (n₁₀ + n₁₁ / 2 * T₂ + n₁₂ / 2 * T₂ ^ 2) / 2 * T₁ +
        (n₂₀ + n₂₁ / 2 * T₂ + n₂₂ / 2 * T₂ ^ 2) / 2 * T₁ ^ 2 :=
  norm_interp33_sub_le (fun b k ↦ ((R b k : ℝ) : ℂ)) hw₁ hw₂
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h01)
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h02)
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h10)
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h11)
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h12)
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h20)
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h21)
    (by simpa only [mixed22, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h22)

/-- The polynomial through two times three real values on a polydisc. -/
theorem norm_interp23_ofReal_sub_le (R : Fin 2 → Fin 3 → ℝ) {w₁ w₂ : ℂ}
    {T₁ T₂ n₀₁ n₀₂ m₁₀ m₁₁ m₁₂ : ℝ} (hw₁ : ‖w₁‖ ≤ T₁) (hw₂ : ‖w₂‖ ≤ T₂)
    (h01 : |R 0 2 - R 0 0| ≤ n₀₁) (h02 : |R 0 2 + R 0 0 - R 0 1 - R 0 1| ≤ n₀₂)
    (h10 : |R 1 1 - R 0 1| ≤ m₁₀) (h11 : |(R 1 2 - R 0 2) - (R 1 0 - R 0 0)| ≤ m₁₁)
    (h12 : |mixed12 R| ≤ m₁₂) :
    ‖interp23 (fun b k ↦ ((R b k : ℝ) : ℂ)) w₁ w₂ - ((R 0 1 : ℝ) : ℂ)‖ ≤
      n₀₁ / 2 * T₂ + n₀₂ / 2 * T₂ ^ 2 + T₁ * (m₁₀ + m₁₁ / 2 * T₂ + m₁₂ / 2 * T₂ ^ 2) :=
  norm_interp23_sub_le (fun b k ↦ ((R b k : ℝ) : ℂ)) hw₁ hw₂
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h01)
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h02)
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h10)
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h11)
    (by simpa only [mixed12, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h12)

/-- The polynomial through three real values on a disc. -/
theorem norm_interp3_ofReal_sub_le (F : Fin 3 → ℝ) {w : ℂ} {T n₁ n₂ : ℝ} (hw : ‖w‖ ≤ T)
    (h1 : |F 2 - F 0| ≤ n₁) (h2 : |F 2 + F 0 - F 1 - F 1| ≤ n₂) :
    ‖interp3 (fun k ↦ ((F k : ℝ) : ℂ)) w - ((F 1 : ℝ) : ℂ)‖ ≤ n₁ / 2 * T + n₂ / 2 * T ^ 2 :=
  norm_interp3_sub_le (fun k ↦ ((F k : ℝ) : ℂ)) hw
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h1)
    (by simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] using h2)

/-- **THE SECOND DIFFERENCE IN BOTH VARIABLES OF A FUNCTION OF A REAL FAMILY.** For a real
    family `R` on three times three nodes with the bounds `n_ij` of its eight differences, a
    real function `gr` that is the restriction of a function `g` differentiable and at most `M`
    on the disc of the radius `r` around the middle value, and radii `T₁, T₂ ≥ 12` at which the
    bound of the interpolating polynomial is at most `r`:
    `|mixed22 (gr ∘ R)| ≤ 20736 M / (T₁ ^ 2 T₂ ^ 2)`. -/
theorem abs_mixed22_comp_le (R : Fin 3 → Fin 3 → ℝ) (gr : ℝ → ℝ) (g : ℂ → ℂ)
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
    |mixed22 (fun b k ↦ gr (R b k))| ≤ 20736 * M / (T₁ ^ 2 * T₂ ^ 2) := by
  have key := norm_mixed22_comp_le (fun b k ↦ ((R b k : ℝ) : ℂ)) g ((R 1 1 : ℝ) : ℂ) hT₁ hT₂ hg
    (fun w₁ w₂ hw₁ hw₂ ↦ (norm_interp33_ofReal_sub_le R hw₁ hw₂ h01 h02 h10 h11 h12 h20 h21
      h22).trans hsum)
  have e : mixed22 (fun b k ↦ g ((R b k : ℝ) : ℂ)) =
      ((mixed22 (fun b k ↦ gr (R b k)) : ℝ) : ℂ) := by
    simp only [mixed22, hreal, Complex.ofReal_add, Complex.ofReal_sub]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at key
  exact key

/-- **THE SECOND DIFFERENCE IN THE SECOND VARIABLE OF THE CHANGE OF A FUNCTION OF A REAL
    FAMILY.** For a real family on two times three nodes, with the hypotheses of
    `abs_mixed22_comp_le` at the radii `T₁ ≥ 4`, `T₂ ≥ 12`:
    `|mixed12 (gr ∘ R)| ≤ 576 M / (T₁ T₂ ^ 2)`. -/
theorem abs_mixed12_comp_le (R : Fin 2 → Fin 3 → ℝ) (gr : ℝ → ℝ) (g : ℂ → ℂ)
    {r M T₁ T₂ n₀₁ n₀₂ m₁₀ m₁₁ m₁₂ : ℝ} (hT₁ : 4 ≤ T₁) (hT₂ : 12 ≤ T₂)
    (hg : ∀ w : ℂ, ‖w - ((R 0 1 : ℝ) : ℂ)‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ b k, g ((R b k : ℝ) : ℂ) = ((gr (R b k) : ℝ) : ℂ))
    (h01 : |R 0 2 - R 0 0| ≤ n₀₁) (h02 : |R 0 2 + R 0 0 - R 0 1 - R 0 1| ≤ n₀₂)
    (h10 : |R 1 1 - R 0 1| ≤ m₁₀) (h11 : |(R 1 2 - R 0 2) - (R 1 0 - R 0 0)| ≤ m₁₁)
    (h12 : |mixed12 R| ≤ m₁₂)
    (hsum : n₀₁ / 2 * T₂ + n₀₂ / 2 * T₂ ^ 2 +
      T₁ * (m₁₀ + m₁₁ / 2 * T₂ + m₁₂ / 2 * T₂ ^ 2) ≤ r) :
    |mixed12 (fun b k ↦ gr (R b k))| ≤ 576 * M / (T₁ * T₂ ^ 2) := by
  have key := norm_mixed12_comp_le (fun b k ↦ ((R b k : ℝ) : ℂ)) g ((R 0 1 : ℝ) : ℂ) hT₁ hT₂ hg
    (fun w₁ w₂ hw₁ hw₂ ↦ (norm_interp23_ofReal_sub_le R hw₁ hw₂ h01 h02 h10 h11 h12).trans hsum)
  have e : mixed12 (fun b k ↦ g ((R b k : ℝ) : ℂ)) =
      ((mixed12 (fun b k ↦ gr (R b k)) : ℝ) : ℂ) := by
    simp only [mixed12, hreal, Complex.ofReal_add, Complex.ofReal_sub]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at key
  exact key

/-- **THE SECOND DIFFERENCE OF A FUNCTION OF A REAL FAMILY.** For a real family on three nodes
    with the bounds `n₁`, `n₂` of the difference of its outer values and of its second
    difference, and a radius `T ≥ 8` with `n₁ / 2 T + n₂ / 2 T ^ 2 ≤ r`:
    `|secondDiff3 (gr ∘ F)| ≤ 64 M / T ^ 2`. -/
theorem abs_secondDiff3_comp_le (F : Fin 3 → ℝ) (gr : ℝ → ℝ) (g : ℂ → ℂ) {r M T n₁ n₂ : ℝ}
    (hT : 8 ≤ T)
    (hg : ∀ w : ℂ, ‖w - ((F 1 : ℝ) : ℂ)‖ ≤ r → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ k, g ((F k : ℝ) : ℂ) = ((gr (F k) : ℝ) : ℂ))
    (h1 : |F 2 - F 0| ≤ n₁) (h2 : |F 2 + F 0 - F 1 - F 1| ≤ n₂)
    (hsum : n₁ / 2 * T + n₂ / 2 * T ^ 2 ≤ r) :
    |secondDiff3 (fun k ↦ gr (F k))| ≤ 64 * M / T ^ 2 := by
  have key := norm_secondDiff3_comp_le (fun k ↦ ((F k : ℝ) : ℂ)) g ((F 1 : ℝ) : ℂ) hT hg
    (fun w hw ↦ (norm_interp3_ofReal_sub_le F hw h1 h2).trans hsum)
  have e : secondDiff3 (fun k ↦ g ((F k : ℝ) : ℂ)) =
      ((secondDiff3 (fun k ↦ gr (F k)) : ℝ) : ℂ) := by
    simp only [secondDiff3, hreal, Complex.ofReal_add, Complex.ofReal_sub]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at key
  exact key


end

end Aperanton.DifferencesOfAHolomorphicFunctionOfAFamilyOnNodes4D
