/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RadiusOfThePathsOfACoarseLinkAsATermOnAGaugeBallOfTheComplexifiedChart4D
import Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D

/-!
# The normaliser of SU(2) in the dial and the part of `peak` of the order of the inverse sharpness

Namespace `Aperanton.NormaliserOfSU2InTheDial4D`.

## What it binds
The normaliser `stapledLinkNorm` of the kernel of a block step at the chart field
`blockFibreGroupField`, its closed form `su2_log_stapledLinkNorm_range` for SU(2) (root 2109),
the radius of the paths `chartPathRadius`, its extension `radHol` to the complexified chart and
the bounds of a term with real values at the real points of a gauge ball (root 2111); the
function `peak` (root 1520), its exact form `peak_exact` in the sharpness and the smooth
function `radialCorrection` of the plane (`InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D`).

## What it proves
* `exists_four_point_bound_of_contDiff`: THE FOUR-POINT BOUND. For a smooth `f` and a compact
  convex `K` there are `C₁, C₂ ≥ 0` with, at all four points of `K`,
  `|f P₁ - f P₂ - f P₃ + f P₄| ≤ C₁ ‖P₁ - P₂ - P₃ + P₄‖ + C₂ (‖P₁ - P₃‖ + ‖P₂ - P₄‖) ‖P₃ - P₄‖`:
  the Lipschitz bound and the bound of the mixed second difference with two step lengths.
* `peakBox`, `mem_peakBox`, `exists_radialCorrection_four_point_bound`, `peakLip`, `peakMix`,
  `peakLip_nonneg`, `peakMix_nonneg`, `abs_radialCorrection_four_point_le`: the two constants
  of `radialCorrection 1` on the box `[0, 1] × [1 / 2, 3]`.
* `norm_zero_pair`, `norm_pair_zero`, `abs_radialCorrection_four_le`,
  `abs_radialCorrection_sub_le`, `abs_radialCorrection_mixed_le`: the four-point bound in the
  radius at one `τ`, the Lipschitz bound in the radius, and the mixed difference in `τ` and
  the radius, `2 peakMix |τ - τ'| |r - r'|`.
* `peakPart`, `peak_mul_eq`: THE CLOSED FORM IN THE SHARPNESS. For `a > 0` and `r ≥ 1 / 2`:
  `peak (a r) = peak a + 3 / 2 log r + a⁻¹ peakPart a r`,
  `peakPart a r = radialCorrection 1 (stepSize a, r)`.
* `stepSize_nonneg`, `stepSize_le_one`, `stepSize_sq_mul`, `abs_stepSize_sub_le`,
  `one_sub_inv_sq_le`: `stepSize a` lies in `[0, 1]` for `a ≥ 1`,
  `stepSize (μ ^ 2 a) = μ⁻¹ stepSize a`, `|stepSize a - stepSize (μ ^ 2 a)| ≤ μ - 1` and
  `0 ≤ 1 - (μ ^ 2)⁻¹ ≤ 2 (μ - 1)` for `μ ≥ 1`.
* `dial_identity_of_closedForms`: the identity of numbers between four closed forms
  `A = 2 (a r) - k`, `k = k₀ + 3 / 2 l + a⁻¹ w`, at the sharpnesses `a` and `μ ^ 2 a`.
* `peakDial`, `abs_peakDial_sub_le`: THE DIAL OF THE PART OF `peak` AT FOUR RADII.
  `peakDial a μ r r' = peakPart a r - (μ ^ 2)⁻¹ peakPart (μ ^ 2 a) r'`; for `a, μ ≥ 1` and four
  radii of `[1 / 2, 3]` with `|r₁ - r₃|, |r₂ - r₄| ≤ δ`, `|r₃ - r₄| ≤ lam`,
  `|r₁ - r₂ - r₃ + r₄| ≤ ε`: `|peakDial a μ r₁ r₃ - peakDial a μ r₂ r₄| ≤
  peakLip ε + 2 peakMix δ lam + 2 (peakLip + peakMix) (μ - 1) lam`.
* `linkGauge_real_smul`, `linkGauge_real_add_le`, `abs_chartPathRadius_ray_le`,
  `abs_chartPathRadius_ray_sub_le`: the gauge of the links at real points, and THE RAY DEFECT
  OF THE RADIUS, `|ϱ (μ x) - ϱ x| ≤ (μ - 1) (2 sqrt (3 d) / R)`, with its change along a line.
* `radBall_su2`, `sqrt_three_repDim_su2`, `sqrt_six_le_three`, `su2_chartPathRadius_mem`,
  `su2_log_stapledLinkNorm_gaugeBall`, `su2_gaugeBall_of_box`: for SU(2) the gauge ball has the
  radius `1 / 2016`; at its real points the radius of the paths lies in `[1 / 2, 3]` and the
  logarithm of the normaliser is `2 (a ϱ) - peak (a ϱ)`.
* `su2_dial_log_stapledLinkNorm_chartField`,
  `su2_dial_log_stapledLinkNorm_chartField_realDefect`: THE NORMALISER OF ONE COARSE LINK OF
  SU(2) IN THE DIAL. The logarithm of the normaliser at the sharpness `a` and the chart point
  `μ x`, less the one at the sharpness `μ ^ 2 a` and the chart point `x`, less the same at the
  centre of the chart, is `2 a (ϱ (μ x) - μ ^ 2 ϱ x + (μ ^ 2 - 1) ϱ 0)
  - 3 / 2 (log ϱ (μ x) - log ϱ x) - a⁻¹ (peakDial at the point - peakDial at the centre)`; the
  first bracket is the dilation defect `realDefect` of the radius less its term of the first
  degree.
* `abs_su2_peakDial_centred_le`: THE SUPREMUM of the centred dial of the part of `peak`,
  `(μ - 1) (2 sqrt 6 / R) (3 peakLip + 2 peakMix + 2 peakMix (2 sqrt 6 / R))`.
* `abs_su2_peakDial_sub_le`: ITS CHANGE ALONG A LINE,
  `(μ - 1) (2 sqrt 6 / ρ) (2 peakLip / R + 2 peakMix (2 sqrt 6 / R) + 2 (peakLip + peakMix))`.

## Its place
In the dial `κ` of the block step the sharpness of the kernel is `a = a_ker κ`, and a dilation
`μ` of the chart goes with the dial `μ ^ 2 κ`. The logarithm of the normaliser of one coarse
link is `2 a ϱ - peak (a ϱ)` (root 2109). This module writes its difference under a dilation,
centred at the centre of the chart, as three terms: `2 a` times the dilation defect of the
radius (a term with the dial; root 2111), `3 / 2` times the ray defect of the logarithm of the
radius (a term with no dial; root 2111), and `a⁻¹` times the centred dial of the part of
`peak`, whose supremum and change along a line are bounded here with two constants that are
numbers. It works towards the hypotheses `hsup` and `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066) for the normaliser term.

## Domain of the theorems
The four-point bound holds for every smooth real function on a real normed space and every
compact convex set; the statements of section 4 for every compact connected simple Lie group
in its carrier; those of section 5 for SU(2), at every pair of lattices of a block step, every
background whose mean over the pairs of the paths of the coarse link is at least `1`, and
every coarse link.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.NormaliserOfSU2InTheDial4D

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

open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D

open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D
  (radialCorrection radialCorrection_smooth peak_exact stepSize size_sq)
open scoped ContDiff

noncomputable section

/-! ## Section 1. The four-point bound of a smooth function on a compact convex set -/

/-- **THE FOUR-POINT BOUND.** For a smooth function `f` and a compact convex set `K` there are
    `C₁, C₂ ≥ 0` with, for all four points of `K`,
    `|f P₁ - f P₂ - f P₃ + f P₄| ≤ C₁ ‖P₁ - P₂ - P₃ + P₄‖ + C₂ (‖P₁ - P₃‖ + ‖P₂ - P₄‖) ‖P₃ - P₄‖`.
    With `P₃ = P₄` it is the Lipschitz bound, with the four corners of a parallelogram the bound
    of the mixed second difference. -/
theorem exists_four_point_bound_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ P₁ P₂ P₃ P₄ : E, P₁ ∈ K → P₂ ∈ K → P₃ ∈ K → P₄ ∈ K →
      |f P₁ - f P₂ - f P₃ + f P₄| ≤
        C₁ * ‖P₁ - P₂ - P₃ + P₄‖ + C₂ * ((‖P₁ - P₃‖ + ‖P₂ - P₄‖) * ‖P₃ - P₄‖) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hf1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hf1d : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by simp)
  have hf2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hf1.fderiv_right (m := ∞) (by simp)
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ f)
    hf1.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f))
    hf2.continuous.continuousOn
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B₂ * ‖y - x‖ :=
    fun x hx y hy ↦ hKc.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf1d z) hB₂ hx hy
  refine ⟨|B₁|, |B₂|, abs_nonneg _, abs_nonneg _, fun P₁ P₂ P₃ P₄ h1 h2 h3 h4 ↦ ?_⟩
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      P₂ + t • (P₁ - P₂) ∈ K ∧ P₄ + t • (P₃ - P₄) ∈ K := by
    intro t ht
    have e1 : P₂ + t • (P₁ - P₂) = (1 - t) • P₂ + t • P₁ := by module
    have e2 : P₄ + t • (P₃ - P₄) = (1 - t) • P₄ + t • P₃ := by module
    have ha : (0 : ℝ) ≤ 1 - t := by linarith [ht.2]
    constructor
    · rw [e1]
      exact hKc h2 h1 ha ht.1 (by ring)
    · rw [e2]
      exact hKc h4 h3 ha ht.1 (by ring)
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ f (P₂ + s • (P₁ - P₂)) - f (P₄ + s • (P₃ - P₄)))
        (fderiv ℝ f (P₂ + t • (P₁ - P₂)) (P₁ - P₂) -
          fderiv ℝ f (P₄ + t • (P₃ - P₄)) (P₃ - P₄)) (Set.Icc (0 : ℝ) 1) t := by
    intro t _
    have d1 : HasDerivAt (fun s : ℝ ↦ P₂ + s • (P₁ - P₂)) (P₁ - P₂) t := by
      simpa using ((hasDerivAt_id' t).smul_const (P₁ - P₂)).const_add P₂
    have d2 : HasDerivAt (fun s : ℝ ↦ P₄ + s • (P₃ - P₄)) (P₃ - P₄) t := by
      simpa using ((hasDerivAt_id' t).smul_const (P₃ - P₄)).const_add P₄
    have d3 := (hfd _).hasFDerivAt.comp_hasDerivAt t d1
    have d4 := (hfd _).hasFDerivAt.comp_hasDerivAt t d2
    exact (d3.sub d4).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖fderiv ℝ f (P₂ + t • (P₁ - P₂)) (P₁ - P₂) -
          fderiv ℝ f (P₄ + t • (P₃ - P₄)) (P₃ - P₄)‖ ≤
        |B₁| * ‖P₁ - P₂ - P₃ + P₄‖ + |B₂| * ((‖P₁ - P₃‖ + ‖P₂ - P₄‖) * ‖P₃ - P₄‖) := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    obtain ⟨hA, hB⟩ := hmem t htI
    have e : fderiv ℝ f (P₂ + t • (P₁ - P₂)) (P₁ - P₂) -
          fderiv ℝ f (P₄ + t • (P₃ - P₄)) (P₃ - P₄) =
        fderiv ℝ f (P₂ + t • (P₁ - P₂)) (P₁ - P₂ - P₃ + P₄) +
          (fderiv ℝ f (P₂ + t • (P₁ - P₂)) - fderiv ℝ f (P₄ + t • (P₃ - P₄))) (P₃ - P₄) := by
      rw [_root_.sub_apply, show P₁ - P₂ - P₃ + P₄ = (P₁ - P₂) - (P₃ - P₄) by abel,
        map_sub (fderiv ℝ f (P₂ + t • (P₁ - P₂))) (P₁ - P₂) (P₃ - P₄)]
      ring
    rw [e]
    have n1 := (fderiv ℝ f (P₂ + t • (P₁ - P₂))).le_opNorm (P₁ - P₂ - P₃ + P₄)
    have n2 := (fderiv ℝ f (P₂ + t • (P₁ - P₂)) - fderiv ℝ f (P₄ + t • (P₃ - P₄))).le_opNorm
      (P₃ - P₄)
    have n3 := hB₁ _ hA
    have n4 := hlip _ hB _ hA
    have e2 : P₂ + t • (P₁ - P₂) - (P₄ + t • (P₃ - P₄)) =
        (1 - t) • (P₂ - P₄) + t • (P₁ - P₃) := by module
    have ha : (0 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have n5 : ‖P₂ + t • (P₁ - P₂) - (P₄ + t • (P₃ - P₄))‖ ≤ ‖P₁ - P₃‖ + ‖P₂ - P₄‖ := by
      rw [e2]
      calc ‖(1 - t) • (P₂ - P₄) + t • (P₁ - P₃)‖
          ≤ ‖(1 - t) • (P₂ - P₄)‖ + ‖t • (P₁ - P₃)‖ := norm_add_le _ _
        _ = (1 - t) * ‖P₂ - P₄‖ + t * ‖P₁ - P₃‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
              abs_of_nonneg ht.1]
        _ ≤ ‖P₁ - P₃‖ + ‖P₂ - P₄‖ := by
            have a1 : (1 - t) * ‖P₂ - P₄‖ ≤ 1 * ‖P₂ - P₄‖ :=
              mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _)
            have a2 : t * ‖P₁ - P₃‖ ≤ 1 * ‖P₁ - P₃‖ :=
              mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
            linarith
    have m1 : ‖fderiv ℝ f (P₂ + t • (P₁ - P₂))‖ * ‖P₁ - P₂ - P₃ + P₄‖ ≤
        |B₁| * ‖P₁ - P₂ - P₃ + P₄‖ :=
      mul_le_mul_of_nonneg_right (n3.trans (le_abs_self _)) (norm_nonneg _)
    have m2 : ‖fderiv ℝ f (P₂ + t • (P₁ - P₂)) - fderiv ℝ f (P₄ + t • (P₃ - P₄))‖ ≤
        |B₂| * (‖P₁ - P₃‖ + ‖P₂ - P₄‖) :=
      calc ‖fderiv ℝ f (P₂ + t • (P₁ - P₂)) - fderiv ℝ f (P₄ + t • (P₃ - P₄))‖
          ≤ B₂ * ‖P₂ + t • (P₁ - P₂) - (P₄ + t • (P₃ - P₄))‖ := n4
        _ ≤ |B₂| * ‖P₂ + t • (P₁ - P₂) - (P₄ + t • (P₃ - P₄))‖ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ ≤ |B₂| * (‖P₁ - P₃‖ + ‖P₂ - P₄‖) := mul_le_mul_of_nonneg_left n5 (abs_nonneg _)
    have m3 := mul_le_mul_of_nonneg_right m2 (norm_nonneg (P₃ - P₄))
    have m4 := norm_add_le (fderiv ℝ f (P₂ + t • (P₁ - P₂)) (P₁ - P₂ - P₃ + P₄))
      ((fderiv ℝ f (P₂ + t • (P₁ - P₂)) - fderiv ℝ f (P₄ + t • (P₃ - P₄))) (P₃ - P₄))
    linarith
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbound
  simp only [one_smul, zero_smul, add_zero] at key
  rw [Real.norm_eq_abs] at key
  have e : f P₁ - f P₂ - f P₃ + f P₄ =
      f (P₂ + (P₁ - P₂)) - f (P₄ + (P₃ - P₄)) - (f P₂ - f P₄) := by
    rw [add_sub_cancel, add_sub_cancel]
    ring
  rw [e]
  exact key

/-! ## Section 2. The part of `peak` of the order of the inverse sharpness -/

/-- The points `(τ, r)` with `0 ≤ τ ≤ 1` and `1 / 2 ≤ r ≤ 3`. -/
def peakBox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 3

theorem mem_peakBox {τ r : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 3) :
    (τ, r) ∈ peakBox :=
  ⟨⟨hτ0, hτ1⟩, ⟨hr0, hr1⟩⟩

theorem exists_radialCorrection_four_point_bound :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ P₁ P₂ P₃ P₄ : ℝ × ℝ, P₁ ∈ peakBox → P₂ ∈ peakBox →
      P₃ ∈ peakBox → P₄ ∈ peakBox →
      |radialCorrection 1 P₁ - radialCorrection 1 P₂ - radialCorrection 1 P₃ +
          radialCorrection 1 P₄| ≤
        C₁ * ‖P₁ - P₂ - P₃ + P₄‖ + C₂ * ((‖P₁ - P₃‖ + ‖P₂ - P₄‖) * ‖P₃ - P₄‖) :=
  exists_four_point_bound_of_contDiff (radialCorrection_smooth one_pos)
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))

/-- The Lipschitz constant of the part of `peak` on `peakBox`. -/
def peakLip : ℝ := Classical.choose exists_radialCorrection_four_point_bound

/-- The constant of the mixed differences of the part of `peak` on `peakBox`. -/
def peakMix : ℝ :=
  Classical.choose (Classical.choose_spec exists_radialCorrection_four_point_bound)

theorem peakLip_nonneg : 0 ≤ peakLip :=
  (Classical.choose_spec (Classical.choose_spec exists_radialCorrection_four_point_bound)).1

theorem peakMix_nonneg : 0 ≤ peakMix :=
  (Classical.choose_spec (Classical.choose_spec exists_radialCorrection_four_point_bound)).2.1

theorem abs_radialCorrection_four_point_le {P₁ P₂ P₃ P₄ : ℝ × ℝ} (h1 : P₁ ∈ peakBox)
    (h2 : P₂ ∈ peakBox) (h3 : P₃ ∈ peakBox) (h4 : P₄ ∈ peakBox) :
    |radialCorrection 1 P₁ - radialCorrection 1 P₂ - radialCorrection 1 P₃ +
        radialCorrection 1 P₄| ≤
      peakLip * ‖P₁ - P₂ - P₃ + P₄‖ + peakMix * ((‖P₁ - P₃‖ + ‖P₂ - P₄‖) * ‖P₃ - P₄‖) :=
  (Classical.choose_spec (Classical.choose_spec exists_radialCorrection_four_point_bound)).2.2
    P₁ P₂ P₃ P₄ h1 h2 h3 h4

/-- The norm of a pair with the first entry zero. -/
theorem norm_zero_pair (b : ℝ) : ‖((0, b) : ℝ × ℝ)‖ = |b| := by
  rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs]
  exact max_eq_right (abs_nonneg _)

/-- The norm of a pair with the second entry zero. -/
theorem norm_pair_zero (b : ℝ) : ‖((b, 0) : ℝ × ℝ)‖ = |b| := by
  rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs]
  exact max_eq_left (abs_nonneg _)

/-- **THE FOUR-POINT BOUND IN THE RADIUS.** At one `τ` of `[0, 1]` and four radii of
    `[1 / 2, 3]`. -/
theorem abs_radialCorrection_four_le {τ r₁ r₂ r₃ r₄ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h1 : r₁ ∈ Set.Icc (1 / 2 : ℝ) 3) (h2 : r₂ ∈ Set.Icc (1 / 2 : ℝ) 3)
    (h3 : r₃ ∈ Set.Icc (1 / 2 : ℝ) 3) (h4 : r₄ ∈ Set.Icc (1 / 2 : ℝ) 3) :
    |radialCorrection 1 (τ, r₁) - radialCorrection 1 (τ, r₂) - radialCorrection 1 (τ, r₃) +
        radialCorrection 1 (τ, r₄)| ≤
      peakLip * |r₁ - r₂ - r₃ + r₄| + peakMix * ((|r₁ - r₃| + |r₂ - r₄|) * |r₃ - r₄|) := by
  have key := abs_radialCorrection_four_point_le (mem_peakBox hτ0 hτ1 h1.1 h1.2)
    (mem_peakBox hτ0 hτ1 h2.1 h2.2) (mem_peakBox hτ0 hτ1 h3.1 h3.2)
    (mem_peakBox hτ0 hτ1 h4.1 h4.2)
  have e0 : ((τ, r₁) : ℝ × ℝ) - (τ, r₂) - (τ, r₃) + (τ, r₄) = (0, r₁ - r₂ - r₃ + r₄) :=
    Prod.ext (show τ - τ - τ + τ = 0 by ring) rfl
  have e1 : ((τ, r₁) : ℝ × ℝ) - (τ, r₃) = (0, r₁ - r₃) :=
    Prod.ext (show τ - τ = 0 by ring) rfl
  have e2 : ((τ, r₂) : ℝ × ℝ) - (τ, r₄) = (0, r₂ - r₄) :=
    Prod.ext (show τ - τ = 0 by ring) rfl
  have e3 : ((τ, r₃) : ℝ × ℝ) - (τ, r₄) = (0, r₃ - r₄) :=
    Prod.ext (show τ - τ = 0 by ring) rfl
  rw [e0, e1, e2, e3, norm_zero_pair, norm_zero_pair, norm_zero_pair, norm_zero_pair] at key
  exact key

/-- **THE LIPSCHITZ BOUND IN THE RADIUS.** -/
theorem abs_radialCorrection_sub_le {τ r r' : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h : r ∈ Set.Icc (1 / 2 : ℝ) 3) (h' : r' ∈ Set.Icc (1 / 2 : ℝ) 3) :
    |radialCorrection 1 (τ, r) - radialCorrection 1 (τ, r')| ≤ peakLip * |r - r'| := by
  have key := abs_radialCorrection_four_le hτ0 hτ1 h h' h' h'
  simp only [sub_self, abs_zero, mul_zero, add_zero] at key
  have e : radialCorrection 1 (τ, r) - radialCorrection 1 (τ, r') -
      radialCorrection 1 (τ, r') + radialCorrection 1 (τ, r') =
      radialCorrection 1 (τ, r) - radialCorrection 1 (τ, r') := by ring
  have e' : r - r' - r' + r' = r - r' := by ring
  rw [e, e'] at key
  exact key

/-- **THE MIXED DIFFERENCE IN `τ` AND THE RADIUS.** -/
theorem abs_radialCorrection_mixed_le {τ τ' r r' : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτ0' : 0 ≤ τ') (hτ1' : τ' ≤ 1) (h : r ∈ Set.Icc (1 / 2 : ℝ) 3)
    (h' : r' ∈ Set.Icc (1 / 2 : ℝ) 3) :
    |radialCorrection 1 (τ, r) - radialCorrection 1 (τ, r') - radialCorrection 1 (τ', r) +
        radialCorrection 1 (τ', r')| ≤ 2 * peakMix * (|τ - τ'| * |r - r'|) := by
  have key := abs_radialCorrection_four_point_le (mem_peakBox hτ0 hτ1 h.1 h.2)
    (mem_peakBox hτ0 hτ1 h'.1 h'.2) (mem_peakBox hτ0' hτ1' h.1 h.2)
    (mem_peakBox hτ0' hτ1' h'.1 h'.2)
  have e0 : ((τ, r) : ℝ × ℝ) - (τ, r') - (τ', r) + (τ', r') = 0 :=
    Prod.ext (show τ - τ - τ' + τ' = 0 by ring) (show r - r' - r + r' = 0 by ring)
  have e1 : ((τ, r) : ℝ × ℝ) - (τ', r) = (τ - τ', 0) :=
    Prod.ext rfl (show r - r = 0 by ring)
  have e2 : ((τ, r') : ℝ × ℝ) - (τ', r') = (τ - τ', 0) :=
    Prod.ext rfl (show r' - r' = 0 by ring)
  have e3 : ((τ', r) : ℝ × ℝ) - (τ', r') = (0, r - r') :=
    Prod.ext (show τ' - τ' = 0 by ring) rfl
  rw [e0, e1, e2, e3, norm_zero, mul_zero, zero_add, norm_pair_zero, norm_zero_pair] at key
  calc _ ≤ peakMix * ((|τ - τ'| + |τ - τ'|) * |r - r'|) := key
    _ = 2 * peakMix * (|τ - τ'| * |r - r'|) := by ring

/-! ## Section 3. The closed form in the sharpness and the dial of the part of `peak` -/

/-- The part of `peak` of the order of the inverse sharpness, without its factor. -/
def peakPart (a r : ℝ) : ℝ := radialCorrection 1 (stepSize a, r)

/-- **THE CLOSED FORM IN THE SHARPNESS.** For `a > 0` and `r ≥ 1 / 2`:
    `peak (a r) = peak a + 3 / 2 log r + a⁻¹ peakPart a r`. -/
theorem peak_mul_eq {a r : ℝ} (ha : 0 < a) (hr : 1 / 2 ≤ r) :
    SU2StapledNormalizer4D.peak (a * r) =
      SU2StapledNormalizer4D.peak a + 3 / 2 * Real.log r + a⁻¹ * peakPart a r := by
  have h := peak_exact (α := 1) (κ := a) (r := r) one_pos ha hr
  simp only [one_mul] at h
  rw [size_sq ha] at h
  unfold peakPart
  linarith

theorem stepSize_nonneg (a : ℝ) : 0 ≤ stepSize a := by
  unfold stepSize
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem stepSize_le_one {a : ℝ} (ha : 1 ≤ a) : stepSize a ≤ 1 := by
  unfold stepSize
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ha)

theorem stepSize_sq_mul {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    stepSize (μ ^ 2 * a) = μ⁻¹ * stepSize a := by
  unfold stepSize
  rw [Real.sqrt_mul (sq_nonneg μ) a, Real.sqrt_sq hμ.le, _root_.mul_inv]

theorem abs_stepSize_sub_le {a μ : ℝ} (ha : 1 ≤ a) (hμ : 1 ≤ μ) :
    |stepSize a - stepSize (μ ^ 2 * a)| ≤ μ - 1 := by
  have hμ0 : 0 < μ := by linarith
  have hy0 := stepSize_nonneg a
  have hy1 := stepSize_le_one ha
  have hinv : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ
  have hcan : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ0.ne'
  have e1 : 1 - μ⁻¹ = μ⁻¹ * (μ - 1) := by rw [mul_sub, hcan, mul_one]
  have h1 : 1 - μ⁻¹ ≤ μ - 1 := by
    rw [e1]
    calc μ⁻¹ * (μ - 1) ≤ 1 * (μ - 1) := mul_le_mul_of_nonneg_right hinv (by linarith)
      _ = μ - 1 := one_mul _
  have e : stepSize a - μ⁻¹ * stepSize a = (1 - μ⁻¹) * stepSize a := by ring
  rw [stepSize_sq_mul hμ0, e, abs_of_nonneg (mul_nonneg (by linarith) hy0)]
  calc (1 - μ⁻¹) * stepSize a ≤ (1 - μ⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left hy1 (by linarith)
    _ ≤ μ - 1 := by linarith

theorem one_sub_inv_sq_le {μ : ℝ} (hμ : 1 ≤ μ) :
    0 ≤ 1 - (μ ^ 2)⁻¹ ∧ 1 - (μ ^ 2)⁻¹ ≤ 2 * (μ - 1) := by
  have hμ0 : 0 < μ := by linarith
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hone : 1 ≤ μ ^ 2 := by nlinarith
  have h1 : (μ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hone
  have h2 : (1 - 2 * (μ - 1)) * μ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg (μ - 1)) (by linarith : (0 : ℝ) ≤ 2 * μ + 1)]
  have h3 : (μ ^ 2)⁻¹ * μ ^ 2 = 1 := inv_mul_cancel₀ hμ2.ne'
  have h4 : 1 - 2 * (μ - 1) ≤ (μ ^ 2)⁻¹ := le_of_mul_le_mul_right (h2.trans h3.ge) hμ2
  constructor <;> linarith

/-- **THE CLOSED FORMS AT FOUR POINTS.** The identity of numbers behind the normaliser in the
    dial: four closed forms `A = 2 (a r) - k` at the sharpnesses `a`, `μ ^ 2 a` and the radii
    `p`, `q`, `c`, `c`, with `k = k₀ + 3 / 2 l + a⁻¹ w`. -/
theorem dial_identity_of_closedForms
    {a μ p q c A₁ A₂ A₃ A₄ k₁ k₂ k₃ k₄ ka kb l₁ l₂ l₃ w₁ w₂ w₃ w₄ : ℝ}
    (h1 : A₁ = 2 * (a * p) - k₁) (h2 : A₂ = 2 * (μ ^ 2 * a * q) - k₂)
    (h3 : A₃ = 2 * (a * c) - k₃) (h4 : A₄ = 2 * (μ ^ 2 * a * c) - k₄)
    (e1 : k₁ = ka + 3 / 2 * l₁ + a⁻¹ * w₁) (e2 : k₂ = kb + 3 / 2 * l₂ + (μ ^ 2 * a)⁻¹ * w₂)
    (e3 : k₃ = ka + 3 / 2 * l₃ + a⁻¹ * w₃) (e4 : k₄ = kb + 3 / 2 * l₃ + (μ ^ 2 * a)⁻¹ * w₄) :
    A₁ - A₂ - (A₃ - A₄) =
      2 * a * (p - μ ^ 2 * q + (μ ^ 2 - 1) * c) - 3 / 2 * (l₁ - l₂) -
        a⁻¹ * (w₁ - (μ ^ 2)⁻¹ * w₂ - (w₃ - (μ ^ 2)⁻¹ * w₄)) := by
  rw [h1, h2, h3, h4, e1, e2, e3, e4]
  ring

/-- The dial of the part of `peak`: the part at the sharpness `a` and the radius `r` less
    `(μ ^ 2)⁻¹` times the part at the sharpness `μ ^ 2 a` and the radius `r'`. -/
def peakDial (a μ r r' : ℝ) : ℝ := peakPart a r - (μ ^ 2)⁻¹ * peakPart (μ ^ 2 * a) r'

/-- **THE DIAL OF THE PART OF `peak` AT FOUR RADII.** For `a ≥ 1`, `μ ≥ 1` and four radii of
    `[1 / 2, 3]` with `|r₁ - r₃|, |r₂ - r₄| ≤ δ`, `|r₃ - r₄| ≤ lam` and
    `|r₁ - r₂ - r₃ + r₄| ≤ ε`:
    `|peakDial a μ r₁ r₃ - peakDial a μ r₂ r₄| ≤
      peakLip ε + 2 peakMix δ lam + 2 (peakLip + peakMix) (μ - 1) lam`. -/
theorem abs_peakDial_sub_le {a μ r₁ r₂ r₃ r₄ δ lam ε : ℝ} (ha : 1 ≤ a) (hμ : 1 ≤ μ)
    (h1 : r₁ ∈ Set.Icc (1 / 2 : ℝ) 3) (h2 : r₂ ∈ Set.Icc (1 / 2 : ℝ) 3)
    (h3 : r₃ ∈ Set.Icc (1 / 2 : ℝ) 3) (h4 : r₄ ∈ Set.Icc (1 / 2 : ℝ) 3)
    (h13 : |r₁ - r₃| ≤ δ) (h24 : |r₂ - r₄| ≤ δ) (h34 : |r₃ - r₄| ≤ lam)
    (he : |r₁ - r₂ - r₃ + r₄| ≤ ε) :
    |peakDial a μ r₁ r₃ - peakDial a μ r₂ r₄| ≤
      peakLip * ε + 2 * peakMix * (δ * lam) + 2 * (peakLip + peakMix) * ((μ - 1) * lam) := by
  have hμ0 : 0 < μ := by linarith
  have hone : 1 ≤ μ ^ 2 := by nlinarith
  have ha' : 1 ≤ μ ^ 2 * a := one_le_mul_of_one_le_of_one_le hone ha
  have hy0 := stepSize_nonneg a
  have hy1 := stepSize_le_one ha
  have hy0' := stepSize_nonneg (μ ^ 2 * a)
  have hy1' := stepSize_le_one ha'
  have hyy := abs_stepSize_sub_le ha hμ
  obtain ⟨hc0, hc1⟩ := one_sub_inv_sq_le hμ
  have hL := peakLip_nonneg
  have hM := peakMix_nonneg
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h13
  have hlam : 0 ≤ lam := (abs_nonneg _).trans h34
  have hμ1 : 0 ≤ μ - 1 := by linarith
  have hA := abs_radialCorrection_four_le hy0 hy1 h1 h2 h3 h4
  have hB := abs_radialCorrection_mixed_le hy0 hy1 hy0' hy1' h3 h4
  have hC := abs_radialCorrection_sub_le hy0' hy1' h3 h4
  have bA : |radialCorrection 1 (stepSize a, r₁) - radialCorrection 1 (stepSize a, r₂) -
        radialCorrection 1 (stepSize a, r₃) + radialCorrection 1 (stepSize a, r₄)| ≤
      peakLip * ε + peakMix * ((δ + δ) * lam) := by
    have t1 := mul_le_mul_of_nonneg_left he hL
    have t2 : (|r₁ - r₃| + |r₂ - r₄|) * |r₃ - r₄| ≤ (δ + δ) * lam :=
      mul_le_mul (add_le_add h13 h24) h34 (abs_nonneg _) (by linarith)
    have t3 := mul_le_mul_of_nonneg_left t2 hM
    linarith
  have bB : |radialCorrection 1 (stepSize a, r₃) - radialCorrection 1 (stepSize a, r₄) -
        radialCorrection 1 (stepSize (μ ^ 2 * a), r₃) +
        radialCorrection 1 (stepSize (μ ^ 2 * a), r₄)| ≤
      2 * peakMix * ((μ - 1) * lam) := by
    have t1 : |stepSize a - stepSize (μ ^ 2 * a)| * |r₃ - r₄| ≤ (μ - 1) * lam :=
      mul_le_mul hyy h34 (abs_nonneg _) hμ1
    have t2 := mul_le_mul_of_nonneg_left t1 (by linarith : (0 : ℝ) ≤ 2 * peakMix)
    linarith
  have bC : |(1 - (μ ^ 2)⁻¹) * (radialCorrection 1 (stepSize (μ ^ 2 * a), r₃) -
        radialCorrection 1 (stepSize (μ ^ 2 * a), r₄))| ≤
      2 * (μ - 1) * (peakLip * lam) := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul hc1 (hC.trans (mul_le_mul_of_nonneg_left h34 hL)) (abs_nonneg _)
      (by linarith)
  have e : peakDial a μ r₁ r₃ - peakDial a μ r₂ r₄ =
      (radialCorrection 1 (stepSize a, r₁) - radialCorrection 1 (stepSize a, r₂) -
          radialCorrection 1 (stepSize a, r₃) + radialCorrection 1 (stepSize a, r₄)) +
        (radialCorrection 1 (stepSize a, r₃) - radialCorrection 1 (stepSize a, r₄) -
          radialCorrection 1 (stepSize (μ ^ 2 * a), r₃) +
          radialCorrection 1 (stepSize (μ ^ 2 * a), r₄)) +
        (1 - (μ ^ 2)⁻¹) * (radialCorrection 1 (stepSize (μ ^ 2 * a), r₃) -
          radialCorrection 1 (stepSize (μ ^ 2 * a), r₄)) := by
    unfold peakDial peakPart
    ring
  rw [e]
  have t1 := abs_add_le
    ((radialCorrection 1 (stepSize a, r₁) - radialCorrection 1 (stepSize a, r₂) -
        radialCorrection 1 (stepSize a, r₃) + radialCorrection 1 (stepSize a, r₄)) +
      (radialCorrection 1 (stepSize a, r₃) - radialCorrection 1 (stepSize a, r₄) -
        radialCorrection 1 (stepSize (μ ^ 2 * a), r₃) +
        radialCorrection 1 (stepSize (μ ^ 2 * a), r₄)))
    ((1 - (μ ^ 2)⁻¹) * (radialCorrection 1 (stepSize (μ ^ 2 * a), r₃) -
      radialCorrection 1 (stepSize (μ ^ 2 * a), r₄)))
  have t2 := abs_add_le
    (radialCorrection 1 (stepSize a, r₁) - radialCorrection 1 (stepSize a, r₂) -
      radialCorrection 1 (stepSize a, r₃) + radialCorrection 1 (stepSize a, r₄))
    (radialCorrection 1 (stepSize a, r₃) - radialCorrection 1 (stepSize a, r₄) -
      radialCorrection 1 (stepSize (μ ^ 2 * a), r₃) +
      radialCorrection 1 (stepSize (μ ^ 2 * a), r₄))
  linarith

/-! ## Section 4. The radius on the box: the gauge of real points and its ray defect -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The gauge of the links at a real multiple of a real chart point. -/
theorem linkGauge_real_smul (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {μ : ℝ} (hμ : 0 ≤ μ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkGauge L Nc Nf (fun i ↦ (((μ • x) i : ℝ) : ℂ)) =
      μ * linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) := by
  rw [ofReal_smul_chart, linkGauge_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hμ]

/-- The gauge of the links at a sum of two real chart points. -/
theorem linkGauge_real_add_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (x u : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkGauge L Nc Nf (fun i ↦ (((x + u) i : ℝ) : ℂ)) ≤
      linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) + linkGauge L Nc Nf (fun i ↦ (u i : ℂ)) := by
  rw [ofReal_add_chart]
  exact linkGauge_add_le L Nc Nf _ _

/-- **THE RAY DEFECT OF THE RADIUS OF THE PATHS.** For a background whose mean over the pairs
    of the paths is at least `1`, `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and a chart point of the box of the
    radius `r` with `R (sqrt m r) ≤ radBall d`:
    `|ϱ (μ x) - ϱ x| ≤ (μ - 1) (2 sqrt (3 d) / R)`. -/
theorem abs_chartPathRadius_ray_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hbox : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ radBall L.repDim)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |chartPathRadius L Nc Nf V_bg ℓ (μ • x) - chartPathRadius L Nc Nf V_bg ℓ x| ≤
      (μ - 1) * (2 * Real.sqrt (3 * (L.repDim : ℝ)) / R) := by
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  exact abs_real_ray_le_of_gauge (w := chartPathRadius L Nc Nf V_bg ℓ)
    (W := radHol L Nc Nf V_bg ℓ) (N := linkGauge L Nc Nf)
    (r₀ := radBall L.repDim) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
    (fun y hy ↦ differentiableAt_radHol L Nc Nf V_bg ℓ hbg y hy)
    (fun y hy ↦ norm_radHol_le L Nc Nf V_bg ℓ hbg y hy)
    (fun x hx ↦ radHol_real L Nc Nf V_bg ℓ hbg x hx) hμ hμ₀ hR x
    ((mul_le_mul_of_nonneg_left hgx (by linarith)).trans hbox)

/-- **THE CHANGE OF THE RAY DEFECT OF THE RADIUS ALONG A LINE.** For `ρ ≥ 2`, a chart point of
    the box of the radius `r` and a step of the box of the radius `s` with
    `R (sqrt m r + ρ (sqrt m s)) ≤ radBall d`: the ray defect of the radius changes by at most
    `2 ((μ - 1) (2 sqrt (3 d) / R)) / ρ`. -/
theorem abs_chartPathRadius_ray_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {μ μ₀ R ρ r s : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hbox : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r +
        ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * s)) ≤ radBall L.repDim)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |(chartPathRadius L Nc Nf V_bg ℓ (μ • (x + u)) - chartPathRadius L Nc Nf V_bg ℓ (x + u)) -
        (chartPathRadius L Nc Nf V_bg ℓ (μ • x) - chartPathRadius L Nc Nf V_bg ℓ x)| ≤
      2 * ((μ - 1) * (2 * Real.sqrt (3 * (L.repDim : ℝ)) / R)) / ρ := by
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  have hgu := linkGauge_ofReal_le L Nc Nf hs0 u hu
  exact abs_real_ray_sub_le_of_gauge (w := chartPathRadius L Nc Nf V_bg ℓ)
    (W := radHol L Nc Nf V_bg ℓ) (N := linkGauge L Nc Nf)
    (r₀ := radBall L.repDim) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
    (linkGauge_add_le L Nc Nf)
    (fun y hy ↦ differentiableAt_radHol L Nc Nf V_bg ℓ hbg y hy)
    (fun y hy ↦ norm_radHol_le L Nc Nf V_bg ℓ hbg y hy)
    (fun x hx ↦ radHol_real L Nc Nf V_bg ℓ hbg x hx) hμ hμ₀ hR hρ x u
    ((mul_le_mul_of_nonneg_left
      (add_le_add hgx (mul_le_mul_of_nonneg_left hgu (by linarith))) (by linarith)).trans hbox)

end Lattice

/-! ## Section 5. The normaliser of one coarse link of SU(2) in the dial -/

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

theorem radBall_su2 : radBall su2d = 1 / 2016 := by
  have h2 : su2d = 2 := rfl
  rw [h2]
  unfold radBall
  norm_num

theorem sqrt_three_repDim_su2 : Real.sqrt (3 * ((su2d : ℕ) : ℝ)) = Real.sqrt 6 := by
  have h2 : su2d = 2 := rfl
  rw [h2]
  norm_num

theorem sqrt_six_le_three : Real.sqrt 6 ≤ 3 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num

variable (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  (V_bg : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc)

/-- At a real point of the gauge ball the radius of the paths of SU(2) lies in `[1 / 2, 3]`. -/
theorem su2_chartPathRadius_mem
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ)
    (p : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hp : linkGauge su2L Nc Nf (fun i ↦ (p i : ℂ)) ≤ radBall su2d) :
    chartPathRadius su2L Nc Nf V_bg ℓ p ∈ Set.Icc (1 / 2 : ℝ) 3 := by
  constructor
  · exact rangePathRadius_ge_half su2L _ ℓ
      (pathPairMean_chartField_ge su2L Nc Nf V_bg ℓ hbg p hp)
  · have h := norm_radHol_le su2L Nc Nf V_bg ℓ hbg _ hp
    rw [radHol_real su2L Nc Nf V_bg ℓ hbg p hp, Complex.norm_real, Real.norm_eq_abs,
      sqrt_three_repDim_su2] at h
    exact (le_abs_self _).trans (h.trans sqrt_six_le_three)

/-- The closed form of the normaliser of SU(2) at a real point of the gauge ball. -/
theorem su2_log_stapledLinkNorm_gaugeBall
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ)
    (p : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hp : linkGauge su2L Nc Nf (fun i ↦ (p i : ℂ)) ≤ radBall su2d) (a : ℝ) :
    Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) a
        (blockFibreGroupField su2L Nc Nf V_bg p) ℓ) =
      2 * (a * chartPathRadius su2L Nc Nf V_bg ℓ p) -
        SU2StapledNormalizer4D.peak (a * chartPathRadius su2L Nc Nf V_bg ℓ p) := by
  have h := (su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg p hp).1
  unfold chartPathRadius at h ⊢
  exact su2_log_stapledLinkNorm_range _ ℓ (by linarith) a

/-- The real points `x`, `μ x` and `0` of a box with `R (sqrt m r) ≤ 1 / 2016` lie in the
    gauge ball of SU(2). -/
theorem su2_gaugeBall_of_box {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R)
    (hr0 : 0 ≤ r)
    (hbox : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ 1 / 2016)
    (x : Fin (blockFibreDim su2L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) ≤ radBall su2d ∧
      linkGauge su2L Nc Nf (fun i ↦ (((μ • x) i : ℝ) : ℂ)) ≤ radBall su2d ∧
      linkGauge su2L Nc Nf
        (fun i ↦ (((0 : Fin (blockFibreDim su2L Nc Nf) → ℝ) i : ℝ) : ℂ)) ≤
        radBall su2d := by
  have hq0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr0
  have hgx := linkGauge_ofReal_le su2L Nc Nf hr0 x hx
  have hg := linkGauge_nonneg su2L Nc Nf (fun i ↦ (x i : ℂ))
  have hμ0 : 0 ≤ μ := by linarith
  have hR0 : 0 ≤ R := by linarith
  have t1 : linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) ≤
      R * linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) := le_mul_of_one_le_left hg (by linarith)
  have t2 : μ * linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) ≤
      R * linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hg
  have t3 : R * linkGauge su2L Nc Nf (fun i ↦ (x i : ℂ)) ≤
      R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) := mul_le_mul_of_nonneg_left hgx hR0
  refine ⟨?_, ?_, ?_⟩
  · rw [radBall_su2]
    linarith
  · rw [radBall_su2, linkGauge_real_smul su2L Nc Nf hμ0]
    linarith
  · rw [ofReal_zero_chart, gauge_zero (linkGauge_smul su2L Nc Nf)]
    exact (radBall_pos su2IsCompactConnectedSimpleLieGroup.hrepDim).le

/-- **THE NORMALISER OF ONE COARSE LINK OF SU(2) IN THE DIAL.** For a background whose mean
    over the pairs of the paths is at least `1`, `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R`, a chart point of the
    box of the radius `r` with `R (sqrt m r) ≤ 1 / 2016` and a sharpness `a > 0`: the logarithm
    of the normaliser at the sharpness `a` and the chart point `μ x`, less the one at the
    sharpness `μ ^ 2 a` and the chart point `x`, less the same at the centre of the chart, is
    `2 a (ϱ (μ x) - μ ^ 2 ϱ x + (μ ^ 2 - 1) ϱ 0) - 3 / 2 (log ϱ (μ x) - log ϱ x)` less `a⁻¹`
    times the centred dial of the part of `peak`. -/
theorem su2_dial_log_stapledLinkNorm_chartField
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ)
    {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hbox : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ 1 / 2016)
    (x : Fin (blockFibreDim su2L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) {a : ℝ} (ha : 0 < a) :
    Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) a
          (blockFibreGroupField su2L Nc Nf V_bg (μ • x)) ℓ) -
        Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) (μ ^ 2 * a)
          (blockFibreGroupField su2L Nc Nf V_bg x) ℓ) -
        (Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) a
            (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ) -
          Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) (μ ^ 2 * a)
            (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ)) =
      2 * a * (chartPathRadius su2L Nc Nf V_bg ℓ (μ • x) -
          μ ^ 2 * chartPathRadius su2L Nc Nf V_bg ℓ x +
          (μ ^ 2 - 1) * chartPathRadius su2L Nc Nf V_bg ℓ 0) -
        3 / 2 * (Real.log (chartPathRadius su2L Nc Nf V_bg ℓ (μ • x)) -
          Real.log (chartPathRadius su2L Nc Nf V_bg ℓ x)) -
        a⁻¹ * (peakDial a μ (chartPathRadius su2L Nc Nf V_bg ℓ (μ • x))
            (chartPathRadius su2L Nc Nf V_bg ℓ x) -
          peakDial a μ (chartPathRadius su2L Nc Nf V_bg ℓ 0)
            (chartPathRadius su2L Nc Nf V_bg ℓ 0)) := by
  have hg := su2_gaugeBall_of_box Nc Nf hμ hμ₀ hR hr0 hbox x hx
  have hgx := hg.1
  have hgμ := hg.2.1
  have hg0 := hg.2.2
  have hμp : 0 < μ := by linarith
  have ha2 : 0 < μ ^ 2 * a := by positivity
  have mμ := su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg (μ • x) hgμ
  have mx := su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg x hgx
  have m0 := su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg 0 hg0
  have N1 := su2_log_stapledLinkNorm_gaugeBall Nc Nf V_bg ℓ hbg (μ • x) hgμ a
  have N2 := su2_log_stapledLinkNorm_gaugeBall Nc Nf V_bg ℓ hbg x hgx (μ ^ 2 * a)
  have N3 := su2_log_stapledLinkNorm_gaugeBall Nc Nf V_bg ℓ hbg 0 hg0 a
  have N4 := su2_log_stapledLinkNorm_gaugeBall Nc Nf V_bg ℓ hbg 0 hg0 (μ ^ 2 * a)
  have E1 := peak_mul_eq ha mμ.1
  have E2 := peak_mul_eq ha2 mx.1
  have E3 := peak_mul_eq ha m0.1
  have E4 := peak_mul_eq ha2 m0.1
  unfold peakDial
  exact dial_identity_of_closedForms N1 N2 N3 N4 E1 E2 E3 E4

/-- **THE SAME WITH THE DILATION DEFECT OF THE RADIUS.** The first term is `2 a` times the
    dilation defect `realDefect` of the radius less its term of the first degree
    `μ (μ - 1) Re (radHol' 0 x)`. -/
theorem su2_dial_log_stapledLinkNorm_chartField_realDefect
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ)
    {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hbox : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ 1 / 2016)
    (x : Fin (blockFibreDim su2L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) {a : ℝ} (ha : 0 < a) :
    Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) a
          (blockFibreGroupField su2L Nc Nf V_bg (μ • x)) ℓ) -
        Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) (μ ^ 2 * a)
          (blockFibreGroupField su2L Nc Nf V_bg x) ℓ) -
        (Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) a
            (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ) -
          Real.log (stapledLinkNorm (carrierRange su2L) (matrixPlaq su2L) (μ ^ 2 * a)
            (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ)) =
      2 * a * (realDefect (radHol su2L Nc Nf V_bg ℓ) (chartPathRadius su2L Nc Nf V_bg ℓ) μ x -
          μ * (μ - 1) * (fderiv ℂ (radHol su2L Nc Nf V_bg ℓ) 0 (fun i ↦ (x i : ℂ))).re) -
        3 / 2 * (Real.log (chartPathRadius su2L Nc Nf V_bg ℓ (μ • x)) -
          Real.log (chartPathRadius su2L Nc Nf V_bg ℓ x)) -
        a⁻¹ * (peakDial a μ (chartPathRadius su2L Nc Nf V_bg ℓ (μ • x))
            (chartPathRadius su2L Nc Nf V_bg ℓ x) -
          peakDial a μ (chartPathRadius su2L Nc Nf V_bg ℓ 0)
            (chartPathRadius su2L Nc Nf V_bg ℓ 0)) := by
  rw [su2_dial_log_stapledLinkNorm_chartField Nc Nf V_bg ℓ hbg hμ hμ₀ hR hr0 hbox x hx ha]
  unfold realDefect
  ring

/-- **THE SUPREMUM OF THE CENTRED DIAL OF THE PART OF `peak`.** For `a ≥ 1` on the box of the
    radius `r` with `R (sqrt m r) ≤ 1 / 2016`: the dial of the part of `peak` at the chart
    point less its value at the centre of the chart is at most
    `(μ - 1) (2 sqrt 6 / R) (3 peakLip + 2 peakMix + 2 peakMix (2 sqrt 6 / R))`. -/
theorem abs_su2_peakDial_centred_le
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ)
    {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hbox : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ 1 / 2016)
    (x : Fin (blockFibreDim su2L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) {a : ℝ} (ha : 1 ≤ a) :
    |peakDial a μ (chartPathRadius su2L Nc Nf V_bg ℓ (μ • x))
          (chartPathRadius su2L Nc Nf V_bg ℓ x) -
        peakDial a μ (chartPathRadius su2L Nc Nf V_bg ℓ 0)
          (chartPathRadius su2L Nc Nf V_bg ℓ 0)| ≤
      (μ - 1) * (2 * Real.sqrt 6 / R) *
        (3 * peakLip + 2 * peakMix + 2 * peakMix * (2 * Real.sqrt 6 / R)) := by
  obtain ⟨hgx, hgμ, hg0⟩ := su2_gaugeBall_of_box Nc Nf hμ hμ₀ hR hr0 hbox x hx
  have mμ := su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg (μ • x) hgμ
  have mx := su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg x hgx
  have m0 := su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg 0 hg0
  have hR2 : (2 : ℝ) ≤ R := by linarith
  have hbox1 : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBall su2d := by
    rw [radBall_su2]
    exact hbox
  have hray := abs_chartPathRadius_ray_le su2L Nc Nf V_bg ℓ hbg hμ hμ₀ hR hr0 hbox1 x hx
  have hbox0 : Real.sqrt (blockFibreLieDim su2L : ℝ) * 0 +
      R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBall su2d := by
    rw [mul_zero, zero_add]
    exact hbox1
  have hfirst := abs_chartPathRadius_sub_le su2L Nc Nf V_bg ℓ hbg (r := 0) (s := r) hR2
    le_rfl hr0 hbox0 0 x (fun j ↦ by simp) hx
  rw [zero_add] at hfirst
  rw [sqrt_three_repDim_su2] at hray hfirst
  have hδ0 : 0 ≤ (μ - 1) * (2 * Real.sqrt 6 / R) :=
    mul_nonneg (by linarith) (by positivity)
  generalize chartPathRadius su2L Nc Nf V_bg ℓ (μ • x) = p at mμ hray ⊢
  generalize chartPathRadius su2L Nc Nf V_bg ℓ x = q at mx hray hfirst ⊢
  generalize chartPathRadius su2L Nc Nf V_bg ℓ 0 = c at m0 hfirst ⊢
  have he : |p - c - q + c| ≤ (μ - 1) * (2 * Real.sqrt 6 / R) := by
    have e : p - c - q + c = p - q := by ring
    rw [e]
    exact hray
  have h24 : |c - c| ≤ (μ - 1) * (2 * Real.sqrt 6 / R) := by
    rw [sub_self, abs_zero]
    exact hδ0
  have key := abs_peakDial_sub_le ha hμ mμ m0 mx m0 hray h24 hfirst he
  calc |peakDial a μ p q - peakDial a μ c c|
      ≤ peakLip * ((μ - 1) * (2 * Real.sqrt 6 / R)) +
          2 * peakMix * ((μ - 1) * (2 * Real.sqrt 6 / R) * (2 * Real.sqrt 6 / R)) +
          2 * (peakLip + peakMix) * ((μ - 1) * (2 * Real.sqrt 6 / R)) := key
    _ = (μ - 1) * (2 * Real.sqrt 6 / R) *
          (3 * peakLip + 2 * peakMix + 2 * peakMix * (2 * Real.sqrt 6 / R)) := by ring

/-- **THE CHANGE OF THE DIAL OF THE PART OF `peak` ALONG A LINE.** For `a ≥ 1`, `ρ ≥ 2`, a
    chart point of the box of the radius `r` and a step of the box of the radius `s` with
    `R (sqrt m r + ρ (sqrt m s)) ≤ 1 / 2016`: the dial of the part of `peak` changes by at most
    `(μ - 1) (2 sqrt 6 / ρ) (2 peakLip / R + 2 peakMix (2 sqrt 6 / R) + 2 (peakLip + peakMix))`. -/
theorem abs_su2_peakDial_sub_le
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V_bg 0) ℓ)
    {μ μ₀ R ρ r s : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hbox : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r +
        ρ * (Real.sqrt (blockFibreLieDim su2L : ℝ) * s)) ≤ 1 / 2016)
    (x u : Fin (blockFibreDim su2L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s)
    {a : ℝ} (ha : 1 ≤ a) :
    |peakDial a μ (chartPathRadius su2L Nc Nf V_bg ℓ (μ • (x + u)))
          (chartPathRadius su2L Nc Nf V_bg ℓ (x + u)) -
        peakDial a μ (chartPathRadius su2L Nc Nf V_bg ℓ (μ • x))
          (chartPathRadius su2L Nc Nf V_bg ℓ x)| ≤
      (μ - 1) * (2 * Real.sqrt 6 / ρ) *
        (2 * peakLip / R + 2 * peakMix * (2 * Real.sqrt 6 / R) + 2 * (peakLip + peakMix)) := by
  have hq0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr0
  have ht0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * s :=
    mul_nonneg (Real.sqrt_nonneg _) hs0
  have hR4 : (4 : ℝ) ≤ R := by linarith
  have hρt : Real.sqrt (blockFibreLieDim su2L : ℝ) * s ≤
      ρ * (Real.sqrt (blockFibreLieDim su2L : ℝ) * s) := le_mul_of_one_le_left ht0 (by linarith)
  have hS0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r +
      ρ * (Real.sqrt (blockFibreLieDim su2L : ℝ) * s) := by linarith
  have hS : Real.sqrt (blockFibreLieDim su2L : ℝ) * r +
      ρ * (Real.sqrt (blockFibreLieDim su2L : ℝ) * s) ≤
      R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r +
        ρ * (Real.sqrt (blockFibreLieDim su2L : ℝ) * s)) :=
    le_mul_of_one_le_left hS0 (by linarith)
  -- the box of the sum
  have hxu : ∀ j, |(x + u) j| ≤ r + s := fun j ↦ by
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hx j) (hu j))
  have hrs0 : 0 ≤ r + s := by linarith
  have hsum : Real.sqrt (blockFibreLieDim su2L : ℝ) * (r + s) ≤
      Real.sqrt (blockFibreLieDim su2L : ℝ) * r +
        ρ * (Real.sqrt (blockFibreLieDim su2L : ℝ) * s) := by
    rw [mul_add]
    linarith
  have hboxx : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ 1 / 2016 :=
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans hbox
  have hboxxu : R * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (r + s)) ≤ 1 / 2016 :=
    (mul_le_mul_of_nonneg_left hsum (by linarith)).trans hbox
  obtain ⟨hgx, hgμ, -⟩ := su2_gaugeBall_of_box Nc Nf hμ hμ₀ hR hr0 hboxx x hx
  obtain ⟨hgxu, hgμxu, -⟩ := su2_gaugeBall_of_box Nc Nf hμ hμ₀ hR hrs0 hboxxu (x + u) hxu
  have m1 := su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg (μ • (x + u)) hgμxu
  have m2 := su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg (μ • x) hgμ
  have m3 := su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg (x + u) hgxu
  have m4 := su2_chartPathRadius_mem Nc Nf V_bg ℓ hbg x hgx
  -- the differences of the radius
  have hray1 := abs_chartPathRadius_ray_le su2L Nc Nf V_bg ℓ hbg hμ hμ₀ hR hrs0
    (by rw [radBall_su2]; exact hboxxu) (x + u) hxu
  have hray2 := abs_chartPathRadius_ray_le su2L Nc Nf V_bg ℓ hbg hμ hμ₀ hR hr0
    (by rw [radBall_su2]; exact hboxx) x hx
  have hfirst := abs_chartPathRadius_sub_le su2L Nc Nf V_bg ℓ hbg hρ hr0 hs0
    (by rw [radBall_su2]; exact hS.trans hbox) x u hx hu
  have hline := abs_chartPathRadius_ray_sub_le su2L Nc Nf V_bg ℓ hbg hμ hμ₀ hR hρ hr0 hs0
    (by rw [radBall_su2]; exact hbox) x u hx hu
  rw [sqrt_three_repDim_su2] at hray1 hray2 hfirst hline
  generalize chartPathRadius su2L Nc Nf V_bg ℓ (μ • (x + u)) = p₁ at m1 hray1 hline ⊢
  generalize chartPathRadius su2L Nc Nf V_bg ℓ (μ • x) = p₂ at m2 hray2 hline ⊢
  generalize chartPathRadius su2L Nc Nf V_bg ℓ (x + u) = p₃ at m3 hray1 hfirst hline ⊢
  generalize chartPathRadius su2L Nc Nf V_bg ℓ x = p₄ at m4 hray2 hfirst hline ⊢
  have he : |p₁ - p₂ - p₃ + p₄| ≤ 2 * ((μ - 1) * (2 * Real.sqrt 6 / R)) / ρ := by
    have e : p₁ - p₂ - p₃ + p₄ = p₁ - p₃ - (p₂ - p₄) := by ring
    rw [e]
    exact hline
  have key := abs_peakDial_sub_le ha hμ m1 m2 m3 m4 hray1 hray2 hfirst he
  calc |peakDial a μ p₁ p₃ - peakDial a μ p₂ p₄|
      ≤ peakLip * (2 * ((μ - 1) * (2 * Real.sqrt 6 / R)) / ρ) +
          2 * peakMix * ((μ - 1) * (2 * Real.sqrt 6 / R) * (2 * Real.sqrt 6 / ρ)) +
          2 * (peakLip + peakMix) * ((μ - 1) * (2 * Real.sqrt 6 / ρ)) := key
    _ = (μ - 1) * (2 * Real.sqrt 6 / ρ) *
          (2 * peakLip / R + 2 * peakMix * (2 * Real.sqrt 6 / R) +
            2 * (peakLip + peakMix)) := by ring

end SU2

end

end Aperanton.NormaliserOfSU2InTheDial4D
