/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NormaliserOfSU2AtTheChartFieldInClosedFormAndThePairsOfThePathsAsTracesOfWords4D

/-!
# The radius of the paths of a coarse link as a term on a gauge ball of the complexified chart

Namespace `Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D`.

## What it binds
The mean over the pairs of the paths of a coarse link `pathPairMean`, its extension
`pairMeanHol` to the complexified chart, the gauge of the links `linkGauge`, the radius
`rangePathRadius` of a field of the matrix range and the first and second differences on a
gauge ball (root 2109); the dilation defect `chartDefect` and the ray defect `rayDefect` of a
term on a gauge ball (roots 2078, 2106); the function `peak` of the normaliser of SU(2) with
`peak_difference` (root 1520); the normaliser `stapledLinkNorm` of the kernel of a block step
with its closed form `su2_log_stapledLinkNorm_range` (root 2109); the chart field
`blockFibreGroupField` of a block step.

## What it proves
* `exp_half_log`, `abs_log_le_add_inv`: two rules of the real line.
* `abs_peak_le`: THE SIZE OF `peak`. For `t ≥ 1`:
  `|peak t| ≤ |peak 1| + 11 / 32 + 3 / 2 log t`.
* `abs_peak_sub_le`, `abs_closedForm_centred_le`: THE DIFFERENCE OF `peak` AT TWO POINTS. For
  `s, t ≥ 1`: `|peak t - peak s| ≤ 3 / 2 |log t - log s| + 11 / 32`; and for a sharpness
  `a ≥ 2` and two radii `p, q ≥ 1 / 2` the closed forms `A = 2 (a p) - peak (a p)`,
  `B = 2 (a q) - peak (a q)` obey `|A - B - 2 a (p - q)| ≤ 3 / 2 c + 11 / 32` for
  `|log p - log q| ≤ c`.
* `abs_real_sub_le_of_gauge`, `abs_real_secondDiff_le_of_gauge`, `realDefect`,
  `realDefect_eq_re_chartDefect`, `abs_realDefect_le_of_gauge`,
  `abs_realDefect_sub_le_of_gauge`, `abs_real_ray_le_of_gauge`,
  `abs_real_ray_sub_le_of_gauge`: A TERM WITH REAL VALUES AT THE REAL POINTS. For a term `W` of
  a complexified chart, differentiable and at most `M` where a gauge `N` is at most `r₀`, with
  the real value `w x` at every real point of that gauge ball: the first difference of `w` is
  at most `2 M / ρ`, the second `4 M / (ρ₁ ρ₂)`, the dilation defect `realDefect` (with the
  linear part of `W` at the centre) `(μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`, the ray defect
  `w (μ x) - w x` at most `(μ - 1) (2 M / R)`, and both defects change along a line by at
  most `2 / ρ` times their bounds.
* `radBall`, `radBall_pos`, `radBall_le`: the radius `1 / (1008 d)` of the gauge ball.
* `pairMeanHol_zero`, `norm_pairMeanHol_sub_centre_le`: on the gauge ball of the radius
  `radBall d` the mean over the pairs of the paths is within `1 / 2` of its value at the
  centre of the chart.
* `radSqHol`, `radSqHol_ofReal`, `radSqHol_bounds`: half the mean over the pairs, the square of
  the radius; for a background whose mean over the pairs is at least `1` its real part is at
  least `1 / 4` and its norm at most `3 d` on the gauge ball.
* `logRadHol`, `radHol`, `differentiableAt_logRadHol`, `differentiableAt_radHol`,
  `norm_radHol_le`, `norm_logRadHol_le`: THE RADIUS AND ITS LOGARITHM AS TERMS. The functions
  `exp (log (radSqHol) / 2)` and `log (radSqHol) / 2` are differentiable at the points of the
  gauge ball and at most `sqrt (3 d)` and `(3 d + 8) / 2` there.
* `chartPathRadius`, `pathPairMean_chartField_ge`, `logRadHol_real`, `radHol_real`: at a real
  point of the gauge ball the values of the two terms are the radius of the paths of the
  chart field and its logarithm.
* `abs_chartPathRadius_sub_le`, `abs_chartPathRadius_secondDiff_le`,
  `abs_logChartPathRadius_sub_le`, `abs_logChartPathRadius_secondDiff_le`: THE FIRST AND THE
  SECOND DIFFERENCES OF THE RADIUS AND OF ITS LOGARITHM ON THE BOX, with the bounds
  `2 M / ρ` and `4 M / (ρ₁ ρ₂)`.
* `abs_chartPathRadius_dilationDefect_le`, `abs_chartPathRadius_dilationDefect_sub_le`: THE
  DILATION DEFECT OF THE RADIUS, the term that enters the normaliser with the dial, and its
  change along a line.
* `abs_logChartPathRadius_ray_le`, `abs_logChartPathRadius_ray_sub_le`: THE RAY DEFECT OF THE
  LOGARITHM OF THE RADIUS, the term that enters the normaliser with no dial, and its change
  along a line.
* `su2_centred_log_stapledLinkNorm_chartField`: THE CENTRED NORMALISER OF SU(2) AT THE CHART
  FIELD. For a background whose mean over the pairs of the paths is at least `1`, `ρ ≥ 2`, a
  chart point of the box of the radius `r` with `ρ (sqrt m r) ≤ 1 / 2016` and a sharpness
  `a ≥ 2`: the logarithm of the normaliser at the chart point less its value at the centre of
  the chart is `2 a (ϱ x - ϱ 0)` up to `21 / ρ + 11 / 32`. The bound holds no sharpness.

## Its place
For SU(2) the logarithm of the normaliser of the kernel at the chart field is
`2 (a ϱ) - peak (a ϱ)`, `ϱ` the radius of the paths of the coarse link (root 2109), and
`peak t` is `3 / 2 log t` up to a bounded function (root 1520). The radius enters with the
dial and its logarithm with none. This module holds both as terms of the complexified chart
on one gauge ball, with constants that hold the dimension of the carrier alone, and reads the
bounds of root 2106 at the real points. In the difference of the normaliser at a chart point
and at the centre of the chart the logarithm of the dial leaves, and what stays is the dial
times a function of the point up to a bound with no dial. It works towards the one hypothesis
of `puncturedChart_classical_minimiser_displacement_of_centred` (root 2110) between a centred
chart potential and its part linear in the coupling, and the hypotheses `hsup` and `hchart`
of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066) for the normaliser term.

## Domain of the theorems
The rules of section 1 hold on the real line; those of section 2 on every complexified chart
`Fin D → ℂ` and every gauge; the statements of sections 3 and 4 for every compact connected
simple Lie group in its carrier,
every pair of lattices of a block step, every background whose mean over the pairs of the
paths of the coarse link is at least `1`, and every coarse link; the centred normaliser of
section 5 for SU(2).

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D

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

noncomputable section

/-! ## Section 1. Three rules of the real line -/

/-- The exponential of half the logarithm is the root. -/
theorem exp_half_log {t : ℝ} (ht : 0 < t) : Real.exp (1 / 2 * Real.log t) = Real.sqrt t := by
  have ha : Real.exp (1 / 2 * Real.log t) ^ 2 = t := by
    rw [sq, ← Real.exp_add]
    have e : 1 / 2 * Real.log t + 1 / 2 * Real.log t = Real.log t := by ring
    rw [e, Real.exp_log ht]
  calc Real.exp (1 / 2 * Real.log t)
      = Real.sqrt (Real.exp (1 / 2 * Real.log t) ^ 2) :=
        (Real.sqrt_sq (Real.exp_pos _).le).symm
    _ = Real.sqrt t := by rw [ha]

/-- The logarithm of a positive number is at most the number plus its inverse, in size. -/
theorem abs_log_le_add_inv {t : ℝ} (ht : 0 < t) : |Real.log t| ≤ t + t⁻¹ := by
  have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht
  have h2 : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h2
  have h3 : 0 < t⁻¹ := inv_pos.mpr ht
  rw [abs_le]
  constructor <;> linarith

/-- **THE SIZE OF `peak`.** For `t ≥ 1`: `|peak t| ≤ |peak 1| + 11 / 32 + 3 / 2 log t`. -/
theorem abs_peak_le {t : ℝ} (ht : 1 ≤ t) :
    |SU2StapledNormalizer4D.peak t| ≤
      |SU2StapledNormalizer4D.peak 1| + 11 / 32 + 3 / 2 * Real.log t := by
  have h := SU2StapledNormalizer4D.peak_difference (s := 1) (t := t) le_rfl ht
  simp only [Real.log_one, sub_zero, mul_one, one_pow] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 : 0 < 3 / (16 * t) := by positivity
  have h2 : 3 / (16 * t) ≤ 3 / 16 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h3 : 0 ≤ 5 / (32 * t ^ 2) := by positivity
  obtain ⟨h7, h6⟩ := abs_le.mp (le_refl |SU2StapledNormalizer4D.peak 1|)
  rw [abs_le]
  constructor <;> linarith

/-- **THE DIFFERENCE OF `peak` AT TWO POINTS.** For `s, t ≥ 1`:
    `|peak t - peak s| ≤ 3 / 2 |log t - log s| + 11 / 32`. -/
theorem abs_peak_sub_le {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    |SU2StapledNormalizer4D.peak t - SU2StapledNormalizer4D.peak s| ≤
      3 / 2 * |Real.log t - Real.log s| + 11 / 32 := by
  have key : ∀ {p q : ℝ}, 1 ≤ p → p ≤ q →
      |SU2StapledNormalizer4D.peak q - SU2StapledNormalizer4D.peak p| ≤
        3 / 2 * |Real.log q - Real.log p| + 11 / 32 := by
    intro p q hp hpq
    have h := SU2StapledNormalizer4D.peak_difference hp hpq
    obtain ⟨hl, hu⟩ := abs_le.mp h
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have hlog : 0 ≤ Real.log q - Real.log p := sub_nonneg.mpr (Real.log_le_log hp0 hpq)
    rw [abs_of_nonneg hlog]
    have h1 : 0 < 3 / (16 * q) := by positivity
    have h2 : 3 / (16 * q) ≤ 3 / (16 * p) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h3 : 3 / (16 * p) ≤ 3 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h4 : 0 ≤ 5 / (32 * q ^ 2) := by positivity
    have h5 : 5 / (32 * p ^ 2) ≤ 5 / 32 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by nlinarith [mul_self_nonneg (p - 1)])
    rw [abs_le]
    constructor <;> linarith
  rcases le_total s t with hst | hts
  · exact key hs hst
  · have h := key ht hts
    rw [abs_sub_comm, abs_sub_comm (Real.log t)]
    exact h

/-- **THE CENTRED CLOSED FORM.** For a sharpness `a ≥ 2`, two radii `p, q ≥ 1 / 2` and
    `A = 2 (a p) - peak (a p)`, `B = 2 (a q) - peak (a q)`:
    `|A - B - 2 a (p - q)| ≤ 3 / 2 c + 11 / 32` for `|log p - log q| ≤ c`. -/
theorem abs_closedForm_centred_le {a p q A B c : ℝ} (ha : 2 ≤ a) (hp : 1 / 2 ≤ p)
    (hq : 1 / 2 ≤ q) (hA : A = 2 * (a * p) - SU2StapledNormalizer4D.peak (a * p))
    (hB : B = 2 * (a * q) - SU2StapledNormalizer4D.peak (a * q))
    (hlog : |Real.log p - Real.log q| ≤ c) :
    |A - B - 2 * a * (p - q)| ≤ 3 / 2 * c + 11 / 32 := by
  have ha0 : 0 < a := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h1 : 1 ≤ a * p := by nlinarith
  have h2 : 1 ≤ a * q := by nlinarith
  have hpk := abs_peak_sub_le h2 h1
  have hl : Real.log (a * p) - Real.log (a * q) = Real.log p - Real.log q := by
    rw [Real.log_mul ha0.ne' hp0.ne', Real.log_mul ha0.ne' hq0.ne']
    ring
  rw [hl] at hpk
  have e : A - B - 2 * a * (p - q) =
      -(SU2StapledNormalizer4D.peak (a * p) - SU2StapledNormalizer4D.peak (a * q)) := by
    rw [hA, hB]
    ring
  rw [e, abs_neg]
  linarith

/-! ## Section 2. A term of the complexified chart with real values at the real points -/

section RealPoints

variable {D : ℕ}

/-- **THE FIRST DIFFERENCE AT REAL POINTS.** For a term `W` differentiable and at most `M`
    where the gauge `N` is at most `r₀`, with the real value `w x` at every real point of the
    gauge ball: `|w (x + u) - w x| ≤ 2 M / ρ` for `N x + ρ N u ≤ r₀`, `ρ ≥ 2`. -/
theorem abs_real_sub_le_of_gauge {W : (Fin D → ℂ) → ℂ} {w : (Fin D → ℝ) → ℝ}
    {N : (Fin D → ℂ) → ℝ} (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    {r₀ M : ℝ} (hW : ∀ y : Fin D → ℂ, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₀ → ‖W y‖ ≤ M)
    (hreal : ∀ x : Fin D → ℝ, N (fun i ↦ (x i : ℂ)) ≤ r₀ →
      W (fun i ↦ (x i : ℂ)) = ((w x : ℝ) : ℂ))
    {ρ : ℝ} (hρ : 2 ≤ ρ) (x u : Fin D → ℝ)
    (hxu : N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ)) ≤ r₀) :
    |w (x + u) - w x| ≤ 2 * M / ρ := by
  have hNx := hN0 (fun i ↦ (x i : ℂ))
  have hNu := hN0 (fun i ↦ (u i : ℂ))
  have hρu : N (fun i ↦ (u i : ℂ)) ≤ ρ * N (fun i ↦ (u i : ℂ)) :=
    le_mul_of_one_le_left hNu (by linarith)
  have hx : N (fun i ↦ (x i : ℂ)) ≤ r₀ := by linarith
  have hxu' : N (fun i ↦ (((x + u) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_add_chart x u]
    have h := hNadd (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ))
    linarith
  have key := norm_sub_le_of_gauge hN hN0 hNadd hW hM hρ (fun i ↦ (x i : ℂ))
    (fun i ↦ (u i : ℂ)) hxu
  rw [← ofReal_add_chart x u, hreal (x + u) hxu', hreal x hx, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at key
  exact key

/-- **THE SECOND DIFFERENCE AT REAL POINTS.** With the hypotheses of the first difference:
    `|w (x + u + v) - w (x + u) - w (x + v) + w x| ≤ 4 M / (ρ₁ ρ₂)` for
    `N x + ρ₁ N u + ρ₂ N v ≤ r₀`, `ρ₁, ρ₂ ≥ 2`. -/
theorem abs_real_secondDiff_le_of_gauge {W : (Fin D → ℂ) → ℂ} {w : (Fin D → ℝ) → ℝ}
    {N : (Fin D → ℂ) → ℝ} (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    {r₀ M : ℝ} (hW : ∀ y : Fin D → ℂ, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₀ → ‖W y‖ ≤ M)
    (hreal : ∀ x : Fin D → ℝ, N (fun i ↦ (x i : ℂ)) ≤ r₀ →
      W (fun i ↦ (x i : ℂ)) = ((w x : ℝ) : ℂ))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 2 ≤ ρ₁) (hρ₂ : 2 ≤ ρ₂) (x u v : Fin D → ℝ)
    (hxuv : N (fun i ↦ (x i : ℂ)) + ρ₁ * N (fun i ↦ (u i : ℂ)) +
      ρ₂ * N (fun i ↦ (v i : ℂ)) ≤ r₀) :
    |w (x + u + v) - w (x + u) - w (x + v) + w x| ≤ 4 * M / (ρ₁ * ρ₂) := by
  have hNx := hN0 (fun i ↦ (x i : ℂ))
  have hNu := hN0 (fun i ↦ (u i : ℂ))
  have hNv := hN0 (fun i ↦ (v i : ℂ))
  have hρu : N (fun i ↦ (u i : ℂ)) ≤ ρ₁ * N (fun i ↦ (u i : ℂ)) :=
    le_mul_of_one_le_left hNu (by linarith)
  have hρv : N (fun i ↦ (v i : ℂ)) ≤ ρ₂ * N (fun i ↦ (v i : ℂ)) :=
    le_mul_of_one_le_left hNv (by linarith)
  have hx : N (fun i ↦ (x i : ℂ)) ≤ r₀ := by linarith
  have hxu : N (fun i ↦ (((x + u) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_add_chart x u]
    have h := hNadd (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ))
    linarith
  have hxv : N (fun i ↦ (((x + v) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_add_chart x v]
    have h := hNadd (fun i ↦ (x i : ℂ)) (fun i ↦ (v i : ℂ))
    linarith
  have hxuv' : N (fun i ↦ (((x + u + v) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_add_chart (x + u) v, ofReal_add_chart x u]
    have h := hNadd ((fun i ↦ (x i : ℂ)) + fun i ↦ (u i : ℂ)) (fun i ↦ (v i : ℂ))
    have h' := hNadd (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ))
    linarith
  have key := norm_secondDiff_le_of_gauge hN hN0 hNadd hW hM hρ₁ hρ₂ (fun i ↦ (x i : ℂ))
    (fun i ↦ (u i : ℂ)) (fun i ↦ (v i : ℂ)) hxuv
  rw [← ofReal_add_chart x u, ← ofReal_add_chart (x + u) v, ← ofReal_add_chart x v,
    hreal (x + u + v) hxuv', hreal (x + u) hxu, hreal (x + v) hxv, hreal x hx,
    ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs] at key
  exact key

/-- The dilation defect of the real values of a term, with the linear part of the term at the
    centre of the chart. -/
def realDefect (W : (Fin D → ℂ) → ℂ) (w : (Fin D → ℝ) → ℝ) (μ : ℝ) (x : Fin D → ℝ) : ℝ :=
  w (μ • x) - μ ^ 2 * w x + (μ ^ 2 - 1) * w 0 +
    μ * (μ - 1) * (fderiv ℂ W 0 (fun i ↦ (x i : ℂ))).re

/-- The dilation defect of the real values is the real part of the dilation defect of the
    term at the complexified point. -/
theorem realDefect_eq_re_chartDefect {W : (Fin D → ℂ) → ℂ} {w : (Fin D → ℝ) → ℝ}
    {N : (Fin D → ℂ) → ℝ} {r₀ : ℝ}
    (hreal : ∀ x : Fin D → ℝ, N (fun i ↦ (x i : ℂ)) ≤ r₀ →
      W (fun i ↦ (x i : ℂ)) = ((w x : ℝ) : ℂ))
    (μ : ℝ) (x : Fin D → ℝ) (hμx : N (fun i ↦ (((μ • x) i : ℝ) : ℂ)) ≤ r₀)
    (hx : N (fun i ↦ (x i : ℂ)) ≤ r₀) (h0 : N (fun i ↦ (((0 : Fin D → ℝ) i : ℝ) : ℂ)) ≤ r₀) :
    realDefect W w μ x = (chartDefect W μ (fun i ↦ (x i : ℂ))).re := by
  have w1 := hreal (μ • x) hμx
  have w2 := hreal x hx
  have w3 := hreal 0 h0
  rw [ofReal_smul_chart] at w1
  rw [ofReal_zero_chart] at w3
  have e1 : ((μ : ℂ) ^ 2 * ((w x : ℝ) : ℂ)).re = μ ^ 2 * w x := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
  have e2 : (((μ : ℂ) ^ 2 - 1) * ((w 0 : ℝ) : ℂ)).re = (μ ^ 2 - 1) * w 0 := by
    have e : (μ : ℂ) ^ 2 - 1 = ((μ ^ 2 - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul, Complex.ofReal_re]
  have e3 : ((μ : ℂ) * ((μ : ℂ) - 1) * fderiv ℂ W 0 (fun i ↦ (x i : ℂ))).re =
      μ * (μ - 1) * (fderiv ℂ W 0 (fun i ↦ (x i : ℂ))).re := by
    have e : (μ : ℂ) * ((μ : ℂ) - 1) = ((μ * (μ - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
  unfold realDefect chartDefect
  rw [w1, w2, w3, Complex.add_re, Complex.add_re, Complex.sub_re, e1, e2, e3,
    Complex.ofReal_re]

/-- **THE DILATION DEFECT AT REAL POINTS.** For `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and `R N x ≤ r₀`:
    `|realDefect W w μ x| ≤ (μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`. -/
theorem abs_realDefect_le_of_gauge {W : (Fin D → ℂ) → ℂ} {w : (Fin D → ℝ) → ℝ}
    {N : (Fin D → ℂ) → ℝ} (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) {r₀ M : ℝ}
    (hW : ∀ y : Fin D → ℂ, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₀ → ‖W y‖ ≤ M)
    (hreal : ∀ x : Fin D → ℝ, N (fun i ↦ (x i : ℂ)) ≤ r₀ →
      W (fun i ↦ (x i : ℂ)) = ((w x : ℝ) : ℂ))
    {μ μ₀ R : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (x : Fin D → ℝ)
    (hx : R * N (fun i ↦ (x i : ℂ)) ≤ r₀) :
    |realDefect W w μ x| ≤ (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) := by
  have hNx := hN0 (fun i ↦ (x i : ℂ))
  have hR0 : 0 ≤ R := by linarith
  have hr₀ : 0 ≤ r₀ := (mul_nonneg hR0 hNx).trans hx
  have h1 : N (fun i ↦ (x i : ℂ)) ≤ r₀ :=
    (le_mul_of_one_le_left hNx (by linarith)).trans hx
  have hμx : N (fun i ↦ (((μ • x) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_smul_chart, hN, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ μ)]
    exact (mul_le_mul_of_nonneg_right (by linarith) hNx).trans hx
  have h0 : N (fun i ↦ (((0 : Fin D → ℝ) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_zero_chart, gauge_zero hN]
    exact hr₀
  rw [realDefect_eq_re_chartDefect hreal μ x hμx h1 h0]
  exact (Complex.abs_re_le_norm _).trans
    (norm_chartDefect_le_of_gauge hN hN0 hW hM hμ hμ₀ hR (fun i ↦ (x i : ℂ)) hx)

/-- **THE CHANGE OF THE DILATION DEFECT ALONG A LINE AT REAL POINTS.** For `1 ≤ μ ≤ μ₀`,
    `4 μ₀ ≤ R`, `ρ ≥ 2` and `R (N x + ρ N u) ≤ r₀`:
    `|realDefect W w μ (x + u) - realDefect W w μ x| ≤ 2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`. -/
theorem abs_realDefect_sub_le_of_gauge {W : (Fin D → ℂ) → ℂ} {w : (Fin D → ℝ) → ℝ}
    {N : (Fin D → ℂ) → ℝ} (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    {r₀ M : ℝ} (hW : ∀ y : Fin D → ℂ, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₀ → ‖W y‖ ≤ M)
    (hreal : ∀ x : Fin D → ℝ, N (fun i ↦ (x i : ℂ)) ≤ r₀ →
      W (fun i ↦ (x i : ℂ)) = ((w x : ℝ) : ℂ))
    {μ μ₀ R ρ : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ)
    (x u : Fin D → ℝ)
    (hxu : R * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) ≤ r₀) :
    |realDefect W w μ (x + u) - realDefect W w μ x| ≤
      2 * ((μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3)) / ρ := by
  have hNx := hN0 (fun i ↦ (x i : ℂ))
  have hNu := hN0 (fun i ↦ (u i : ℂ))
  have hR0 : 0 ≤ R := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hsum : 0 ≤ N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ)) :=
    add_nonneg hNx (mul_nonneg (by linarith) hNu)
  have hr₀ : 0 ≤ r₀ := (mul_nonneg hR0 hsum).trans hxu
  have hρu : N (fun i ↦ (u i : ℂ)) ≤ ρ * N (fun i ↦ (u i : ℂ)) :=
    le_mul_of_one_le_left hNu (by linarith)
  have hsumR : N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ)) ≤ r₀ :=
    (le_mul_of_one_le_left hsum (by linarith)).trans hxu
  have hμsum : μ * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) ≤ r₀ :=
    (mul_le_mul_of_nonneg_right (by linarith) hsum).trans hxu
  have hx1 : N (fun i ↦ (x i : ℂ)) ≤ r₀ := by linarith
  have hxu1 : N (fun i ↦ (((x + u) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_add_chart x u]
    have h := hNadd (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ))
    linarith
  have hμx : N (fun i ↦ (((μ • x) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_smul_chart, hN, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have h2 : μ * N (fun i ↦ (x i : ℂ)) ≤
        μ * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0
    linarith
  have hμxu : N (fun i ↦ (((μ • (x + u)) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_smul_chart, hN, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0,
      ofReal_add_chart x u]
    have h := hNadd (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ))
    have h2 : μ * N ((fun i ↦ (x i : ℂ)) + fun i ↦ (u i : ℂ)) ≤
        μ * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0
    linarith
  have h0 : N (fun i ↦ (((0 : Fin D → ℝ) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_zero_chart, gauge_zero hN]
    exact hr₀
  have key := norm_chartDefect_sub_le_of_gauge hN hN0 hNadd hW hM hμ hμ₀ hR hρ
    (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ)) hxu
  rw [realDefect_eq_re_chartDefect hreal μ (x + u) hμxu hxu1 h0,
    realDefect_eq_re_chartDefect hreal μ x hμx hx1 h0, ofReal_add_chart x u,
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans key

/-- **THE RAY DEFECT AT REAL POINTS.** For a term with no dial, `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and
    `R N x ≤ r₀`: `|w (μ x) - w x| ≤ (μ - 1) (2 M / R)`. -/
theorem abs_real_ray_le_of_gauge {W : (Fin D → ℂ) → ℂ} {w : (Fin D → ℝ) → ℝ}
    {N : (Fin D → ℂ) → ℝ} (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) {r₀ M : ℝ}
    (hW : ∀ y : Fin D → ℂ, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₀ → ‖W y‖ ≤ M)
    (hreal : ∀ x : Fin D → ℝ, N (fun i ↦ (x i : ℂ)) ≤ r₀ →
      W (fun i ↦ (x i : ℂ)) = ((w x : ℝ) : ℂ))
    {μ μ₀ R : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (x : Fin D → ℝ)
    (hx : R * N (fun i ↦ (x i : ℂ)) ≤ r₀) :
    |w (μ • x) - w x| ≤ (μ - 1) * (2 * M / R) := by
  have hNx := hN0 (fun i ↦ (x i : ℂ))
  have h1 : N (fun i ↦ (x i : ℂ)) ≤ r₀ :=
    (le_mul_of_one_le_left hNx (by linarith)).trans hx
  have hμx : N (fun i ↦ (((μ • x) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_smul_chart, hN, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ μ)]
    exact (mul_le_mul_of_nonneg_right (by linarith) hNx).trans hx
  have key := norm_rayDefect_le_of_gauge hN hN0 hW hM hμ hμ₀ hR (fun i ↦ (x i : ℂ)) hx
  unfold rayDefect at key
  rw [← ofReal_smul_chart μ x, hreal (μ • x) hμx, hreal x h1, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at key
  exact key

/-- **THE CHANGE OF THE RAY DEFECT ALONG A LINE AT REAL POINTS.** For `1 ≤ μ ≤ μ₀`,
    `4 μ₀ ≤ R`, `ρ ≥ 2` and `R (N x + ρ N u) ≤ r₀`:
    `|(w (μ (x + u)) - w (x + u)) - (w (μ x) - w x)| ≤ 2 ((μ - 1) (2 M / R)) / ρ`. -/
theorem abs_real_ray_sub_le_of_gauge {W : (Fin D → ℂ) → ℂ} {w : (Fin D → ℝ) → ℝ}
    {N : (Fin D → ℂ) → ℝ} (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    {r₀ M : ℝ} (hW : ∀ y : Fin D → ℂ, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₀ → ‖W y‖ ≤ M)
    (hreal : ∀ x : Fin D → ℝ, N (fun i ↦ (x i : ℂ)) ≤ r₀ →
      W (fun i ↦ (x i : ℂ)) = ((w x : ℝ) : ℂ))
    {μ μ₀ R ρ : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ)
    (x u : Fin D → ℝ)
    (hxu : R * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) ≤ r₀) :
    |(w (μ • (x + u)) - w (x + u)) - (w (μ • x) - w x)| ≤
      2 * ((μ - 1) * (2 * M / R)) / ρ := by
  have hNx := hN0 (fun i ↦ (x i : ℂ))
  have hNu := hN0 (fun i ↦ (u i : ℂ))
  have hR0 : 0 ≤ R := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hsum : 0 ≤ N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ)) :=
    add_nonneg hNx (mul_nonneg (by linarith) hNu)
  have hρu : N (fun i ↦ (u i : ℂ)) ≤ ρ * N (fun i ↦ (u i : ℂ)) :=
    le_mul_of_one_le_left hNu (by linarith)
  have hsumR : N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ)) ≤ r₀ :=
    (le_mul_of_one_le_left hsum (by linarith)).trans hxu
  have hμsum : μ * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) ≤ r₀ :=
    (mul_le_mul_of_nonneg_right (by linarith) hsum).trans hxu
  have hx1 : N (fun i ↦ (x i : ℂ)) ≤ r₀ := by linarith
  have hxu1 : N (fun i ↦ (((x + u) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_add_chart x u]
    have h := hNadd (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ))
    linarith
  have hμx : N (fun i ↦ (((μ • x) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_smul_chart, hN, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have h2 : μ * N (fun i ↦ (x i : ℂ)) ≤
        μ * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0
    linarith
  have hμxu : N (fun i ↦ (((μ • (x + u)) i : ℝ) : ℂ)) ≤ r₀ := by
    rw [ofReal_smul_chart, hN, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0,
      ofReal_add_chart x u]
    have h := hNadd (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ))
    have h2 : μ * N ((fun i ↦ (x i : ℂ)) + fun i ↦ (u i : ℂ)) ≤
        μ * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0
    linarith
  have key := norm_rayDefect_sub_le_of_gauge hN hN0 hNadd hW hM hμ hμ₀ hR hρ
    (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ)) hxu
  have e1 : rayDefect W μ ((fun i ↦ (x i : ℂ)) + fun i ↦ (u i : ℂ)) =
      ((w (μ • (x + u)) - w (x + u) : ℝ) : ℂ) := by
    unfold rayDefect
    rw [← ofReal_add_chart x u, ← ofReal_smul_chart μ (x + u), hreal (μ • (x + u)) hμxu,
      hreal (x + u) hxu1, ← Complex.ofReal_sub]
  have e2 : rayDefect W μ (fun i ↦ (x i : ℂ)) = ((w (μ • x) - w x : ℝ) : ℂ) := by
    unfold rayDefect
    rw [← ofReal_smul_chart μ x, hreal (μ • x) hμx, hreal x hx1, ← Complex.ofReal_sub]
  rw [e1, e2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at key
  exact key

end RealPoints

/-! ## Section 3. The radius of the paths as a term on a gauge ball -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The radius of the gauge ball of the links on which the radius of the paths is a term. -/
def radBall (d : ℕ) : ℝ := 1 / (1008 * (d : ℝ))

theorem radBall_pos {d : ℕ} (hd : 2 ≤ d) : 0 < radBall d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold radBall
  exact one_div_pos.mpr (by linarith)

theorem radBall_le {d : ℕ} (hd : 2 ≤ d) : radBall d ≤ 1 / 42 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold radBall
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- At the centre of the chart `pairMeanHol` is the mean over the pairs of the paths of the
    chart field at the centre. -/
theorem pairMeanHol_zero (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) :
    pairMeanHol L Nc Nf V_bg ℓ 0 =
      ((pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ : ℝ) : ℂ) := by
  have h := pairMeanHol_ofReal L Nc Nf V_bg ℓ 0
  rw [ofReal_zero_chart] at h
  exact h

/-- On the gauge ball of the radius `radBall d` the mean over the pairs is within `1 / 2` of
    its value at the centre of the chart. -/
theorem norm_pairMeanHol_sub_centre_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (hy : linkGauge L Nc Nf y ≤ radBall L.repDim) :
    ‖pairMeanHol L Nc Nf V_bg ℓ y - pairMeanHol L Nc Nf V_bg ℓ 0‖ ≤ 1 / 2 := by
  have hd2 : (2 : ℝ) ≤ L.repDim := by exact_mod_cast L.hrepDim
  have hd0 : (0 : ℝ) < 1008 * (L.repDim : ℝ) := by linarith
  have h0 : linkGauge L Nc Nf (0 : Fin (blockFibreDim L Nc Nf) → ℂ) = 0 :=
    gauge_zero (linkGauge_smul L Nc Nf)
  have h1008 : linkGauge L Nc Nf y * (1008 * (L.repDim : ℝ)) ≤ 1 := by
    unfold radBall at hy
    exact (le_div_iff₀ hd0).mp hy
  have hxv : linkGauge L Nc Nf (0 : Fin (blockFibreDim L Nc Nf) → ℂ) +
      24 * (L.repDim : ℝ) * linkGauge L Nc Nf y ≤ 1 / 42 := by
    rw [h0, zero_add]
    nlinarith [h1008]
  have key := norm_sub_le_of_gauge (W := pairMeanHol L Nc Nf V_bg ℓ)
    (N := linkGauge L Nc Nf) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
    (linkGauge_add_le L Nc Nf) (r₀ := 1 / 42) (M := pairBound L.repDim)
    (fun y _ ↦ differentiable_pairMeanHol L Nc Nf V_bg ℓ y)
    (fun y hy ↦ norm_pairMeanHol_le L Nc Nf V_bg ℓ y hy)
    (by linarith : (2 : ℝ) ≤ 24 * (L.repDim : ℝ)) 0 y hxv
  have hd24 : (24 * (L.repDim : ℝ)) ≠ 0 := by
    have h : (0 : ℝ) < 24 * (L.repDim : ℝ) := by linarith
    exact h.ne'
  have e : 2 * pairBound L.repDim / (24 * (L.repDim : ℝ)) = 1 / 2 := by
    rw [pairBound_eq, div_eq_iff hd24]
    ring
  rw [zero_add, e] at key
  exact key

/-- Half the mean over the pairs of the paths: the square of the radius of the paths, as a
    function on the complexified chart. -/
def radSqHol (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * pairMeanHol L Nc Nf V_bg ℓ y

/-- At a real chart point `radSqHol` is half the mean over the pairs of the paths of the
    chart field. -/
theorem radSqHol_ofReal (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    radSqHol L Nc Nf V_bg ℓ (fun i ↦ (x i : ℂ)) =
      ((pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg x) ℓ / 2 : ℝ) : ℂ) := by
  unfold radSqHol
  rw [pairMeanHol_ofReal, ← Complex.ofReal_mul]
  congr 1
  ring

/-- **THE SQUARE OF THE RADIUS ON THE GAUGE BALL.** For a background whose mean over the pairs
    of the paths is at least `1`: where the gauge of the links is at most `radBall d` the real
    part of `radSqHol` is at least `1 / 4` and its norm at most `3 d`. -/
theorem radSqHol_bounds (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (hy : linkGauge L Nc Nf y ≤ radBall L.repDim) :
    1 / 4 ≤ (radSqHol L Nc Nf V_bg ℓ y).re ∧
      ‖radSqHol L Nc Nf V_bg ℓ y‖ ≤ 3 * (L.repDim : ℝ) := by
  have hc := norm_pairMeanHol_sub_centre_le L Nc Nf V_bg ℓ y hy
  have hre : |(pairMeanHol L Nc Nf V_bg ℓ y - pairMeanHol L Nc Nf V_bg ℓ 0).re| ≤ 1 / 2 :=
    (Complex.abs_re_le_norm _).trans hc
  rw [Complex.sub_re, pairMeanHol_zero, Complex.ofReal_re] at hre
  have h1 := (abs_le.mp hre).1
  have hn := norm_pairMeanHol_le L Nc Nf V_bg ℓ y (hy.trans (radBall_le L.hrepDim))
  rw [pairBound_eq] at hn
  unfold radSqHol
  constructor
  · rw [Complex.re_ofReal_mul]
    linarith
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith

/-- The logarithm of the radius of the paths, as a function on the complexified chart. -/
def logRadHol (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * Complex.log (radSqHol L Nc Nf V_bg ℓ y)

/-- The radius of the paths, as a function on the complexified chart. -/
def radHol (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) : ℂ :=
  Complex.exp (logRadHol L Nc Nf V_bg ℓ y)

/-- `logRadHol` is differentiable at the points of the gauge ball. -/
theorem differentiableAt_logRadHol (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (hy : linkGauge L Nc Nf y ≤ radBall L.repDim) :
    DifferentiableAt ℂ (logRadHol L Nc Nf V_bg ℓ) y := by
  have hb := (radSqHol_bounds L Nc Nf V_bg ℓ hbg y hy).1
  have hsq : DifferentiableAt ℂ (radSqHol L Nc Nf V_bg ℓ) y := by
    have e : radSqHol L Nc Nf V_bg ℓ =
        fun y ↦ ((1 / 2 : ℝ) : ℂ) * pairMeanHol L Nc Nf V_bg ℓ y := rfl
    rw [e]
    exact (differentiable_pairMeanHol L Nc Nf V_bg ℓ y).const_mul _
  have hlog : DifferentiableAt ℂ (fun y ↦ Complex.log (radSqHol L Nc Nf V_bg ℓ y)) y :=
    hsq.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))
  have e : logRadHol L Nc Nf V_bg ℓ =
      fun y ↦ ((1 / 2 : ℝ) : ℂ) * Complex.log (radSqHol L Nc Nf V_bg ℓ y) := rfl
  rw [e]
  exact hlog.const_mul _

/-- `radHol` is differentiable at the points of the gauge ball. -/
theorem differentiableAt_radHol (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (hy : linkGauge L Nc Nf y ≤ radBall L.repDim) :
    DifferentiableAt ℂ (radHol L Nc Nf V_bg ℓ) y := by
  have h := differentiableAt_logRadHol L Nc Nf V_bg ℓ hbg y hy
  have e : radHol L Nc Nf V_bg ℓ = fun y ↦ Complex.exp (logRadHol L Nc Nf V_bg ℓ y) := rfl
  rw [e]
  exact h.cexp

/-- **THE BOUND OF THE RADIUS ON THE GAUGE BALL.** `‖radHol y‖ ≤ sqrt (3 d)`. -/
theorem norm_radHol_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (hy : linkGauge L Nc Nf y ≤ radBall L.repDim) :
    ‖radHol L Nc Nf V_bg ℓ y‖ ≤ Real.sqrt (3 * (L.repDim : ℝ)) := by
  obtain ⟨hre, hn⟩ := radSqHol_bounds L Nc Nf V_bg ℓ hbg y hy
  have hge : 1 / 4 ≤ ‖radSqHol L Nc Nf V_bg ℓ y‖ :=
    hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hpos : 0 < ‖radSqHol L Nc Nf V_bg ℓ y‖ := by linarith
  unfold radHol logRadHol
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re, exp_half_log hpos]
  exact Real.sqrt_le_sqrt hn

/-- **THE BOUND OF THE LOGARITHM OF THE RADIUS ON THE GAUGE BALL.**
    `‖logRadHol y‖ ≤ (3 d + 8) / 2`. -/
theorem norm_logRadHol_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (hy : linkGauge L Nc Nf y ≤ radBall L.repDim) :
    ‖logRadHol L Nc Nf V_bg ℓ y‖ ≤ (3 * (L.repDim : ℝ) + 8) / 2 := by
  obtain ⟨hre, hn⟩ := radSqHol_bounds L Nc Nf V_bg ℓ hbg y hy
  have hge : 1 / 4 ≤ ‖radSqHol L Nc Nf V_bg ℓ y‖ :=
    hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hpos : 0 < ‖radSqHol L Nc Nf V_bg ℓ y‖ := by linarith
  have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log (radSqHol L Nc Nf V_bg ℓ y))
  rw [Complex.log_re, Complex.log_im] at h1
  have h2 := abs_log_le_add_inv hpos
  have h3 : ‖radSqHol L Nc Nf V_bg ℓ y‖⁻¹ ≤ 4 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hge
    norm_num at h
    exact h
  have h4 := Complex.abs_arg_le_pi (radSqHol L Nc Nf V_bg ℓ y)
  have h5 := Real.pi_le_four
  unfold logRadHol
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- The radius of the paths of a coarse link at the chart field, as a function of the chart
    point. -/
def chartPathRadius (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  rangePathRadius L (blockFibreGroupField L Nc Nf V_bg x) ℓ

/-- At a real point of the gauge ball the mean over the pairs of the paths is at least
    `1 / 2`. -/
theorem pathPairMean_chartField_ge (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hx : linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤ radBall L.repDim) :
    1 / 2 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg x) ℓ := by
  have h := (radSqHol_bounds L Nc Nf V_bg ℓ hbg (fun i ↦ (x i : ℂ)) hx).1
  rw [radSqHol_ofReal, Complex.ofReal_re] at h
  linarith

/-- **THE REAL VALUE OF `logRadHol`.** At a real point of the gauge ball it is the logarithm
    of the radius of the paths of the chart field. -/
theorem logRadHol_real (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hx : linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤ radBall L.repDim) :
    logRadHol L Nc Nf V_bg ℓ (fun i ↦ (x i : ℂ)) =
      ((Real.log (chartPathRadius L Nc Nf V_bg ℓ x) : ℝ) : ℂ) := by
  have hg := pathPairMean_chartField_ge L Nc Nf V_bg ℓ hbg x hx
  have ht : 0 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg x) ℓ / 2 := by
    linarith
  unfold logRadHol chartPathRadius rangePathRadius
  rw [radSqHol_ofReal, ← Complex.ofReal_log ht, ← Complex.ofReal_mul, Real.log_sqrt ht]
  congr 1
  ring

/-- **THE REAL VALUE OF `radHol`.** At a real point of the gauge ball it is the radius of the
    paths of the chart field. -/
theorem radHol_real (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hx : linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤ radBall L.repDim) :
    radHol L Nc Nf V_bg ℓ (fun i ↦ (x i : ℂ)) =
      ((chartPathRadius L Nc Nf V_bg ℓ x : ℝ) : ℂ) := by
  have hg := pathPairMean_chartField_ge L Nc Nf V_bg ℓ hbg x hx
  have ht : 0 < pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg x) ℓ / 2 := by
    linarith
  unfold radHol logRadHol chartPathRadius rangePathRadius
  rw [radSqHol_ofReal, ← Complex.ofReal_log ht.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    exp_half_log ht]

/-! ## Section 4. The radius of the paths and its logarithm on the box -/

/-- **THE FIRST DIFFERENCE OF THE RADIUS OF THE PATHS.** For a background whose mean over the
    pairs of the paths is at least `1`, `ρ ≥ 2`, a chart point of the box of the radius `r`
    and a step of the box of the radius `s` with `sqrt m r + ρ (sqrt m s) ≤ radBall d`:
    the radius of the paths of the chart field changes by at most `2 M / ρ`,
    `M = sqrt (3 d)`. -/
theorem abs_chartPathRadius_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {ρ r s : ℝ} (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hbox : Real.sqrt (blockFibreLieDim L : ℝ) * r + ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * s) ≤
      radBall L.repDim)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |chartPathRadius L Nc Nf V_bg ℓ (x + u) - chartPathRadius L Nc Nf V_bg ℓ x| ≤
      2 * Real.sqrt (3 * (L.repDim : ℝ)) / ρ := by
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  have hgu := linkGauge_ofReal_le L Nc Nf hs0 u hu
  exact abs_real_sub_le_of_gauge (w := chartPathRadius L Nc Nf V_bg ℓ)
    (W := radHol L Nc Nf V_bg ℓ) (N := linkGauge L Nc Nf)
    (r₀ := radBall L.repDim) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
        (linkGauge_add_le L Nc Nf)
    (fun y hy ↦ differentiableAt_radHol L Nc Nf V_bg ℓ hbg y hy)
    (fun y hy ↦ norm_radHol_le L Nc Nf V_bg ℓ hbg y hy)
    (fun x hx ↦ radHol_real L Nc Nf V_bg ℓ hbg x hx) hρ x u
    ((add_le_add hgx (mul_le_mul_of_nonneg_left hgu (by linarith))).trans hbox)

/-- **THE SECOND DIFFERENCE OF THE RADIUS OF THE PATHS.** For `ρ₁, ρ₂ ≥ 2`, a chart point of
    the box of the radius `r` and two steps of the boxes of the radii `s`, `t` with
    `sqrt m r + ρ₁ (sqrt m s) + ρ₂ (sqrt m t) ≤ radBall d`: the second difference of
    the radius of the paths of the chart field is at most `4 M / (ρ₁ ρ₂)`,
    `M = sqrt (3 d)`. -/
theorem abs_chartPathRadius_secondDiff_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {ρ₁ ρ₂ r s t : ℝ} (hρ₁ : 2 ≤ ρ₁) (hρ₂ : 2 ≤ ρ₂) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hbox : Real.sqrt (blockFibreLieDim L : ℝ) * r + ρ₁ * (Real.sqrt (blockFibreLieDim L : ℝ) * s) +
      ρ₂ * (Real.sqrt (blockFibreLieDim L : ℝ) * t) ≤ radBall L.repDim)
    (x u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s)
    (hv : ∀ j, |v j| ≤ t) :
    |chartPathRadius L Nc Nf V_bg ℓ (x + u + v) - chartPathRadius L Nc Nf V_bg ℓ (x + u) -
        chartPathRadius L Nc Nf V_bg ℓ (x + v) + chartPathRadius L Nc Nf V_bg ℓ x| ≤
      4 * Real.sqrt (3 * (L.repDim : ℝ)) / (ρ₁ * ρ₂) := by
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  have hgu := linkGauge_ofReal_le L Nc Nf hs0 u hu
  have hgv := linkGauge_ofReal_le L Nc Nf ht0 v hv
  exact abs_real_secondDiff_le_of_gauge (w := chartPathRadius L Nc Nf V_bg ℓ)
    (W := radHol L Nc Nf V_bg ℓ) (N := linkGauge L Nc Nf)
    (r₀ := radBall L.repDim) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
        (linkGauge_add_le L Nc Nf)
    (fun y hy ↦ differentiableAt_radHol L Nc Nf V_bg ℓ hbg y hy)
    (fun y hy ↦ norm_radHol_le L Nc Nf V_bg ℓ hbg y hy)
    (fun x hx ↦ radHol_real L Nc Nf V_bg ℓ hbg x hx) hρ₁ hρ₂ x u v
    ((add_le_add (add_le_add hgx (mul_le_mul_of_nonneg_left hgu (by linarith)))
      (mul_le_mul_of_nonneg_left hgv (by linarith))).trans hbox)

/-- **THE FIRST DIFFERENCE OF THE LOGARITHM OF THE RADIUS OF THE PATHS.** For a background whose
    mean over the
    pairs of the paths is at least `1`, `ρ ≥ 2`, a chart point of the box of the radius `r`
    and a step of the box of the radius `s` with `sqrt m r + ρ (sqrt m s) ≤ radBall d`:
    the logarithm of the radius of the paths of the chart field changes by at most `2 M / ρ`,
    `M = (3 d + 8) / 2`. -/
theorem abs_logChartPathRadius_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {ρ r s : ℝ} (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hbox : Real.sqrt (blockFibreLieDim L : ℝ) * r + ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * s) ≤
      radBall L.repDim)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |Real.log (chartPathRadius L Nc Nf V_bg ℓ (x + u)) -
        Real.log (chartPathRadius L Nc Nf V_bg ℓ x)| ≤
      2 * ((3 * (L.repDim : ℝ) + 8) / 2) / ρ := by
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  have hgu := linkGauge_ofReal_le L Nc Nf hs0 u hu
  exact abs_real_sub_le_of_gauge (w := fun x ↦ Real.log (chartPathRadius L Nc Nf V_bg ℓ x))
    (W := logRadHol L Nc Nf V_bg ℓ) (N := linkGauge L Nc Nf)
    (r₀ := radBall L.repDim) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
        (linkGauge_add_le L Nc Nf)
    (fun y hy ↦ differentiableAt_logRadHol L Nc Nf V_bg ℓ hbg y hy)
    (fun y hy ↦ norm_logRadHol_le L Nc Nf V_bg ℓ hbg y hy)
    (fun x hx ↦ logRadHol_real L Nc Nf V_bg ℓ hbg x hx) hρ x u
    ((add_le_add hgx (mul_le_mul_of_nonneg_left hgu (by linarith))).trans hbox)

/-- **THE SECOND DIFFERENCE OF THE LOGARITHM OF THE RADIUS OF THE PATHS.** For `ρ₁, ρ₂ ≥ 2`, a
    chart point of
    the box of the radius `r` and two steps of the boxes of the radii `s`, `t` with
    `sqrt m r + ρ₁ (sqrt m s) + ρ₂ (sqrt m t) ≤ radBall d`: the second difference of
    the logarithm of the radius of the paths of the chart field is at most `4 M / (ρ₁ ρ₂)`,
    `M = (3 d + 8) / 2`. -/
theorem abs_logChartPathRadius_secondDiff_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {ρ₁ ρ₂ r s t : ℝ} (hρ₁ : 2 ≤ ρ₁) (hρ₂ : 2 ≤ ρ₂) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hbox : Real.sqrt (blockFibreLieDim L : ℝ) * r + ρ₁ * (Real.sqrt (blockFibreLieDim L : ℝ) * s) +
      ρ₂ * (Real.sqrt (blockFibreLieDim L : ℝ) * t) ≤ radBall L.repDim)
    (x u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s)
    (hv : ∀ j, |v j| ≤ t) :
    |Real.log (chartPathRadius L Nc Nf V_bg ℓ (x + u + v)) -
        Real.log (chartPathRadius L Nc Nf V_bg ℓ (x + u)) -
        Real.log (chartPathRadius L Nc Nf V_bg ℓ (x + v)) +
            Real.log (chartPathRadius L Nc Nf V_bg ℓ x)| ≤
      4 * ((3 * (L.repDim : ℝ) + 8) / 2) / (ρ₁ * ρ₂) := by
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  have hgu := linkGauge_ofReal_le L Nc Nf hs0 u hu
  have hgv := linkGauge_ofReal_le L Nc Nf ht0 v hv
  exact abs_real_secondDiff_le_of_gauge (w := fun x ↦ Real.log (chartPathRadius L Nc Nf V_bg ℓ x))
    (W := logRadHol L Nc Nf V_bg ℓ) (N := linkGauge L Nc Nf)
    (r₀ := radBall L.repDim) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
        (linkGauge_add_le L Nc Nf)
    (fun y hy ↦ differentiableAt_logRadHol L Nc Nf V_bg ℓ hbg y hy)
    (fun y hy ↦ norm_logRadHol_le L Nc Nf V_bg ℓ hbg y hy)
    (fun x hx ↦ logRadHol_real L Nc Nf V_bg ℓ hbg x hx) hρ₁ hρ₂ x u v
    ((add_le_add (add_le_add hgx (mul_le_mul_of_nonneg_left hgu (by linarith)))
      (mul_le_mul_of_nonneg_left hgv (by linarith))).trans hbox)

/-- **THE DILATION DEFECT OF THE RADIUS OF THE PATHS.** For a background whose mean over the
    pairs of the paths is at least `1`, `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and a chart point of the box
    of the radius `r` with `R (sqrt m r) ≤ radBall d`: with `ϱ` the radius of the paths of the
    chart field, `|ϱ (μ x) - μ ^ 2 ϱ x + (μ ^ 2 - 1) ϱ 0 + μ (μ - 1) l x|` is at most
    `(μ - 1) (2 sqrt (3 d) μ₀ ^ 2 / R ^ 3)`, `l x` the real part of the derivative of `radHol`
    at the centre applied to the complexified point. -/
theorem abs_chartPathRadius_dilationDefect_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hbox : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ radBall L.repDim)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |realDefect (radHol L Nc Nf V_bg ℓ) (chartPathRadius L Nc Nf V_bg ℓ) μ x| ≤
      (μ - 1) * (2 * Real.sqrt (3 * (L.repDim : ℝ)) * μ₀ ^ 2 / R ^ 3) := by
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  exact abs_realDefect_le_of_gauge (w := chartPathRadius L Nc Nf V_bg ℓ)
    (W := radHol L Nc Nf V_bg ℓ) (N := linkGauge L Nc Nf)
    (r₀ := radBall L.repDim) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
    (fun y hy ↦ differentiableAt_radHol L Nc Nf V_bg ℓ hbg y hy)
    (fun y hy ↦ norm_radHol_le L Nc Nf V_bg ℓ hbg y hy)
    (fun x hx ↦ radHol_real L Nc Nf V_bg ℓ hbg x hx) hμ hμ₀ hR x
    ((mul_le_mul_of_nonneg_left hgx (by linarith)).trans hbox)

/-- **THE CHANGE OF THE DILATION DEFECT OF THE RADIUS ALONG A LINE.** For `ρ ≥ 2`, a chart
    point of the box of the radius `r` and a step of the box of the radius `s` with
    `R (sqrt m r + ρ (sqrt m s)) ≤ radBall d`: the dilation defect of the radius changes by at
    most `2 ((μ - 1) (2 sqrt (3 d) μ₀ ^ 2 / R ^ 3)) / ρ`. -/
theorem abs_chartPathRadius_dilationDefect_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {μ μ₀ R ρ r s : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hbox : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r +
        ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * s)) ≤
      radBall L.repDim)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |realDefect (radHol L Nc Nf V_bg ℓ) (chartPathRadius L Nc Nf V_bg ℓ) μ (x + u) -
        realDefect (radHol L Nc Nf V_bg ℓ) (chartPathRadius L Nc Nf V_bg ℓ) μ x| ≤
      2 * ((μ - 1) * (2 * Real.sqrt (3 * (L.repDim : ℝ)) * μ₀ ^ 2 / R ^ 3)) / ρ := by
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  have hgu := linkGauge_ofReal_le L Nc Nf hs0 u hu
  exact abs_realDefect_sub_le_of_gauge (w := chartPathRadius L Nc Nf V_bg ℓ)
    (W := radHol L Nc Nf V_bg ℓ) (N := linkGauge L Nc Nf)
    (r₀ := radBall L.repDim) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
        (linkGauge_add_le L Nc Nf)
    (fun y hy ↦ differentiableAt_radHol L Nc Nf V_bg ℓ hbg y hy)
    (fun y hy ↦ norm_radHol_le L Nc Nf V_bg ℓ hbg y hy)
    (fun x hx ↦ radHol_real L Nc Nf V_bg ℓ hbg x hx) hμ hμ₀ hR hρ x u
    ((mul_le_mul_of_nonneg_left
      (add_le_add hgx (mul_le_mul_of_nonneg_left hgu (by linarith))) (by linarith)).trans hbox)

/-- **THE RAY DEFECT OF THE LOGARITHM OF THE RADIUS OF THE PATHS.** For `1 ≤ μ ≤ μ₀`,
    `4 μ₀ ≤ R` and a chart point of the box of the radius `r` with
    `R (sqrt m r) ≤ radBall d`: `|log ϱ (μ x) - log ϱ x| ≤ (μ - 1) (2 M / R)`,
    `M = (3 d + 8) / 2`. -/
theorem abs_logChartPathRadius_ray_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hbox : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ radBall L.repDim)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |Real.log (chartPathRadius L Nc Nf V_bg ℓ (μ • x)) -
        Real.log (chartPathRadius L Nc Nf V_bg ℓ x)| ≤
      (μ - 1) * (2 * ((3 * (L.repDim : ℝ) + 8) / 2) / R) := by
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  exact abs_real_ray_le_of_gauge (w := fun x ↦ Real.log (chartPathRadius L Nc Nf V_bg ℓ x))
    (W := logRadHol L Nc Nf V_bg ℓ) (N := linkGauge L Nc Nf)
    (r₀ := radBall L.repDim) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
    (fun y hy ↦ differentiableAt_logRadHol L Nc Nf V_bg ℓ hbg y hy)
    (fun y hy ↦ norm_logRadHol_le L Nc Nf V_bg ℓ hbg y hy)
    (fun x hx ↦ logRadHol_real L Nc Nf V_bg ℓ hbg x hx) hμ hμ₀ hR x
    ((mul_le_mul_of_nonneg_left hgx (by linarith)).trans hbox)

/-- **THE CHANGE OF THE RAY DEFECT OF THE LOGARITHM OF THE RADIUS ALONG A LINE.** For
    `ρ ≥ 2`, a chart point of the box of the radius `r` and a step of the box of the radius
    `s` with `R (sqrt m r + ρ (sqrt m s)) ≤ radBall d`: the ray defect of the logarithm of the
    radius changes by at most `2 ((μ - 1) (2 M / R)) / ρ`, `M = (3 d + 8) / 2`. -/
theorem abs_logChartPathRadius_ray_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {μ μ₀ R ρ r s : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hbox : R * (Real.sqrt (blockFibreLieDim L : ℝ) * r +
        ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * s)) ≤
      radBall L.repDim)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |(Real.log (chartPathRadius L Nc Nf V_bg ℓ (μ • (x + u))) -
          Real.log (chartPathRadius L Nc Nf V_bg ℓ (x + u))) -
        (Real.log (chartPathRadius L Nc Nf V_bg ℓ (μ • x)) -
            Real.log (chartPathRadius L Nc Nf V_bg ℓ x))| ≤
      2 * ((μ - 1) * (2 * ((3 * (L.repDim : ℝ) + 8) / 2) / R)) / ρ := by
  have hgx := linkGauge_ofReal_le L Nc Nf hr0 x hx
  have hgu := linkGauge_ofReal_le L Nc Nf hs0 u hu
  exact abs_real_ray_sub_le_of_gauge (w := fun x ↦ Real.log (chartPathRadius L Nc Nf V_bg ℓ x))
    (W := logRadHol L Nc Nf V_bg ℓ) (N := linkGauge L Nc Nf)
    (r₀ := radBall L.repDim) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
        (linkGauge_add_le L Nc Nf)
    (fun y hy ↦ differentiableAt_logRadHol L Nc Nf V_bg ℓ hbg y hy)
    (fun y hy ↦ norm_logRadHol_le L Nc Nf V_bg ℓ hbg y hy)
    (fun x hx ↦ logRadHol_real L Nc Nf V_bg ℓ hbg x hx) hμ hμ₀ hR hρ x u
    ((mul_le_mul_of_nonneg_left
      (add_le_add hgx (mul_le_mul_of_nonneg_left hgu (by linarith))) (by linarith)).trans hbox)

/-! ## Section 5. The centred normaliser of SU(2) at the chart field -/

/-- **THE CENTRED NORMALISER OF SU(2) AT THE CHART FIELD.** For a background whose mean over
    the pairs of the paths is at least `1`, `ρ ≥ 2`, a chart point of the box of the radius `r`
    with `ρ (sqrt m r) ≤ 1 / 2016` and a sharpness `a ≥ 2`: the logarithm of the normaliser at
    the chart point less its value at the centre of the chart is `2 a (ϱ x - ϱ 0)` up to
    `21 / ρ + 11 / 32`, `ϱ` the radius of the paths. The bound holds no sharpness. -/
theorem su2_centred_log_stapledLinkNorm_chartField (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange su2IsCompactConnectedSimpleLieGroup) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2IsCompactConnectedSimpleLieGroup)
      (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg 0) ℓ)
    {ρ r : ℝ} (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r)
    (hbox : ρ * (Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r) ≤
      1 / 2016)
    (x : Fin (blockFibreDim su2IsCompactConnectedSimpleLieGroup Nc Nf) → ℝ)
    (hx : ∀ j, |x j| ≤ r) {a : ℝ} (ha : 2 ≤ a) :
    |Real.log (stapledLinkNorm (carrierRange su2IsCompactConnectedSimpleLieGroup)
          (matrixPlaq su2IsCompactConnectedSimpleLieGroup) a
          (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg x) ℓ) -
        Real.log (stapledLinkNorm (carrierRange su2IsCompactConnectedSimpleLieGroup)
          (matrixPlaq su2IsCompactConnectedSimpleLieGroup) a
          (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg 0) ℓ) -
        2 * a * (chartPathRadius su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg ℓ x -
          chartPathRadius su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg ℓ 0)| ≤
      21 / ρ + 11 / 32 := by
  have hrb : radBall su2IsCompactConnectedSimpleLieGroup.repDim = 1 / 2016 := by
    have h2 : su2IsCompactConnectedSimpleLieGroup.repDim = 2 := rfl
    rw [h2]
    unfold radBall
    norm_num
  have hq0 : 0 ≤ Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr0
  have hq : Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r ≤
      ρ * (Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r) :=
    le_mul_of_one_le_left hq0 (by linarith)
  -- the two points lie in the gauge ball
  have hgx : linkGauge su2IsCompactConnectedSimpleLieGroup Nc Nf (fun i ↦ (x i : ℂ)) ≤
      radBall su2IsCompactConnectedSimpleLieGroup.repDim := by
    rw [hrb]
    have h := linkGauge_ofReal_le su2IsCompactConnectedSimpleLieGroup Nc Nf hr0 x hx
    linarith
  have hg0 : linkGauge su2IsCompactConnectedSimpleLieGroup Nc Nf
      (fun i ↦ (((0 : Fin (blockFibreDim su2IsCompactConnectedSimpleLieGroup Nc Nf) → ℝ) i :
        ℝ) : ℂ)) ≤ radBall su2IsCompactConnectedSimpleLieGroup.repDim := by
    rw [ofReal_zero_chart, gauge_zero (linkGauge_smul su2IsCompactConnectedSimpleLieGroup Nc Nf)]
    exact (radBall_pos su2IsCompactConnectedSimpleLieGroup.hrepDim).le
  -- the radii at the two points are at least one half
  have hϱx : 1 / 2 ≤ rangePathRadius su2IsCompactConnectedSimpleLieGroup
      (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg x) ℓ :=
    rangePathRadius_ge_half su2IsCompactConnectedSimpleLieGroup _ ℓ
      (pathPairMean_chartField_ge su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg ℓ hbg x hgx)
  have hϱ0 : 1 / 2 ≤ rangePathRadius su2IsCompactConnectedSimpleLieGroup
      (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg 0) ℓ :=
    rangePathRadius_ge_half su2IsCompactConnectedSimpleLieGroup _ ℓ
      (pathPairMean_chartField_ge su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg ℓ hbg 0 hg0)
  -- the first difference of the logarithm of the radius from the centre of the chart
  have hbox' : Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * 0 +
      ρ * (Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r) ≤
      radBall su2IsCompactConnectedSimpleLieGroup.repDim := by
    rw [hrb, mul_zero, zero_add]
    exact hbox
  have hlog := abs_logChartPathRadius_sub_le su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg ℓ
    hbg (r := 0) (s := r) hρ le_rfl hr0 hbox' 0 x (fun j ↦ by simp) hx
  have hc : 2 * ((3 * ((su2IsCompactConnectedSimpleLieGroup.repDim : ℕ) : ℝ) + 8) / 2) / ρ =
      14 / ρ := by
    have hd : ((su2IsCompactConnectedSimpleLieGroup.repDim : ℕ) : ℝ) = 2 := by
      have h2 : su2IsCompactConnectedSimpleLieGroup.repDim = 2 := rfl
      rw [h2]
      norm_num
    rw [hd]
    norm_num
  rw [zero_add, hc] at hlog
  unfold chartPathRadius at hlog
  -- the closed form at the two points
  have hNx := su2_log_stapledLinkNorm_range
    (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg x) ℓ (by linarith) a
  have hN0 := su2_log_stapledLinkNorm_range
    (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg 0) ℓ (by linarith) a
  have key := abs_closedForm_centred_le ha hϱx hϱ0 hNx hN0 hlog
  have e : 3 / 2 * (14 / ρ) + 11 / 32 = 21 / ρ + 11 / 32 := by ring
  rw [e] at key
  unfold chartPathRadius
  exact key

end Lattice

end

end Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
