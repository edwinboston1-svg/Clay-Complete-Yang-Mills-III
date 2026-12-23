/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LinkActionOfTheKernelOnTheChartFieldAsTracesOfWordsOnTheComplexifiedChart4D
import Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
import Aperanton.SU2StapledNormalizer4D

/-!
# The normaliser of SU(2) at the chart field in closed form, and the pairs of the paths as words

Namespace `Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D`.

## What it binds
The stapled path `stapledPathHolonomy`, the link action `stapledLinkAct` and the normaliser
`stapledLinkNorm` of the kernel of a block step; the closed form of the normaliser of SU(2),
`pathRadius`, `peak`, `normalizer_eq` and `dispersion_eq` (root 1520); the map `carrierOnto`
of a group onto its matrix range with `probHaar_map_carrierOnto` and
`stapledPathHolonomy_carrierOnto`; the chart field `blockFibreGroupField` and the letters and
words of a path of the kernel on the complexified chart (roots 2086, 2090, 2104); the bounds
of a term on a gauge ball of a complex chart (root 2106).

## What it proves
* `norm_sub_le_of_gauge`, `norm_secondDiff_le_of_gauge`: THE FIRST AND THE SECOND DIFFERENCE
  ON A GAUGE BALL. For `W` differentiable at every point where the gauge `N` is at most `r₀`
  and at most `M` there: `‖W (x + v) - W x‖ ≤ 2 M / ρ` for `N x + ρ N v ≤ r₀`, and
  `‖W (x + u + v) - W (x + u) - W (x + v) + W x‖ ≤ 4 M / (ρ₁ ρ₂)` for
  `N x + ρ₁ N u + ρ₂ N v ≤ r₀`, `ρ, ρ₁, ρ₂ ≥ 2`.
* `UnitaryLetter`, `norm_chartLetterVal_mul_le`, `norm_chartWordVal_mul_le`,
  `norm_chartWordTrace_le_of_unitary`: a word whose letters have unitary constant matrices
  and exponents at most `n ≤ 1 / 2` is at most `(1 + 2 n) ^ length ‖1‖` in the Frobenius norm,
  and its trace at most `traceNorm d` times that.
* `pathPairMean`, `pathPairMean_eq_mean_linkAct`: the mean over the pairs of the 192 paths of
  a coarse link of `s (Γ⁻¹ Γ')`; for `s g⁻¹ = s g` it is the mean over the paths of the link
  action of the sharpness one at the path.
* `im_sum_trace_star_mul`, `norm_pairAverage_le`: two rules of sums.
* `su2_pathRadius_sq`, `su2_log_stapledLinkNorm`: for SU(2) the square of `pathRadius` is half
  the mean over the pairs of the paths, and for a positive radius the logarithm of the
  normaliser is `2 (a r) - peak (a r)`.
* `stapledLinkAct_carrierOnto`, `stapledLinkNorm_carrierOnto`, `pathPairMean_carrierOnto`: the
  link action, the normaliser and the mean over the pairs at the image of a field of the group
  in its matrix range are those of the group with its character.
* `rangePathRadius`, `rangePathRadius_nonneg`, `rangePathRadius_ge_half`,
  `su2_rangePathRadius_carrierOnto`, `su2_log_stapledLinkNorm_range`: THE NORMALISER OF SU(2)
  AT A FIELD OF THE CARRIER, IN CLOSED FORM. With `rangePathRadius` the root of half the mean
  over the pairs of the paths: for every field of the matrix range of SU(2) with a positive
  radius, `log (stapledLinkNorm ..) = 2 (a r) - peak (a r)`.
* `fwdPathLetters`, `chartWordVal_fwdPathLetters`, `pairLetters`, `length_pairLetters`,
  `chartWordVal_pairLetters`, `matrixPlaq_pair_eq_re_chartWordTrace`: A PAIR OF PATHS IS THE
  REAL PART OF THE TRACE OF A WORD OF TWENTY-ONE LETTERS of the chart field.
* `pairMeanHol`, `pathPairMean_chartField_eq_re`, `pairMeanHol_ofReal_im`,
  `pairMeanHol_ofReal`: the mean over the pairs of the paths of the chart field at a real
  chart point is the value of `pairMeanHol`, the mean of the traces of the words of the pairs,
  at the complexified point; that value is real.
* `linkGauge`, `linkGauge_nonneg`, `linkGauge_smul`, `linkGauge_add_le`,
  `linkGauge_ofReal_le`: the gauge of the links, the greatest norm of the complexified chart
  vector of a link; on the box of the radius `r` it is at most `sqrt m r`.
* `LinkLetter`, `linkLetter_oneLetter`, `linkLetter_constLetter`, `linkLetter_fwdLetter`,
  `linkLetter_adjLetter`, `linkLetter_condFwdLetter`, `linkLetter_condAdjLetter`,
  `linkLetter_fwdTransLetters`, `linkLetter_adjTransLetters`, `linkLetter_pathLetters`,
  `linkLetter_fwdPathLetters`, `linkLetter_pairLetters`: every letter of these words has
  unitary constant matrices and an exponent at most the gauge of the links.
* `pairBound`, `pairBound_eq`, `norm_pairWordTrace_le`, `norm_pairMeanHol_le`,
  `differentiable_pairMeanHol`: `pairMeanHol` is differentiable on the complexified chart and
  at most `pairBound d = 6 d` where the gauge of the links is at most `1 / 42`.
* `ofReal_zero_chart`, `abs_pathPairMean_chartField_sub_le`: THE MEAN OVER THE PAIRS OF THE
  PATHS MOVES LITTLE ON THE BOX: at most `2 pairBound / ρ` from its value at the centre for
  `ρ (sqrt m r) ≤ 1 / 42`.
* `su2_log_stapledLinkNorm_chartField`: THE NORMALISER OF SU(2) AT THE CHART FIELD, IN CLOSED
  FORM, WITH THE RADIUS AT LEAST ONE HALF. For a background whose mean over the pairs of the
  paths is at least `1` and a chart point of the box of the radius `r` with
  `48 (sqrt m r) ≤ 1 / 42`: the radius of the paths is at least `1 / 2` and
  `log (stapledLinkNorm ..) = 2 (a ρ) - peak (a ρ)` at every sharpness `a`.

## Its place
The kernel part of the chart potential of the stapled block step holds, for every coarse
link, the logarithm of the normaliser of the kernel. For SU(2) root 1520 gives the normaliser
of a field of the group in closed form through one number of the field, the radius of the
mean of its 192 paths. The chart potentials of the block step live on fields of the matrix
range; this module carries the closed form there, writes the square of the radius as a mean
of real parts of traces of words of the chart field, an entire function of the complexified
chart with a bound that holds the dimension of the carrier alone, and bounds the radius below
on the box. It works towards the hypotheses `hsup` and `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066) for the normaliser term, and the
one inequality of root 2107 between a chart potential and its part linear in the dial.

## Domain of the theorems
The rules of sections 1 to 3 hold on every normed space over the complex numbers and every
group; the statements with `carrierOnto` for every compact connected simple Lie group in its
carrier; the closed form for SU(2), at every pair of lattices of a block step, every
background, every coarse link and every sharpness.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D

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

noncomputable section

/-! ## Section 1. The first and the second difference of a term on a gauge ball -/

section GaugeBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **THE FIRST DIFFERENCE ON A GAUGE BALL.** For `W` differentiable at every point where the
    gauge `N` is at most `r₀` and at most `M` there, `ρ ≥ 2` and `N x + ρ N v ≤ r₀`:
    `‖W (x + v) - W x‖ ≤ 2 M / ρ`. -/
theorem norm_sub_le_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {ρ : ℝ} (hρ : 2 ≤ ρ) (x v : E)
    (hxv : N x + ρ * N v ≤ r₀) : ‖W (x + v) - W x‖ ≤ 2 * M / ρ := by
  have hin : ∀ s : ℂ, ‖s‖ ≤ ρ → N (x + s • v) ≤ r₀ := fun s hs ↦
    (gauge_line_le hN hN0 hNadd x v hs).trans hxv
  have hd : DifferentiableOn ℂ (fun s : ℂ ↦ W (x + s • v)) (Metric.closedBall 0 ρ) := by
    intro s hs
    have hlin : DifferentiableAt ℂ (fun s : ℂ ↦ x + s • v) s :=
      (differentiableAt_const x).add (differentiableAt_id.smul_const v)
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ W (x + s • v)) s :=
      DifferentiableAt.comp (g := W) (f := fun s : ℂ ↦ x + s • v) s
        (hW _ (hin s (mem_closedBall_zero_iff.mp hs))) hlin
    exact h1.differentiableWithinAt
  have hB : ∀ s ∈ Metric.sphere (0 : ℂ) ρ, ‖(fun s : ℂ ↦ W (x + s • v)) s‖ ≤ M := by
    intro s hs
    exact hM _ (hin s (mem_sphere_zero_iff_norm.mp hs).le)
  have key := norm_sub_zero_le_of_analytic hd hB hρ
  simp only [one_smul, zero_smul, add_zero] at key
  exact key

/-- **THE SECOND DIFFERENCE ON A GAUGE BALL.** For `W` differentiable at every point where the
    gauge `N` is at most `r₀` and at most `M` there, `ρ₁, ρ₂ ≥ 2` and
    `N x + ρ₁ N u + ρ₂ N v ≤ r₀`:
    `‖W (x + u + v) - W (x + u) - W (x + v) + W x‖ ≤ 4 M / (ρ₁ ρ₂)`. -/
theorem norm_secondDiff_le_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {ρ₁ ρ₂ : ℝ} (hρ₁ : 2 ≤ ρ₁) (hρ₂ : 2 ≤ ρ₂)
    (x u v : E) (hxuv : N x + ρ₁ * N u + ρ₂ * N v ≤ r₀) :
    ‖W (x + u + v) - W (x + u) - W (x + v) + W x‖ ≤ 4 * M / (ρ₁ * ρ₂) := by
  have hNv : 0 ≤ N v := hN0 v
  have hin : ∀ s : ℂ, ‖s‖ ≤ ρ₁ → N (x + s • u) + ρ₂ * N v ≤ r₀ := by
    intro s hs
    have h1 := gauge_line_le hN hN0 hNadd x u hs
    linarith
  have hin1 : ∀ s : ℂ, ‖s‖ ≤ ρ₁ → N (x + s • u) ≤ r₀ := fun s hs ↦ by
    have h := hin s hs
    have h2 : 0 ≤ ρ₂ * N v := mul_nonneg (by linarith) hNv
    linarith
  have hin2 : ∀ s : ℂ, ‖s‖ ≤ ρ₁ → N (x + s • u + v) ≤ r₀ := fun s hs ↦ by
    have h := hin s hs
    have h1 := hNadd (x + s • u) v
    have h2 : N v ≤ ρ₂ * N v := le_mul_of_one_le_left hNv (by linarith)
    linarith
  have hd : DifferentiableOn ℂ (fun s : ℂ ↦ W (x + s • u + v) - W (x + s • u))
      (Metric.closedBall 0 ρ₁) := by
    intro s hs
    have hs' : ‖s‖ ≤ ρ₁ := mem_closedBall_zero_iff.mp hs
    have hlin : DifferentiableAt ℂ (fun s : ℂ ↦ x + s • u) s :=
      (differentiableAt_const x).add (differentiableAt_id.smul_const u)
    have hlin2 : DifferentiableAt ℂ (fun s : ℂ ↦ x + s • u + v) s := hlin.add_const v
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ W (x + s • u + v)) s :=
      DifferentiableAt.comp (g := W) (f := fun s : ℂ ↦ x + s • u + v) s
        (hW _ (hin2 s hs')) hlin2
    have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ W (x + s • u)) s :=
      DifferentiableAt.comp (g := W) (f := fun s : ℂ ↦ x + s • u) s (hW _ (hin1 s hs')) hlin
    exact (h1.sub h2).differentiableWithinAt
  have hB : ∀ s ∈ Metric.sphere (0 : ℂ) ρ₁,
      ‖(fun s : ℂ ↦ W (x + s • u + v) - W (x + s • u)) s‖ ≤ 2 * M / ρ₂ := by
    intro s hs
    exact norm_sub_le_of_gauge hN hN0 hNadd hW hM hρ₂ (x + s • u) v
      (hin s (mem_sphere_zero_iff_norm.mp hs).le)
  have key := norm_sub_zero_le_of_analytic hd hB hρ₁
  simp only [one_smul, zero_smul, add_zero] at key
  have e1 : W (x + u + v) - W (x + u) - W (x + v) + W x =
      W (x + u + v) - W (x + u) - (W (x + v) - W x) := by ring
  have e2 : 2 * (2 * M / ρ₂) / ρ₁ = 4 * M / (ρ₁ * ρ₂) := by ring
  rw [e1, ← e2]
  exact key

end GaugeBall

/-! ## Section 2. Words of letters with unitary constant matrices -/

section UnitaryWords

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A letter whose two constant matrices are unitary. -/
abbrev UnitaryLetter (l : ChartLetter d E) : Prop :=
  l.A ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ l.B ∈ Matrix.unitaryGroup (Fin d) ℂ

/-- A unitary letter times a matrix: where the exponent of the letter is at most `n ≤ 1 / 2`
    the norm grows by the factor `1 + 2 n` at most. -/
theorem norm_chartLetterVal_mul_le (l : ChartLetter d E) (hl : UnitaryLetter l) (y : E)
    {n : ℝ} (hy : ‖l.X y‖ ≤ n) (hn : n ≤ 1 / 2) (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖chartLetterVal l y * M‖ ≤ (1 + 2 * n) * ‖M‖ := by
  have hA : frobNorm (l.A * (NormedSpace.exp (l.X y) * (l.B * M))) =
      frobNorm (NormedSpace.exp (l.X y) * (l.B * M)) :=
    frobNorm_unitary_mul_left ⟨l.A, hl.1⟩ _
  have hB : frobNorm (l.B * M) = frobNorm M := frobNorm_unitary_mul_left ⟨l.B, hl.2⟩ M
  have hX : frobNorm (l.X y) ≤ 1 / 2 := by
    rw [frobNorm_eq_frob]
    exact hy.trans hn
  have hE : frobNorm (NormedSpace.exp (l.X y) - 1) ≤ 2 * n := by
    refine (frobNorm_exp_sub_one_le hX).trans ?_
    rw [frobNorm_eq_frob]
    linarith
  have hsplit : NormedSpace.exp (l.X y) * (l.B * M) =
      l.B * M + (NormedSpace.exp (l.X y) - 1) * (l.B * M) := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  have e : chartLetterVal l y * M = l.A * (NormedSpace.exp (l.X y) * (l.B * M)) := by
    unfold chartLetterVal
    simp only [Matrix.mul_assoc]
  have key : frobNorm (l.A * (NormedSpace.exp (l.X y) * (l.B * M))) ≤
      (1 + 2 * n) * frobNorm M := by
    rw [hA, hsplit]
    calc frobNorm (l.B * M + (NormedSpace.exp (l.X y) - 1) * (l.B * M))
        ≤ frobNorm (l.B * M) + frobNorm ((NormedSpace.exp (l.X y) - 1) * (l.B * M)) :=
          frobNorm_add_le _ _
      _ ≤ frobNorm (l.B * M) + frobNorm (NormedSpace.exp (l.X y) - 1) * frobNorm (l.B * M) :=
          add_le_add le_rfl (frobNorm_mul_le _ _)
      _ ≤ frobNorm (l.B * M) + 2 * n * frobNorm (l.B * M) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hE (frobNorm_nonneg _))
      _ = (1 + 2 * n) * frobNorm M := by
          rw [hB]
          ring
  rw [e, ← frobNorm_eq_frob (l.A * (NormedSpace.exp (l.X y) * (l.B * M))),
    ← frobNorm_eq_frob M]
  exact key

/-- A word of unitary letters times a matrix: where the exponents of its letters are at most
    `n ≤ 1 / 2` the norm grows by the factor `(1 + 2 n) ^ length` at most. -/
theorem norm_chartWordVal_mul_le (w : List (ChartLetter d E)) (hw : ∀ l ∈ w, UnitaryLetter l)
    (y : E) {n : ℝ} (hn0 : 0 ≤ n) (hn : n ≤ 1 / 2) (hy : ∀ l ∈ w, ‖l.X y‖ ≤ n)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖chartWordVal w y * M‖ ≤ (1 + 2 * n) ^ w.length * ‖M‖ := by
  induction w with
  | nil =>
    simp only [chartWordVal_nil, List.length_nil, pow_zero, one_mul, le_refl]
  | cons l w ih =>
    have h1 := norm_chartLetterVal_mul_le l (hw l (by simp)) y (hy l (by simp)) hn
      (chartWordVal w y * M)
    have h2 := ih (fun l' hl' ↦ hw l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' ↦ hy l' (List.mem_cons_of_mem _ hl'))
    have h0 : 0 ≤ 1 + 2 * n := by linarith
    rw [chartWordVal_cons, Matrix.mul_assoc, List.length_cons, pow_succ]
    calc ‖chartLetterVal l y * (chartWordVal w y * M)‖
        ≤ (1 + 2 * n) * ‖chartWordVal w y * M‖ := h1
      _ ≤ (1 + 2 * n) * ((1 + 2 * n) ^ w.length * ‖M‖) := mul_le_mul_of_nonneg_left h2 h0
      _ = (1 + 2 * n) ^ w.length * (1 + 2 * n) * ‖M‖ := by ring

/-- The trace of a word of unitary letters, where the exponents of its letters are at most
    `n ≤ 1 / 2`: at most `traceNorm d * ((1 + 2 n) ^ length * ‖1‖)`. -/
theorem norm_chartWordTrace_le_of_unitary (w : List (ChartLetter d E))
    (hw : ∀ l ∈ w, UnitaryLetter l) (y : E) {n : ℝ} (hn0 : 0 ≤ n) (hn : n ≤ 1 / 2)
    (hy : ∀ l ∈ w, ‖l.X y‖ ≤ n) :
    ‖chartWordTrace w y‖ ≤
      traceNorm d * ((1 + 2 * n) ^ w.length * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖) := by
  have h := norm_chartWordVal_mul_le w hw y hn0 hn hy 1
  rw [Matrix.mul_one] at h
  unfold chartWordTrace
  exact (norm_trace_le_traceNorm (chartWordVal w y)).trans
    (mul_le_mul_of_nonneg_left h (traceNorm_nonneg d))

end UnitaryWords

/-! ## Section 3. The mean over the pairs of the paths of a coarse link -/

section PairMean

/-- The mean over the pairs of the 192 paths of a coarse link of a function of the inverse of
    the first path times the second. -/
def pathPairMean {H : Type*} [Group H] {Nf Nc : Fin 4 → ℕ} (s : H → ℝ) (U : Link4D Nf → H)
    (ℓ : Link4D Nc) : ℝ :=
  1 / 192 ^ 2 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
      s ((stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ')

/-- For a function with `s g⁻¹ = s g` the mean over the pairs of the paths is the mean over
    the paths of the link action of the sharpness one at the path. -/
theorem pathPairMean_eq_mean_linkAct {H : Type*} [Group H] {Nf Nc : Fin 4 → ℕ} {s : H → ℝ}
    (hs : ∀ g : H, s g⁻¹ = s g) (U : Link4D Nf → H) (ℓ : Link4D Nc) :
    pathPairMean s U ℓ = 1 / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      stapledLinkAct s 1 U ℓ (stapledPathHolonomy U ℓ η σ) := by
  have h : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ') =
      192 * stapledLinkAct s 1 U ℓ (stapledPathHolonomy U ℓ η σ) := by
    intro η σ
    have e : ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy U ℓ η' σ')⁻¹ * stapledPathHolonomy U ℓ η σ) =
        ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * stapledPathHolonomy U ℓ η' σ') :=
      Finset.sum_congr rfl fun η' _ ↦ Finset.sum_congr rfl fun σ' _ ↦ by
        rw [← hs ((stapledPathHolonomy U ℓ η' σ')⁻¹ * stapledPathHolonomy U ℓ η σ),
          _root_.mul_inv_rev, inv_inv]
    rw [stapledLinkAct_def, e]
    ring
  unfold pathPairMean
  simp only [h, ← Finset.mul_sum]
  ring

/-- The sum of the traces of the products of the star of one member with another member of a
    double family of matrices is real. -/
theorem im_sum_trace_star_mul {d : ℕ} {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (P : ι → κ → Matrix (Fin d) (Fin d) ℂ) :
    (∑ i ∈ s, ∑ k ∈ t, ∑ i' ∈ s, ∑ k' ∈ t, Matrix.trace (star (P i k) * P i' k')).im = 0 := by
  have hsum : ∑ i ∈ s, ∑ k ∈ t, ∑ i' ∈ s, ∑ k' ∈ t, Matrix.trace (star (P i k) * P i' k') =
      Matrix.trace (star (∑ i ∈ s, ∑ k ∈ t, P i k) * ∑ i ∈ s, ∑ k ∈ t, P i k) := by
    simp only [star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    simp only [Matrix.trace_sum]
  have hz : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      (starRingEnd ℂ) (Matrix.trace (star A * A)) = Matrix.trace (star A * A) := by
    intro A
    change star (Matrix.trace (star A * A)) = Matrix.trace (star A * A)
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  rw [hsum]
  exact Complex.conj_eq_iff_im.mp (hz _)

/-- A mean of a fourfold family of complex numbers over the pairs of the paths is at most a
    bound of its members. -/
theorem norm_pairAverage_le (ν : Fin 4)
    (f : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → (Fin 4 → Bool) → Equiv.Perm (Fin 4) → ℂ)
    {B : ℝ} (hf : ∀ η σ η' σ', ‖f η σ η' σ'‖ ≤ B) :
    ‖((1 / 192 ^ 2 : ℝ) : ℂ) * ∑ η ∈ faceOffsets4D ν, ∑ σ : Equiv.Perm (Fin 4),
      ∑ η' ∈ faceOffsets4D ν, ∑ σ' : Equiv.Perm (Fin 4), f η σ η' σ'‖ ≤ B := by
  have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hS : ‖∑ η ∈ faceOffsets4D ν, ∑ σ : Equiv.Perm (Fin 4),
      ∑ η' ∈ faceOffsets4D ν, ∑ σ' : Equiv.Perm (Fin 4), f η σ η' σ'‖ ≤ 192 ^ 2 * B := by
    have h1 : ‖∑ η ∈ faceOffsets4D ν, ∑ σ : Equiv.Perm (Fin 4),
        ∑ η' ∈ faceOffsets4D ν, ∑ σ' : Equiv.Perm (Fin 4), f η σ η' σ'‖ ≤
        ∑ _η ∈ faceOffsets4D ν, ∑ _σ : Equiv.Perm (Fin 4),
          ∑ _η' ∈ faceOffsets4D ν, ∑ _σ' : Equiv.Perm (Fin 4), B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun σ _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun η' _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ' _ ↦ hf η σ η' σ'))))
    have h2 : ∑ _η ∈ faceOffsets4D ν, ∑ _σ : Equiv.Perm (Fin 4),
        ∑ _η' ∈ faceOffsets4D ν, ∑ _σ' : Equiv.Perm (Fin 4), B = 192 ^ 2 * B := by
      simp only [Finset.sum_const, Finset.card_univ, hcard, card_faceOffsets4D, nsmul_eq_mul]
      push_cast
      ring
    rw [h2] at h1
    exact h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192 ^ 2)]
  have h3 := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 192 ^ 2)
  have e : (1 : ℝ) / 192 ^ 2 * (192 ^ 2 * B) = B := by ring
  rw [e] at h3
  exact h3

/-- **THE SQUARE OF THE RADIUS OF THE PATHS OF SU(2).** For every field of SU(2) the square of
    `pathRadius` is half the mean over the pairs of the paths of the character of the defining
    representation. -/
theorem su2_pathRadius_sq {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) :
    SU2StapledNormalizer4D.pathRadius U ℓ ^ 2 =
      pathPairMean (charPlaq SU2Group su2FundRep) U ℓ / 2 := by
  have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hd := SU2StapledNormalizer4D.dispersion_eq U ℓ
  have hm := pathPairMean_eq_mean_linkAct (s := charPlaq SU2Group su2FundRep)
    (fun g ↦ charPlaq_inv SU2Group su2FundRep g) U ℓ
  have hf : ∀ v : SU2Group,
      StapledLinkKernelPathDeficitTwoSided4D.stapledPathDeficit su2FundRep U ℓ v =
        2 - stapledLinkAct (charPlaq SU2Group su2FundRep) 1 U ℓ v := fun v ↦ by
    have h := StapledLinkKernelPathDeficitTwoSided4D.stapledLinkAct_eq_mul_sub_deficit
      su2FundRep 1 U ℓ v
    push_cast at h
    linarith
  have hdisp : SU2StapledNormalizer4D.dispersion U ℓ =
      1 - pathPairMean (charPlaq SU2Group su2FundRep) U ℓ / 2 := by
    unfold SU2StapledNormalizer4D.dispersion
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard,
      card_faceOffsets4D, nsmul_eq_mul]
    rw [hm]
    push_cast
    ring
  linarith

/-- **THE NORMALISER OF SU(2) IN CLOSED FORM.** For a field of SU(2) with a positive radius of
    the paths and every sharpness `a`: the logarithm of the normaliser of the stapled kernel
    is `2 (a r) - peak (a r)`, `r` the radius of the paths. -/
theorem su2_log_stapledLinkNorm {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → SU2Group)
    (ℓ : Link4D Nc) (hr : 0 < SU2StapledNormalizer4D.pathRadius U ℓ) (a : ℝ) :
    Real.log (stapledLinkNorm SU2Group (charPlaq SU2Group su2FundRep) a U ℓ) =
      2 * (a * SU2StapledNormalizer4D.pathRadius U ℓ) -
        SU2StapledNormalizer4D.peak (a * SU2StapledNormalizer4D.pathRadius U ℓ) := by
  rw [SU2StapledNormalizer4D.normalizer_eq U ℓ hr a]
  unfold SU2StapledNormalizer4D.peak
  ring

end PairMean

/-! ## Section 4. The paths, the link action and the normaliser at a field of the carrier -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The link action of the plaquette function of the carrier at the image of a field of the
    group and the image of a member is the link action of the character of the group. -/
theorem stapledLinkAct_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (w : G) :
    stapledLinkAct (matrixPlaq L) a (fun e ↦ carrierOnto L (U e)) ℓ (carrierOnto L w) =
      stapledLinkAct (charPlaq G L.carrier.rep) a U ℓ w := by
  simp only [stapledLinkAct_def]
  refine congrArg (fun t : ℝ ↦ a / 192 * t)
    (Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [stapledPathHolonomy_carrierOnto, ← map_inv, ← map_mul]
  rfl

/-- The normaliser of the stapled kernel at the image of a field of the group is the
    normaliser of the group with its character. -/
theorem stapledLinkNorm_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    stapledLinkNorm (carrierRange L) (matrixPlaq L) a (fun e ↦ carrierOnto L (U e)) ℓ =
      stapledLinkNorm G (charPlaq G L.carrier.rep) a U ℓ := by
  unfold stapledLinkNorm
  have hmp : Measure.map (carrierOnto L) (probHaar G) = probHaar (carrierRange L) :=
    probHaar_map_carrierOnto L
  have hf_c : Continuous (fun u : carrierRange L ↦
      Real.exp (stapledLinkAct (matrixPlaq L) a (fun e ↦ carrierOnto L (U e)) ℓ u)) := by
    simp_rw [stapledLinkAct_def]
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
        (continuous_matrixPlaq L).comp (continuous_const.mul continuous_id)))
  have hsm : AEStronglyMeasurable
      (fun u : carrierRange L ↦
        Real.exp (stapledLinkAct (matrixPlaq L) a (fun e ↦ carrierOnto L (U e)) ℓ u))
      (Measure.map (carrierOnto L) (probHaar G)) := by
    rw [hmp]
    exact hf_c.measurable.aestronglyMeasurable
  have him := integral_map (continuous_carrierOnto L).measurable.aemeasurable hsm
  rw [hmp] at him
  exact him.trans (integral_congr_ae (Filter.Eventually.of_forall fun w ↦
    congrArg Real.exp (stapledLinkAct_carrierOnto L a U ℓ w)))

/-- The mean over the pairs of the paths at the image of a field of the group, with the
    plaquette function of the carrier, is the mean of the group with its character. -/
theorem pathPairMean_carrierOnto (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    pathPairMean (matrixPlaq L) (fun e ↦ carrierOnto L (U e)) ℓ =
      pathPairMean (charPlaq G L.carrier.rep) U ℓ := by
  unfold pathPairMean
  refine congrArg (fun t : ℝ ↦ 1 / 192 ^ 2 * t) ?_
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦
    Finset.sum_congr rfl fun η' _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [stapledPathHolonomy_carrierOnto, stapledPathHolonomy_carrierOnto, ← map_inv, ← map_mul]
  rfl

/-- The radius of the paths of a coarse link at a field of the carrier: the root of half the
    mean over the pairs of the paths with the plaquette function of the carrier. -/
def rangePathRadius (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) : ℝ :=
  Real.sqrt (pathPairMean (matrixPlaq L) U ℓ / 2)

theorem rangePathRadius_nonneg (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) : 0 ≤ rangePathRadius L U ℓ :=
  Real.sqrt_nonneg _

/-- The radius of the paths is at least `1 / 2` where the mean over the pairs of the paths is
    at least `1 / 2`. -/
theorem rangePathRadius_ge_half (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (h : 1 / 2 ≤ pathPairMean (matrixPlaq L) U ℓ) : 1 / 2 ≤ rangePathRadius L U ℓ := by
  unfold rangePathRadius
  have h1 : (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h1]
  refine Real.sqrt_le_sqrt ?_
  have h2 : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  rw [h2]
  linarith

/-- For SU(2), at the image of a field of the group the radius of the paths of the carrier is
    `pathRadius`. -/
theorem su2_rangePathRadius_carrierOnto {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → SU2Group)
    (ℓ : Link4D Nc) :
    rangePathRadius su2IsCompactConnectedSimpleLieGroup
        (fun e ↦ carrierOnto su2IsCompactConnectedSimpleLieGroup (U e)) ℓ =
      SU2StapledNormalizer4D.pathRadius U ℓ := by
  have h : pathPairMean (matrixPlaq su2IsCompactConnectedSimpleLieGroup)
      (fun e ↦ carrierOnto su2IsCompactConnectedSimpleLieGroup (U e)) ℓ =
      pathPairMean (charPlaq SU2Group su2FundRep) U ℓ :=
    pathPairMean_carrierOnto su2IsCompactConnectedSimpleLieGroup U ℓ
  unfold rangePathRadius
  rw [h, ← su2_pathRadius_sq, Real.sqrt_sq (SU2StapledNormalizer4D.radius_nonneg U ℓ)]

/-- For SU(2), at the image of a field of the group with a positive radius of the paths: the
    logarithm of the normaliser of the stapled kernel of the carrier is
    `2 (a r) - peak (a r)`, `r` the radius `pathRadius` of the field of the group. -/
theorem su2_log_stapledLinkNorm_carrierOnto {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → SU2Group)
    (ℓ : Link4D Nc) (hr : 0 < SU2StapledNormalizer4D.pathRadius U ℓ) (a : ℝ) :
    Real.log (stapledLinkNorm (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (matrixPlaq su2IsCompactConnectedSimpleLieGroup) a
        (fun e ↦ carrierOnto su2IsCompactConnectedSimpleLieGroup (U e)) ℓ) =
      2 * (a * SU2StapledNormalizer4D.pathRadius U ℓ) -
        SU2StapledNormalizer4D.peak (a * SU2StapledNormalizer4D.pathRadius U ℓ) := by
  have hnorm : stapledLinkNorm (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (matrixPlaq su2IsCompactConnectedSimpleLieGroup) a
      (fun e ↦ carrierOnto su2IsCompactConnectedSimpleLieGroup (U e)) ℓ =
      stapledLinkNorm SU2Group (charPlaq SU2Group su2FundRep) a U ℓ :=
    stapledLinkNorm_carrierOnto su2IsCompactConnectedSimpleLieGroup a U ℓ
  rw [hnorm]
  exact su2_log_stapledLinkNorm U ℓ hr a

/-- The same with the radius of the paths of the carrier. -/
theorem su2_log_stapledLinkNorm_carrierOnto_range {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc)
    (hr : 0 < rangePathRadius su2IsCompactConnectedSimpleLieGroup
      (fun e ↦ carrierOnto su2IsCompactConnectedSimpleLieGroup (U e)) ℓ) (a : ℝ) :
    Real.log (stapledLinkNorm (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (matrixPlaq su2IsCompactConnectedSimpleLieGroup) a
        (fun e ↦ carrierOnto su2IsCompactConnectedSimpleLieGroup (U e)) ℓ) =
      2 * (a * rangePathRadius su2IsCompactConnectedSimpleLieGroup
        (fun e ↦ carrierOnto su2IsCompactConnectedSimpleLieGroup (U e)) ℓ) -
        SU2StapledNormalizer4D.peak
          (a * rangePathRadius su2IsCompactConnectedSimpleLieGroup
            (fun e ↦ carrierOnto su2IsCompactConnectedSimpleLieGroup (U e)) ℓ) := by
  rw [su2_rangePathRadius_carrierOnto U ℓ] at hr ⊢
  exact su2_log_stapledLinkNorm_carrierOnto U ℓ hr a

/-- **THE NORMALISER OF SU(2) AT A FIELD OF THE CARRIER, IN CLOSED FORM.** For every field of
    the matrix range of SU(2) with a positive radius of the paths and every sharpness `a`:
    the logarithm of the normaliser of the stapled kernel is `2 (a r) - peak (a r)`, `r` the
    radius of the paths. -/
theorem su2_log_stapledLinkNorm_range {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange su2IsCompactConnectedSimpleLieGroup) (ℓ : Link4D Nc)
    (hr : 0 < rangePathRadius su2IsCompactConnectedSimpleLieGroup U ℓ) (a : ℝ) :
    Real.log (stapledLinkNorm (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (matrixPlaq su2IsCompactConnectedSimpleLieGroup) a U ℓ) =
      2 * (a * rangePathRadius su2IsCompactConnectedSimpleLieGroup U ℓ) -
        SU2StapledNormalizer4D.peak
          (a * rangePathRadius su2IsCompactConnectedSimpleLieGroup U ℓ) := by
  obtain ⟨U', rfl⟩ : ∃ U' : Link4D Nf → SU2Group,
      (fun e ↦ carrierOnto su2IsCompactConnectedSimpleLieGroup (U' e)) = U := by
    choose U' hU' using fun e ↦ surjective_carrierOnto su2IsCompactConnectedSimpleLieGroup (U e)
    exact ⟨U', funext hU'⟩
  exact su2_log_stapledLinkNorm_carrierOnto_range U' ℓ hr a

/-! ## Section 5. The word of a stapled path and the word of a pair of paths -/

/-- The ten letters of the stapled path of a coarse link: the transverse path at its start,
    the two links along it, and the star of the transverse path at its end. -/
def fwdPathLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    List (ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) :=
  fwdTransLetters L Nc Nf V_bg (dblSite4D ℓ.1) η σ ++
    ([fwdLetter L Nc Nf V_bg ((blockSite4D ℓ.1 η : Site4D Nf), ℓ.2),
        fwdLetter L Nc Nf V_bg (shiftSite4D (blockSite4D ℓ.1 η : Site4D Nf) ℓ.2, ℓ.2)] ++
      adjTransLetters L Nc Nf V_bg (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)

/-- **THE WORD OF A STAPLED PATH.** At a real chart point the word of the ten letters of a
    path is the stapled path of the matrices of the links of the chart field. -/
theorem chartWordVal_fwdPathLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    chartWordVal (fwdPathLetters L Nc Nf V_bg ℓ η σ) (fun i ↦ (x i : ℂ)) =
      stapledPathStar (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ η σ := by
  unfold fwdPathLetters stapledPathStar
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_fwdTransLetters L Nc Nf V_bg x,
    chartWordVal_adjTransLetters L Nc Nf V_bg x, chartWordVal_cons, chartWordVal_cons,
    chartWordVal_nil, chartLetterVal_fwdLetter L Nc Nf V_bg x,
    chartLetterVal_fwdLetter L Nc Nf V_bg x, Matrix.mul_one]
  exact (Matrix.mul_assoc _ _ _).symm

/-- The twenty-one letters of a pair of paths: the word of the star of the first path with
    the unit as its constant letter, and the word of the second path. -/
def pairLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)) :
    List (ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) :=
  pathLetters L Nc Nf V_bg ℓ η σ 1 ++ fwdPathLetters L Nc Nf V_bg ℓ η' σ'

theorem length_pairLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)) :
    (pairLetters L Nc Nf V_bg ℓ η σ η' σ').length = 21 := by
  unfold pairLetters pathLetters fwdPathLetters fwdTransLetters adjTransLetters
  rfl

/-- **THE WORD OF A PAIR OF PATHS.** At a real chart point the word of a pair of paths is the
    star of the first stapled path of the matrices of the links of the chart field times the
    second. -/
theorem chartWordVal_pairLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool)
    (σ' : Equiv.Perm (Fin 4)) :
    chartWordVal (pairLetters L Nc Nf V_bg ℓ η σ η' σ') (fun i ↦ (x i : ℂ)) =
      star (stapledPathStar (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ η σ) *
      stapledPathStar (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ η' σ' := by
  have h1 : (((1 : carrierRange L).1.1) : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 1 := rfl
  unfold pairLetters
  rw [chartWordVal_append, chartWordVal_pathLetters, chartWordVal_fwdPathLetters, h1,
    Matrix.mul_one]

/-- **A PAIR OF PATHS IS THE REAL PART OF THE TRACE OF A WORD OF TWENTY-ONE LETTERS.** At
    every background and every real chart point: the plaquette function of the inverse of one
    stapled path of the chart field times another is the real part of the trace of the word of
    the pair at the complexified point. -/
theorem matrixPlaq_pair_eq_re_chartWordTrace (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool)
    (σ' : Equiv.Perm (Fin 4)) :
    matrixPlaq L ((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg x) ℓ η σ)⁻¹ *
        stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg x) ℓ η' σ') =
      (chartWordTrace (pairLetters L Nc Nf V_bg ℓ η σ η' σ') (fun i ↦ (x i : ℂ))).re := by
  unfold chartWordTrace
  rw [chartWordVal_pairLetters,
    ← matrix_stapledPathHolonomy L (blockFibreGroupField L Nc Nf V_bg x) ℓ η' σ',
    ← matrix_stapledPath_inv_mul L (blockFibreGroupField L Nc Nf V_bg x) ℓ η σ
      (stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg x) ℓ η' σ')]
  rfl

/-- The mean over the pairs of the paths of a coarse link, as a function on the complexified
    chart: the mean of the traces of the words of the pairs. -/
def pairMeanHol (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) : ℂ :=
  ((1 / 192 ^ 2 : ℝ) : ℂ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
      chartWordTrace (pairLetters L Nc Nf V_bg ℓ η σ η' σ') y

/-- **THE MEAN OVER THE PAIRS OF THE PATHS OF THE CHART FIELD.** With the plaquette function
    of the carrier, the mean over the pairs of the paths of the chart field at a real chart
    point is the real part of `pairMeanHol` at the complexified point. -/
theorem pathPairMean_chartField_eq_re (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg x) ℓ =
      (pairMeanHol L Nc Nf V_bg ℓ (fun i ↦ (x i : ℂ))).re := by
  unfold pathPairMean pairMeanHol
  rw [Complex.re_ofReal_mul]
  simp only [Complex.re_sum]
  refine congrArg (fun t : ℝ ↦ 1 / 192 ^ 2 * t) ?_
  exact Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦
    Finset.sum_congr rfl fun η' _ ↦ Finset.sum_congr rfl fun σ' _ ↦
      matrixPlaq_pair_eq_re_chartWordTrace L Nc Nf V_bg x ℓ η σ η' σ'

/-- At a real chart point `pairMeanHol` is real. -/
theorem pairMeanHol_ofReal_im (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    (pairMeanHol L Nc Nf V_bg ℓ (fun i ↦ (x i : ℂ))).im = 0 := by
  have hterm : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool)
      (σ' : Equiv.Perm (Fin 4)),
      chartWordTrace (pairLetters L Nc Nf V_bg ℓ η σ η' σ') (fun i ↦ (x i : ℂ)) =
        Matrix.trace
          (star (stapledPathStar (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
            Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ η σ) *
          stapledPathStar (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
            Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ η' σ') := fun η σ η' σ' ↦ by
    unfold chartWordTrace
    rw [chartWordVal_pairLetters]
  unfold pairMeanHol
  simp only [hterm]
  rw [Complex.im_ofReal_mul, im_sum_trace_star_mul (faceOffsets4D ℓ.2) Finset.univ
    (fun η σ ↦ stapledPathStar (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ η σ), mul_zero]

/-- With the plaquette function of the carrier, the mean over the pairs of the paths of the
    chart field at a real chart point is `pairMeanHol` at the complexified point. -/
theorem pairMeanHol_ofReal (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    pairMeanHol L Nc Nf V_bg ℓ (fun i ↦ (x i : ℂ)) =
      ((pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg x) ℓ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, pathPairMean_chartField_eq_re]
  · rw [Complex.ofReal_im, pairMeanHol_ofReal_im]

/-! ## Section 6. The gauge of the links and the bound of the mean over the pairs -/

/-- The gauge of the links at a point of the complexified chart: the greatest norm of the
    complexified chart vector of a link. -/
def linkGauge (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (y : Fin (blockFibreDim L Nc Nf) → ℂ) : ℝ :=
  ‖fun e : Link4D Nf ↦ cplxExt (chartVecLin L Nc Nf e) y‖

theorem linkGauge_nonneg (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (y : Fin (blockFibreDim L Nc Nf) → ℂ) :
    0 ≤ linkGauge L Nc Nf y :=
  norm_nonneg _

/-- The gauge of the links is absolutely homogeneous. -/
theorem linkGauge_smul (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (z : ℂ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) :
    linkGauge L Nc Nf (z • y) = ‖z‖ * linkGauge L Nc Nf y := by
  unfold linkGauge
  have e : (fun e : Link4D Nf ↦ cplxExt (chartVecLin L Nc Nf e) (z • y)) =
      z • fun e : Link4D Nf ↦ cplxExt (chartVecLin L Nc Nf e) y := by
    funext e
    rw [Pi.smul_apply, map_smul]
  rw [e, norm_smul]

/-- The gauge of the links is subadditive. -/
theorem linkGauge_add_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (y y' : Fin (blockFibreDim L Nc Nf) → ℂ) :
    linkGauge L Nc Nf (y + y') ≤ linkGauge L Nc Nf y + linkGauge L Nc Nf y' := by
  unfold linkGauge
  have e : (fun e : Link4D Nf ↦ cplxExt (chartVecLin L Nc Nf e) (y + y')) =
      (fun e : Link4D Nf ↦ cplxExt (chartVecLin L Nc Nf e) y) +
        fun e : Link4D Nf ↦ cplxExt (chartVecLin L Nc Nf e) y' := by
    funext e
    rw [Pi.add_apply, map_add]
  rw [e]
  exact norm_add_le _ _

/-- On the box of the radius `r` the gauge of the links is at most `sqrt m r`, `m` the
    dimension of the Lie algebra. -/
theorem linkGauge_ofReal_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r := by
  unfold linkGauge
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr0)).mpr fun e ↦ ?_
  change ‖cplxExt (chartVecLin L Nc Nf e) (fun i ↦ (x i : ℂ))‖ ≤ _
  rw [cplxExt_ofReal, norm_chartVecLin]
  exact norm_blockFibreEuclField_le L Nc Nf x hr0 hx e

/-- A letter with unitary constant matrices whose exponent at `y` is at most the gauge of the
    links at `y`. -/
abbrev LinkLetter (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (y : Fin (blockFibreDim L Nc Nf) → ℂ)
    (l : ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) : Prop :=
  UnitaryLetter l ∧ ‖l.X y‖ ≤ linkGauge L Nc Nf y

theorem linkLetter_oneLetter (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (y : Fin (blockFibreDim L Nc Nf) → ℂ) :
    LinkLetter L Nc Nf y oneLetter :=
  ⟨⟨(Matrix.unitaryGroup (Fin L.repDim) ℂ).one_mem,
      (Matrix.unitaryGroup (Fin L.repDim) ℂ).one_mem⟩,
    (norm_X_oneLetter y).le.trans (linkGauge_nonneg L Nc Nf y)⟩

theorem linkLetter_constLetter (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (y : Fin (blockFibreDim L Nc Nf) → ℂ)
    (v : carrierRange L) : LinkLetter L Nc Nf y (constLetter v.1.1) :=
  ⟨⟨v.1.2, (Matrix.unitaryGroup (Fin L.repDim) ℂ).one_mem⟩,
    (norm_X_constLetter v.1.1 y).le.trans (linkGauge_nonneg L Nc Nf y)⟩

theorem linkLetter_fwdLetter (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (e : Link4D Nf) :
    LinkLetter L Nc Nf y (fwdLetter L Nc Nf V_bg e) :=
  ⟨⟨(V_bg e).1.2, (Matrix.unitaryGroup (Fin L.repDim) ℂ).one_mem⟩,
    norm_le_pi_norm (fun e : Link4D Nf ↦ cplxExt (chartVecLin L Nc Nf e) y) e⟩

theorem linkLetter_adjLetter (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (e : Link4D Nf) :
    LinkLetter L Nc Nf y (adjLetter L Nc Nf V_bg e) := by
  refine ⟨⟨(Matrix.unitaryGroup (Fin L.repDim) ℂ).one_mem, ((V_bg e).1⁻¹).2⟩, ?_⟩
  change ‖(-cplxExt (chartVecLin L Nc Nf e)) y‖ ≤ linkGauge L Nc Nf y
  rw [_root_.neg_apply, norm_neg]
  exact norm_le_pi_norm (fun e : Link4D Nf ↦ cplxExt (chartVecLin L Nc Nf e) y) e

theorem linkLetter_condFwdLetter (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (z : Site4D Nf) (ν : Fin 4) (b : Bool) :
    LinkLetter L Nc Nf y (condFwdLetter L Nc Nf V_bg z ν b) := by
  cases b
  · exact linkLetter_oneLetter L Nc Nf y
  · exact linkLetter_fwdLetter L Nc Nf V_bg y (z, ν)

theorem linkLetter_condAdjLetter (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (z : Site4D Nf) (ν : Fin 4) (b : Bool) :
    LinkLetter L Nc Nf y (condAdjLetter L Nc Nf V_bg z ν b) := by
  cases b
  · exact linkLetter_oneLetter L Nc Nf y
  · exact linkLetter_adjLetter L Nc Nf V_bg y (z, ν)

theorem linkLetter_fwdTransLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (y : Fin (blockFibreDim L Nc Nf) → ℂ)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    ∀ l ∈ fwdTransLetters L Nc Nf V_bg z η σ, LinkLetter L Nc Nf y l := by
  unfold fwdTransLetters
  exact List.forall_mem_cons.mpr ⟨linkLetter_condFwdLetter L Nc Nf V_bg y _ _ _,
    List.forall_mem_cons.mpr ⟨linkLetter_condFwdLetter L Nc Nf V_bg y _ _ _,
      List.forall_mem_cons.mpr ⟨linkLetter_condFwdLetter L Nc Nf V_bg y _ _ _,
        List.forall_mem_cons.mpr ⟨linkLetter_condFwdLetter L Nc Nf V_bg y _ _ _,
          fun _ h ↦ by simp at h⟩⟩⟩⟩

theorem linkLetter_adjTransLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (y : Fin (blockFibreDim L Nc Nf) → ℂ)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    ∀ l ∈ adjTransLetters L Nc Nf V_bg z η σ, LinkLetter L Nc Nf y l := by
  unfold adjTransLetters
  exact List.forall_mem_cons.mpr ⟨linkLetter_condAdjLetter L Nc Nf V_bg y _ _ _,
    List.forall_mem_cons.mpr ⟨linkLetter_condAdjLetter L Nc Nf V_bg y _ _ _,
      List.forall_mem_cons.mpr ⟨linkLetter_condAdjLetter L Nc Nf V_bg y _ _ _,
        List.forall_mem_cons.mpr ⟨linkLetter_condAdjLetter L Nc Nf V_bg y _ _ _,
          fun _ h ↦ by simp at h⟩⟩⟩⟩

theorem linkLetter_pathLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (y : Fin (blockFibreDim L Nc Nf) → ℂ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) :
    ∀ l ∈ pathLetters L Nc Nf V_bg ℓ η σ v, LinkLetter L Nc Nf y l := by
  unfold pathLetters
  exact List.forall_mem_append.mpr ⟨linkLetter_fwdTransLetters L Nc Nf V_bg y _ η σ,
    List.forall_mem_append.mpr
      ⟨List.forall_mem_cons.mpr ⟨linkLetter_adjLetter L Nc Nf V_bg y _,
          List.forall_mem_cons.mpr ⟨linkLetter_adjLetter L Nc Nf V_bg y _,
            fun _ h ↦ by simp at h⟩⟩,
        List.forall_mem_append.mpr ⟨linkLetter_adjTransLetters L Nc Nf V_bg y _ η σ,
          List.forall_mem_cons.mpr ⟨linkLetter_constLetter L Nc Nf y v,
            fun _ h ↦ by simp at h⟩⟩⟩⟩

theorem linkLetter_fwdPathLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (y : Fin (blockFibreDim L Nc Nf) → ℂ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    ∀ l ∈ fwdPathLetters L Nc Nf V_bg ℓ η σ, LinkLetter L Nc Nf y l := by
  unfold fwdPathLetters
  exact List.forall_mem_append.mpr ⟨linkLetter_fwdTransLetters L Nc Nf V_bg y _ η σ,
    List.forall_mem_append.mpr
      ⟨List.forall_mem_cons.mpr ⟨linkLetter_fwdLetter L Nc Nf V_bg y _,
          List.forall_mem_cons.mpr ⟨linkLetter_fwdLetter L Nc Nf V_bg y _,
            fun _ h ↦ by simp at h⟩⟩,
        linkLetter_adjTransLetters L Nc Nf V_bg y _ η σ⟩⟩

theorem linkLetter_pairLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (y : Fin (blockFibreDim L Nc Nf) → ℂ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool)
    (σ' : Equiv.Perm (Fin 4)) :
    ∀ l ∈ pairLetters L Nc Nf V_bg ℓ η σ η' σ', LinkLetter L Nc Nf y l := by
  unfold pairLetters
  exact List.forall_mem_append.mpr ⟨linkLetter_pathLetters L Nc Nf V_bg y ℓ η σ 1,
    linkLetter_fwdPathLetters L Nc Nf V_bg y ℓ η' σ'⟩

/-- The bound of the trace of the word of a pair of paths, and of the mean over the pairs,
    where the gauge of the links is at most `1 / 42`. -/
def pairBound (d : ℕ) : ℝ := traceNorm d * (3 * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖)

/-- The bound of the mean over the pairs is six times the dimension of the carrier. -/
theorem pairBound_eq (d : ℕ) : pairBound d = 6 * (d : ℝ) := by
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ = Real.sqrt (d : ℝ) := by
    rw [← frobNorm_eq_frob, frobNorm_one]
  have h2 : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg d)
  unfold pairBound traceNorm
  rw [h1]
  calc 2 * Real.sqrt (d : ℝ) * (3 * Real.sqrt (d : ℝ))
      = 6 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by ring
    _ = 6 * (d : ℝ) := by rw [h2]

/-- Where the gauge of the links is at most `1 / 42` the trace of the word of a pair of paths
    is at most `pairBound`. -/
theorem norm_pairWordTrace_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4))
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (hy : linkGauge L Nc Nf y ≤ 1 / 42) :
    ‖chartWordTrace (pairLetters L Nc Nf V_bg ℓ η σ η' σ') y‖ ≤ pairBound L.repDim := by
  have hg0 : 0 ≤ linkGauge L Nc Nf y := linkGauge_nonneg L Nc Nf y
  have hl := linkLetter_pairLetters L Nc Nf V_bg y ℓ η σ η' σ'
  have h := norm_chartWordTrace_le_of_unitary (pairLetters L Nc Nf V_bg ℓ η σ η' σ')
    (fun l hl' ↦ (hl l hl').1) y hg0 (hy.trans (by norm_num)) (fun l hl' ↦ (hl l hl').2)
  rw [length_pairLetters] at h
  have hpow : (1 + 2 * linkGauge L Nc Nf y) ^ 21 ≤ 3 := by
    have h1 : 1 + 2 * linkGauge L Nc Nf y ≤ 22 / 21 := by linarith
    have h2 : (1 + 2 * linkGauge L Nc Nf y) ^ 21 ≤ (22 / 21 : ℝ) ^ 21 :=
      pow_le_pow_left₀ (by linarith) h1 21
    exact h2.trans (by norm_num)
  refine h.trans ?_
  unfold pairBound
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    (traceNorm_nonneg _)

/-- **THE BOUND OF THE MEAN OVER THE PAIRS ON THE GAUGE BALL.** Where the gauge of the links
    is at most `1 / 42`, `pairMeanHol` is at most `pairBound` in size. -/
theorem norm_pairMeanHol_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) (hy : linkGauge L Nc Nf y ≤ 1 / 42) :
    ‖pairMeanHol L Nc Nf V_bg ℓ y‖ ≤ pairBound L.repDim := by
  unfold pairMeanHol
  exact norm_pairAverage_le ℓ.2 _ fun η σ η' σ' ↦
    norm_pairWordTrace_le L Nc Nf V_bg ℓ η σ η' σ' y hy

/-- `pairMeanHol` is differentiable on the complexified chart. -/
theorem differentiable_pairMeanHol (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) :
    Differentiable ℂ (pairMeanHol L Nc Nf V_bg ℓ) := by
  intro y
  unfold pairMeanHol
  exact (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun η _ ↦
    DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.fun_sum fun η' _ ↦
      DifferentiableAt.fun_sum fun σ' _ ↦ differentiable_chartWordTrace _ y)

/-- The complexified point of the centre of the chart is the centre. -/
theorem ofReal_zero_chart {D : ℕ} :
    (fun i ↦ (((0 : Fin D → ℝ) i : ℝ) : ℂ)) = (0 : Fin D → ℂ) := by
  funext i
  rw [Pi.zero_apply, Pi.zero_apply, Complex.ofReal_zero]

/-- **THE MEAN OVER THE PAIRS OF THE PATHS MOVES LITTLE ON THE BOX.** For `ρ ≥ 2` and a chart
    point `x` of the box of the radius `r` with `ρ (sqrt m r) ≤ 1 / 42`: the mean over the
    pairs of the paths of the chart field at `x` is within `2 pairBound / ρ` of the mean at
    the centre of the chart. -/
theorem abs_pathPairMean_chartField_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) {ρ r : ℝ} (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r)
    (hρr : ρ * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 42)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg x) ℓ -
        pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ| ≤
      2 * pairBound L.repDim / ρ := by
  have hg := linkGauge_ofReal_le L Nc Nf hr0 x hx
  have h0 : linkGauge L Nc Nf (0 : Fin (blockFibreDim L Nc Nf) → ℂ) = 0 :=
    gauge_zero (linkGauge_smul L Nc Nf)
  have hxv : linkGauge L Nc Nf (0 : Fin (blockFibreDim L Nc Nf) → ℂ) +
      ρ * linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤ 1 / 42 := by
    rw [h0, zero_add]
    exact (mul_le_mul_of_nonneg_left hg (by linarith)).trans hρr
  have key := norm_sub_le_of_gauge (W := pairMeanHol L Nc Nf V_bg ℓ)
    (N := linkGauge L Nc Nf) (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf)
    (linkGauge_add_le L Nc Nf) (r₀ := 1 / 42) (M := pairBound L.repDim)
    (fun y _ ↦ differentiable_pairMeanHol L Nc Nf V_bg ℓ y)
    (fun y hy ↦ norm_pairMeanHol_le L Nc Nf V_bg ℓ y hy) hρ 0 (fun i ↦ (x i : ℂ)) hxv
  rw [zero_add] at key
  rw [pathPairMean_chartField_eq_re L Nc Nf V_bg ℓ x,
    pathPairMean_chartField_eq_re L Nc Nf V_bg ℓ 0, ofReal_zero_chart, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans key

/-- **THE NORMALISER OF SU(2) AT THE CHART FIELD, IN CLOSED FORM, WITH THE RADIUS AT LEAST ONE
    HALF.** For SU(2) in its carrier, a background whose mean over the pairs of the paths of a
    coarse link is at least `1`, and a chart point `x` of the box of the radius `r` with
    `48 (sqrt m r) ≤ 1 / 42`: the radius of the paths of the chart field at `x` is at least
    `1 / 2`, and at every sharpness `a` the logarithm of the normaliser of the stapled kernel
    is `2 (a ρ) - peak (a ρ)`, `ρ` that radius. -/
theorem su2_log_stapledLinkNorm_chartField (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange su2IsCompactConnectedSimpleLieGroup) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2IsCompactConnectedSimpleLieGroup)
      (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg 0) ℓ)
    {r : ℝ} (hr0 : 0 ≤ r)
    (hr : 48 * (Real.sqrt (blockFibreLieDim su2IsCompactConnectedSimpleLieGroup : ℝ) * r) ≤
      1 / 42)
    (x : Fin (blockFibreDim su2IsCompactConnectedSimpleLieGroup Nc Nf) → ℝ)
    (hx : ∀ j, |x j| ≤ r) (a : ℝ) :
    1 / 2 ≤ rangePathRadius su2IsCompactConnectedSimpleLieGroup
        (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg x) ℓ ∧
      Real.log (stapledLinkNorm (carrierRange su2IsCompactConnectedSimpleLieGroup)
          (matrixPlaq su2IsCompactConnectedSimpleLieGroup) a
          (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg x) ℓ) =
        2 * (a * rangePathRadius su2IsCompactConnectedSimpleLieGroup
          (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg x) ℓ) -
          SU2StapledNormalizer4D.peak
            (a * rangePathRadius su2IsCompactConnectedSimpleLieGroup
              (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg x) ℓ) := by
  have hd := abs_pathPairMean_chartField_sub_le su2IsCompactConnectedSimpleLieGroup Nc Nf
    V_bg ℓ (ρ := 48) (by norm_num) hr0 hr x hx
  have hb : pairBound su2IsCompactConnectedSimpleLieGroup.repDim = 12 := by
    rw [pairBound_eq]
    change (6 : ℝ) * ((2 : ℕ) : ℝ) = 12
    norm_num
  rw [hb] at hd
  have hd2 := (abs_le.mp hd).1
  have hmean : 1 / 2 ≤ pathPairMean (matrixPlaq su2IsCompactConnectedSimpleLieGroup)
      (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg x) ℓ := by
    have h48 : (2 : ℝ) * 12 / 48 = 1 / 2 := by norm_num
    rw [h48] at hd2
    linarith
  have hrad := rangePathRadius_ge_half su2IsCompactConnectedSimpleLieGroup
    (blockFibreGroupField su2IsCompactConnectedSimpleLieGroup Nc Nf V_bg x) ℓ hmean
  exact ⟨hrad, su2_log_stapledLinkNorm_range _ ℓ (by linarith) a⟩

end Lattice

end

end Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
