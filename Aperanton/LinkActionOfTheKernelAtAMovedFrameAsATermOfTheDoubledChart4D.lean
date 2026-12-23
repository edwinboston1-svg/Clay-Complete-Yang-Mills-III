/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D
import Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D

/-!
# The link action of the kernel at a moved frame as a term of the doubled chart

Namespace
`Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`stapledLinkAct` with the plaquette function `matrixPlaq L` of the carrier at the chart field
`blockFibreGroupField` of a background that is itself the chart field of a background at a
real chart vector (the frame moved by that vector); the letters and the words of the paths of
a coarse link (root 2104), the letters of a link at a moved frame and the letters of the
doubled chart (root 2170), the gauge of the links (root 2109), the mask of a chart vector by
the two blocks of a coarse link (root 2166), the four real functionals of a term (root 2175).

## What it proves

1. `hasDerivAt_re_ray`, `re_fderiv_zero_congr_fun`: two terms with one real part on a real
   ray have one real linear part along it. `reTaylor2_eq`, `reRay_eq`, `reDefect_eq`: the
   real functionals of root 2175 in the values of the term at real chart vectors and its real
   linear part.
2. `chartWordTrace_append_const` and its linearity in the constant matrix;
   `norm_doubledWordTrace_const_le`: the trace of a word of letters of a doubled chart
   followed by a constant letter `A` is at most `traceNorm d (2 ^ length ‖A‖)` where
   `N D + N w ≤ 1 / 2`; `norm_pathAverage_le`.
3. `chartLetterVal_condFwdLetter_moved`, `chartLetterVal_condAdjLetter_moved`,
   `dblFwdTrans`, `dblAdjTrans`, `dblPathCore` (twenty letters), `length_dblPathCore`,
   `chartWordVal_pathLetters_moved`: THE WORD OF A PATH OF A COARSE LINK AT A MOVED FRAME IS
   THE WORD `dblPathCore` OF THE DOUBLED CHART TIMES THE MATRIX OF THE COARSE VALUE;
   `doubledLetter_dblPathCore`.
4. `dblPathTerm` (the path term with a constant matrix `A` in the place of the coarse value),
   `differentiable_dblPathTerm`, `norm_dblPathTerm_le` (`pathDblBound L ‖A‖` where
   `linkGauge D + linkGauge w ≤ 1 / 2`, `pathDblBound L = traceNorm d 2 ^ 20`),
   `dblPathTerm_sub`, `dblPathTerm_add_sub_two`, `chartWordTrace_pathLetters_moved`.
5. `linkActHol` (the link action at a background as a function on the complexified chart),
   `differentiable_linkActHol`, `re_linkActHol_ofReal`, `fderiv_linkActHol_zero`,
   `re_fderiv_linkActHol_zero` (its real linear part is `linkActLinear` of root 2104),
   `reDefect_linkActHol` (its real defect is `linkActDefect` of root 2104).
6. `dblLinkAct` (the link action at a moved frame on the doubled chart, with a constant
   matrix), `dblLinkAct_ofReal_move`, `differentiable_dblLinkAct`, `norm_dblLinkAct_le`
   (`|a| (pathDblBound L ‖A‖)`), `dblLinkAct_sub`, `dblLinkAct_add_sub_two`,
   `stapledLinkAct_moved_eq_re`.
7. THE MOVE IS READ AT THE TWO BLOCKS OF THE COARSE LINK: `blockFibreGroupField_congr_bg`,
   `reVal_dblLinkAct_mask`, `re_fderiv_dblLinkAct_mask`, `reTaylor2_dblLinkAct_mask`,
   `reDefect_dblLinkAct_mask`: at the move masked by the two blocks of the coarse link, the
   value, the real linear part, the remainder of the second order and the dilation defect of
   the slice of `dblLinkAct` are those of the link action at the moved frame:
   `stapledLinkAct`, `linkActLinear` and `linkActDefect` at the background
   `blockFibreGroupField L Nc Nf V_bg dv`.

## The fields it works towards

The local terms `u±`, `u2`, `δ±`, `φ₂` of `LocalStepData` (root 2164) for the link actions of
the active coarse links of the regional chart potential, by the bounds of root 2175 at the
gauge of the links: the move enters by its mask at the two blocks of the coarse link, whose
gauge is at most `sqrt m` times the root of the sum of the squares of the mask (root 2166).
Through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Every compact connected simple group `L`, every pair of lattices `Nc`, `Nf`, every
background, every coarse link, every real move and every real chart vector; sections 1 and 2
hold for every dimension and every term.
-/

set_option autoImplicit false

namespace Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.PuncturedPotentialsAtTwoCoarseFields4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open scoped Matrix.Norms.Frobenius
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
open Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D
open Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D
open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D

/-! ## Section 1. The real functionals of a term in its values and its real linear part -/

section Real

variable {D : ℕ}

/-- The derivative at the centre, along a real ray, of the real part of a term. -/
theorem hasDerivAt_re_ray {W : (Fin D → ℂ) → ℂ} (hW : DifferentiableAt ℂ W 0)
    (v : Fin D → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (W (fun i ↦ (((t • v) i : ℝ) : ℂ))).re)
      (fderiv ℂ W 0 (fun i ↦ (v i : ℂ))).re 0 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z • (fun i ↦ (v i : ℂ) : Fin D → ℂ))
      (fun i ↦ (v i : ℂ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (fun i ↦ (v i : ℂ) : Fin D → ℂ)
  have h2 : HasFDerivAt W (fderiv ℂ W 0) ((0 : ℂ) • (fun i ↦ (v i : ℂ) : Fin D → ℂ)) := by
    rw [zero_smul]
    exact hW.hasFDerivAt
  have h3 : HasDerivAt (fun z : ℂ ↦ W (z • (fun i ↦ (v i : ℂ) : Fin D → ℂ)))
      (fderiv ℂ W 0 (fun i ↦ (v i : ℂ))) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun z : ℂ ↦ z • (fun i ↦ (v i : ℂ) : Fin D → ℂ))
      (x := (0 : ℂ)) h2 h1
  have h3' : HasDerivAt (fun z : ℂ ↦ W (z • (fun i ↦ (v i : ℂ) : Fin D → ℂ)))
      (fderiv ℂ W 0 (fun i ↦ (v i : ℂ))) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact h3
  have h4 : HasDerivAt (fun t : ℝ ↦ W ((t : ℂ) • (fun i ↦ (v i : ℂ) : Fin D → ℂ)))
      (fderiv ℂ W 0 (fun i ↦ (v i : ℂ))) 0 := h3'.comp_ofReal
  have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  have e : (fun t : ℝ ↦ (W (fun i ↦ (((t • v) i : ℝ) : ℂ))).re) =
      (Complex.reCLM ∘ fun t : ℝ ↦ W ((t : ℂ) • (fun i ↦ (v i : ℂ) : Fin D → ℂ))) := by
    funext t
    rw [Function.comp_apply, ofReal_smul_chart]
    rfl
  rw [e]
  exact h5

/-- **Two terms with one real part on a real ray have one real linear part along it.** -/
theorem re_fderiv_zero_congr_fun {W W' : (Fin D → ℂ) → ℂ} (hW : DifferentiableAt ℂ W 0)
    (hW' : DifferentiableAt ℂ W' 0) (y : Fin D → ℝ)
    (h : ∀ t : ℝ, (W (fun i ↦ (((t • y) i : ℝ) : ℂ))).re =
      (W' (fun i ↦ (((t • y) i : ℝ) : ℂ))).re) :
    (fderiv ℂ W 0 (fun i ↦ (y i : ℂ))).re = (fderiv ℂ W' 0 (fun i ↦ (y i : ℂ))).re := by
  have e : (fun t : ℝ ↦ (W (fun i ↦ (((t • y) i : ℝ) : ℂ))).re) =
      fun t : ℝ ↦ (W' (fun i ↦ (((t • y) i : ℝ) : ℂ))).re := funext h
  have h1 := hasDerivAt_re_ray hW y
  rw [e] at h1
  exact h1.unique (hasDerivAt_re_ray hW' y)

/-- The real part of the remainder of the second order in the values and the real linear
    part. -/
theorem reTaylor2_eq (W : (Fin D → ℂ) → ℂ) (x : Fin D → ℝ) :
    reTaylor2 W x = reVal W x - reVal W 0 - (fderiv ℂ W 0 (fun i ↦ (x i : ℂ))).re := by
  unfold reTaylor2 reVal taylor2
  rw [Complex.sub_re, Complex.sub_re, ofReal_zero_chart]

/-- The real part of the dilation defect with no dial in the values. -/
theorem reRay_eq (W : (Fin D → ℂ) → ℂ) (μ : ℝ) (x : Fin D → ℝ) :
    reRay W μ x = reVal W (μ • x) - reVal W x := by
  unfold reRay reVal rayDefect
  rw [Complex.sub_re, ofReal_smul_chart]

/-- The real part of the dilation defect in the values and the real linear part. -/
theorem reDefect_eq (W : (Fin D → ℂ) → ℂ) (μ : ℝ) (x : Fin D → ℝ) :
    reDefect W μ x = reVal W (μ • x) - μ ^ 2 * reVal W x + (μ ^ 2 - 1) * reVal W 0 +
      μ * (μ - 1) * (fderiv ℂ W 0 (fun i ↦ (x i : ℂ))).re := by
  have e1 : ((μ : ℂ) ^ 2 * W (fun i ↦ (x i : ℂ))).re = μ ^ 2 * (W (fun i ↦ (x i : ℂ))).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have e2 : (((μ : ℂ) ^ 2 - 1) * W 0).re = (μ ^ 2 - 1) * (W 0).re := by
    have e : (μ : ℂ) ^ 2 - 1 = ((μ ^ 2 - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
  have e3 : ((μ : ℂ) * ((μ : ℂ) - 1) * fderiv ℂ W 0 (fun i ↦ (x i : ℂ))).re =
      μ * (μ - 1) * (fderiv ℂ W 0 (fun i ↦ (x i : ℂ))).re := by
    have e : (μ : ℂ) * ((μ : ℂ) - 1) = ((μ * (μ - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
  unfold reDefect reVal chartDefect
  rw [Complex.add_re, Complex.add_re, Complex.sub_re, e1, e2, e3, ofReal_smul_chart,
    ofReal_zero_chart]

end Real

/-! ## Section 2. Words with a constant last letter -/

section Abstract

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A finite sum of continuous linear functionals at a point. -/
theorem clm_sum_apply {ι : Type*} (s : Finset ι) (f : ι → E →L[ℂ] ℂ) (y : E) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  simp

/-- The trace of a word followed by a constant letter. -/
theorem chartWordTrace_append_const (ws : List (ChartLetter d E))
    (A : Matrix (Fin d) (Fin d) ℂ) (y : E) :
    chartWordTrace (ws ++ [constLetter A]) y = Matrix.trace (chartWordVal ws y * A) := by
  unfold chartWordTrace
  rw [chartWordVal_append, chartWordVal_cons, chartWordVal_nil, chartLetterVal_constLetter,
    Matrix.mul_one]

theorem chartWordTrace_append_const_sub (ws : List (ChartLetter d E))
    (A A' : Matrix (Fin d) (Fin d) ℂ) (y : E) :
    chartWordTrace (ws ++ [constLetter (A - A')]) y =
      chartWordTrace (ws ++ [constLetter A]) y - chartWordTrace (ws ++ [constLetter A']) y := by
  rw [chartWordTrace_append_const, chartWordTrace_append_const, chartWordTrace_append_const,
    Matrix.mul_sub, Matrix.trace_sub]

theorem chartWordTrace_append_const_add_sub_two (ws : List (ChartLetter d E))
    (A₁ A₂ A₀ : Matrix (Fin d) (Fin d) ℂ) (y : E) :
    chartWordTrace (ws ++ [constLetter (A₁ + A₂ - (2 : ℂ) • A₀)]) y =
      chartWordTrace (ws ++ [constLetter A₁]) y + chartWordTrace (ws ++ [constLetter A₂]) y -
        2 * chartWordTrace (ws ++ [constLetter A₀]) y := by
  rw [chartWordTrace_append_const, chartWordTrace_append_const, chartWordTrace_append_const,
    chartWordTrace_append_const, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- **The trace of a word of letters of a doubled chart followed by a constant letter**, where
    `N D + N w ≤ 1 / 2`: at most `traceNorm d (2 ^ length ‖A‖)`. -/
theorem norm_doubledWordTrace_const_le {N : E → ℝ} (hN0 : ∀ y : E, 0 ≤ N y)
    (w₂ : List (ChartLetter d (E × E))) (hw : ∀ l ∈ w₂, DoubledLetter N l)
    (A : Matrix (Fin d) (Fin d) ℂ) (D w : E) (h : N D + N w ≤ 1 / 2) :
    ‖chartWordTrace (w₂ ++ [constLetter A]) (D, w)‖ ≤ traceNorm d * (2 ^ w₂.length * ‖A‖) := by
  have hn0 : 0 ≤ N D + N w := add_nonneg (hN0 D) (hN0 w)
  have h1 := norm_chartWordVal_mul_le w₂ (fun l hl ↦ (hw l hl).1) (D, w) hn0 h
    (fun l hl ↦ (hw l hl).2 D w) A
  have hpow : (1 + 2 * (N D + N w)) ^ w₂.length ≤ 2 ^ w₂.length :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [chartWordTrace_append_const]
  exact (norm_trace_le_traceNorm _).trans (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))) (traceNorm_nonneg _))

/-- The two letters of the unit letter at a moved frame have the unit as their word. -/
theorem chartWordVal_movedLeft_oneLetter (D w : E) :
    chartWordVal (movedLeft (oneLetter : ChartLetter d E)) (D, w) = 1 := by
  rw [chartWordVal_movedLeft]
  change (1 : Matrix (Fin d) (Fin d) ℂ) *
      NormedSpace.exp ((0 : E →L[ℂ] Matrix (Fin d) (Fin d) ℂ) D) *
      NormedSpace.exp ((0 : E →L[ℂ] Matrix (Fin d) (Fin d) ℂ) w) * 1 = 1
  rw [_root_.zero_apply, _root_.zero_apply, NormedSpace.exp_zero, Matrix.mul_one,
    Matrix.mul_one, Matrix.mul_one]

theorem chartWordVal_movedRight_oneLetter (D w : E) :
    chartWordVal (movedRight (oneLetter : ChartLetter d E)) (D, w) = 1 := by
  rw [chartWordVal_movedRight]
  change (1 : Matrix (Fin d) (Fin d) ℂ) *
      NormedSpace.exp ((0 : E →L[ℂ] Matrix (Fin d) (Fin d) ℂ) w) *
      NormedSpace.exp ((0 : E →L[ℂ] Matrix (Fin d) (Fin d) ℂ) D) * 1 = 1
  rw [_root_.zero_apply, _root_.zero_apply, NormedSpace.exp_zero, Matrix.mul_one,
    Matrix.mul_one, Matrix.mul_one]

end Abstract

/-- A multiple `a / 192` of a sum over the 192 paths of a coarse link of complex numbers is at
    most `|a|` times a bound of its members. -/
theorem norm_pathAverage_le (ν : Fin 4) (f : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → ℂ)
    {B : ℝ} (hf : ∀ η σ, ‖f η σ‖ ≤ B) (a : ℝ) :
    ‖((a / 192 : ℝ) : ℂ) * ∑ η ∈ faceOffsets4D ν, ∑ σ : Equiv.Perm (Fin 4), f η σ‖ ≤
      |a| * B := by
  have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hS : ‖∑ η ∈ faceOffsets4D ν, ∑ σ : Equiv.Perm (Fin 4), f η σ‖ ≤ 192 * B := by
    have h1 : ‖∑ η ∈ faceOffsets4D ν, ∑ σ : Equiv.Perm (Fin 4), f η σ‖ ≤
        ∑ _η ∈ faceOffsets4D ν, ∑ _σ : Equiv.Perm (Fin 4), B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun σ _ ↦ hf η σ))
    have h2 : ∑ _η ∈ faceOffsets4D ν, ∑ _σ : Equiv.Perm (Fin 4), B = 192 * B := by
      simp only [Finset.sum_const, Finset.card_univ, hcard, card_faceOffsets4D, nsmul_eq_mul]
      push_cast
      ring
    rw [h2] at h1
    exact h1
  have ha : 0 ≤ |a| / 192 := div_nonneg (abs_nonneg a) (by norm_num)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  have h3 := mul_le_mul_of_nonneg_left hS ha
  have e : |a| / 192 * (192 * B) = |a| * B := by ring
  rw [e] at h3
  exact h3

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 3. The word of a path of a coarse link at a moved frame -/

/-- **The letter of a conditional step at a moved frame.** -/
theorem chartLetterVal_condFwdLetter_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (z : Site4D Nf) (ν : Fin 4) (b : Bool) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartLetterVal (condFwdLetter L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) z ν b) w =
      chartWordVal (movedLeft (condFwdLetter L Nc Nf V_bg z ν b))
        ((fun i ↦ (dv i : ℂ)), w) := by
  cases b
  · change chartLetterVal
        (oneLetter : ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) w =
      chartWordVal
        (movedLeft (oneLetter : ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)))
        ((fun i ↦ (dv i : ℂ)), w)
    rw [chartLetterVal_oneLetter, chartWordVal_movedLeft_oneLetter]
  · exact chartLetterVal_fwdLetter_moved L Nc Nf V_bg dv (z, ν) w

/-- **The letter of the adjoint of a conditional step at a moved frame.** -/
theorem chartLetterVal_condAdjLetter_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (z : Site4D Nf) (ν : Fin 4) (b : Bool) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartLetterVal (condAdjLetter L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) z ν b) w =
      chartWordVal (movedRight (condAdjLetter L Nc Nf V_bg z ν b))
        ((fun i ↦ (dv i : ℂ)), w) := by
  cases b
  · change chartLetterVal
        (oneLetter : ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) w =
      chartWordVal
        (movedRight (oneLetter : ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)))
        ((fun i ↦ (dv i : ℂ)), w)
    rw [chartLetterVal_oneLetter, chartWordVal_movedRight_oneLetter]
  · exact chartLetterVal_adjLetter_moved L Nc Nf V_bg dv (z, ν) w

/-- The eight letters, on the doubled chart, of the transverse path at a site. -/
def dblFwdTrans (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    List (ChartLetter L.repDim
      ((Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ))) :=
  movedLeft (condFwdLetter L Nc Nf V_bg z (σ 0) (η (σ 0))) ++
    (movedLeft (condFwdLetter L Nc Nf V_bg (condStepSite z (σ 0) (η (σ 0))) (σ 1)
        (η (σ 1))) ++
      (movedLeft (condFwdLetter L Nc Nf V_bg
          (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) ++
        movedLeft (condFwdLetter L Nc Nf V_bg
          (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
            (η (σ 2))) (σ 3) (η (σ 3)))))

/-- The eight letters, on the doubled chart, of the star of the transverse path at a site. -/
def dblAdjTrans (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    List (ChartLetter L.repDim
      ((Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ))) :=
  movedRight (condAdjLetter L Nc Nf V_bg
      (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
        (η (σ 2))) (σ 3) (η (σ 3))) ++
    (movedRight (condAdjLetter L Nc Nf V_bg
        (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) ++
      (movedRight (condAdjLetter L Nc Nf V_bg (condStepSite z (σ 0) (η (σ 0))) (σ 1)
          (η (σ 1))) ++
        movedRight (condAdjLetter L Nc Nf V_bg z (σ 0) (η (σ 0)))))

/-- The word of the transverse path at a moved frame is a word of the doubled chart. -/
theorem chartWordVal_fwdTransLetters_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
    (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordVal (fwdTransLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) z η σ) w =
      chartWordVal (dblFwdTrans L Nc Nf V_bg z η σ) ((fun i ↦ (dv i : ℂ)), w) := by
  unfold fwdTransLetters
  rw [chartWordVal_cons, chartWordVal_cons, chartWordVal_cons, chartWordVal_cons,
    chartWordVal_nil, Matrix.mul_one]
  unfold dblFwdTrans
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_append,
    chartLetterVal_condFwdLetter_moved, chartLetterVal_condFwdLetter_moved,
    chartLetterVal_condFwdLetter_moved, chartLetterVal_condFwdLetter_moved]

/-- The word of the star of the transverse path at a moved frame is a word of the doubled
    chart. -/
theorem chartWordVal_adjTransLetters_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
    (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordVal (adjTransLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) z η σ) w =
      chartWordVal (dblAdjTrans L Nc Nf V_bg z η σ) ((fun i ↦ (dv i : ℂ)), w) := by
  unfold adjTransLetters
  rw [chartWordVal_cons, chartWordVal_cons, chartWordVal_cons, chartWordVal_cons,
    chartWordVal_nil, Matrix.mul_one]
  unfold dblAdjTrans
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_append,
    chartLetterVal_condAdjLetter_moved, chartLetterVal_condAdjLetter_moved,
    chartLetterVal_condAdjLetter_moved, chartLetterVal_condAdjLetter_moved]

/-- The twenty letters, on the doubled chart, of a path of a coarse link at a moved frame,
    without the constant letter of the coarse value. -/
def dblPathCore (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    List (ChartLetter L.repDim
      ((Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ))) :=
  dblFwdTrans L Nc Nf V_bg (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ ++
    (movedRight (adjLetter L Nc Nf V_bg
        (shiftSite4D (blockSite4D ℓ.1 η : Site4D Nf) ℓ.2, ℓ.2)) ++
      (movedRight (adjLetter L Nc Nf V_bg ((blockSite4D ℓ.1 η : Site4D Nf), ℓ.2)) ++
        dblAdjTrans L Nc Nf V_bg (dblSite4D ℓ.1) η σ))

theorem length_dblPathCore (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : (dblPathCore L Nc Nf V_bg ℓ η σ).length = 20 := by
  unfold dblPathCore dblFwdTrans dblAdjTrans movedLeft movedRight
  rfl

/-- **THE WORD OF A PATH OF A COARSE LINK AT A MOVED FRAME.** At the background that is the
    chart field of `V_bg` at the real chart vector `dv`, the word of a path is the word
    `dblPathCore` at the point `(dv, w)` of the doubled chart times the matrix of the coarse
    value. -/
theorem chartWordVal_pathLetters_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordVal (pathLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ η σ v) w =
      chartWordVal (dblPathCore L Nc Nf V_bg ℓ η σ) ((fun i ↦ (dv i : ℂ)), w) * v.1.1 := by
  unfold pathLetters
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_append,
    chartWordVal_fwdTransLetters_moved, chartWordVal_adjTransLetters_moved, chartWordVal_cons,
    chartWordVal_cons, chartWordVal_nil, chartWordVal_cons, chartWordVal_nil,
    chartLetterVal_adjLetter_moved, chartLetterVal_adjLetter_moved, chartLetterVal_constLetter,
    Matrix.mul_one, Matrix.mul_one]
  unfold dblPathCore
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_append]
  simp only [Matrix.mul_assoc]

theorem doubledLetter_movedLeft_condFwd (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (z : Site4D Nf) (ν : Fin 4) (b : Bool) :
    ∀ l ∈ movedLeft (condFwdLetter L Nc Nf V_bg z ν b),
      DoubledLetter (linkGauge L Nc Nf) l :=
  doubledLetter_movedLeft (linkGauge_nonneg L Nc Nf) _
    (linkLetter_condFwdLetter L Nc Nf V_bg 0 z ν b).1
    fun y ↦ (linkLetter_condFwdLetter L Nc Nf V_bg y z ν b).2

theorem doubledLetter_movedRight_condAdj (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (z : Site4D Nf) (ν : Fin 4) (b : Bool) :
    ∀ l ∈ movedRight (condAdjLetter L Nc Nf V_bg z ν b),
      DoubledLetter (linkGauge L Nc Nf) l :=
  doubledLetter_movedRight (linkGauge_nonneg L Nc Nf) _
    (linkLetter_condAdjLetter L Nc Nf V_bg 0 z ν b).1
    fun y ↦ (linkLetter_condAdjLetter L Nc Nf V_bg y z ν b).2

theorem doubledLetter_movedRight_adj (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (e : Link4D Nf) :
    ∀ l ∈ movedRight (adjLetter L Nc Nf V_bg e), DoubledLetter (linkGauge L Nc Nf) l :=
  doubledLetter_movedRight (linkGauge_nonneg L Nc Nf) _
    (linkLetter_adjLetter L Nc Nf V_bg 0 e).1
    fun y ↦ (linkLetter_adjLetter L Nc Nf V_bg y e).2

theorem doubledLetter_movedLeft_fwd (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (e : Link4D Nf) :
    ∀ l ∈ movedLeft (fwdLetter L Nc Nf V_bg e), DoubledLetter (linkGauge L Nc Nf) l :=
  doubledLetter_movedLeft (linkGauge_nonneg L Nc Nf) _
    (linkLetter_fwdLetter L Nc Nf V_bg 0 e).1
    fun y ↦ (linkLetter_fwdLetter L Nc Nf V_bg y e).2

theorem doubledLetter_dblFwdTrans (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    ∀ l ∈ dblFwdTrans L Nc Nf V_bg z η σ, DoubledLetter (linkGauge L Nc Nf) l := by
  unfold dblFwdTrans
  exact List.forall_mem_append.mpr ⟨doubledLetter_movedLeft_condFwd L Nc Nf V_bg _ _ _,
    List.forall_mem_append.mpr ⟨doubledLetter_movedLeft_condFwd L Nc Nf V_bg _ _ _,
      List.forall_mem_append.mpr ⟨doubledLetter_movedLeft_condFwd L Nc Nf V_bg _ _ _,
        doubledLetter_movedLeft_condFwd L Nc Nf V_bg _ _ _⟩⟩⟩

theorem doubledLetter_dblAdjTrans (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    ∀ l ∈ dblAdjTrans L Nc Nf V_bg z η σ, DoubledLetter (linkGauge L Nc Nf) l := by
  unfold dblAdjTrans
  exact List.forall_mem_append.mpr ⟨doubledLetter_movedRight_condAdj L Nc Nf V_bg _ _ _,
    List.forall_mem_append.mpr ⟨doubledLetter_movedRight_condAdj L Nc Nf V_bg _ _ _,
      List.forall_mem_append.mpr ⟨doubledLetter_movedRight_condAdj L Nc Nf V_bg _ _ _,
        doubledLetter_movedRight_condAdj L Nc Nf V_bg _ _ _⟩⟩⟩

/-- The twenty letters of a path at a moved frame are letters of the doubled chart at the
    gauge of the links. -/
theorem doubledLetter_dblPathCore (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    ∀ l ∈ dblPathCore L Nc Nf V_bg ℓ η σ, DoubledLetter (linkGauge L Nc Nf) l := by
  unfold dblPathCore
  exact List.forall_mem_append.mpr ⟨doubledLetter_dblFwdTrans L Nc Nf V_bg _ η σ,
    List.forall_mem_append.mpr ⟨doubledLetter_movedRight_adj L Nc Nf V_bg _,
      List.forall_mem_append.mpr ⟨doubledLetter_movedRight_adj L Nc Nf V_bg _,
        doubledLetter_dblAdjTrans L Nc Nf V_bg _ η σ⟩⟩⟩

/-! ## Section 4. The path term with a constant matrix in the place of the coarse value -/

/-- The bound of a path term at a moved frame, for the constant matrix of the norm one. -/
def pathDblBound (L : IsCompactConnectedSimpleLieGroup G) : ℝ := traceNorm L.repDim * 2 ^ 20

theorem pathDblBound_nonneg (L : IsCompactConnectedSimpleLieGroup G) : 0 ≤ pathDblBound L :=
  mul_nonneg (traceNorm_nonneg _) (by positivity)

/-- The path term of a coarse link at a moved frame, on the doubled chart, with a constant
    matrix in the place of the coarse value. -/
def dblPathTerm (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) : ℂ :=
  chartWordTrace (dblPathCore L Nc Nf V_bg ℓ η σ ++ [constLetter A]) p

theorem differentiable_dblPathTerm (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    Differentiable ℂ (dblPathTerm L Nc Nf V_bg ℓ η σ A) :=
  differentiable_chartWordTrace (dblPathCore L Nc Nf V_bg ℓ η σ ++ [constLetter A])

/-- **The bound of a path term at a moved frame.** Where the gauges of the links of the move
    and of the chart vector sum to at most `1 / 2`: at most `pathDblBound L ‖A‖`. -/
theorem norm_dblPathTerm_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (D w : Fin (blockFibreDim L Nc Nf) → ℂ)
    (h : linkGauge L Nc Nf D + linkGauge L Nc Nf w ≤ 1 / 2) :
    ‖dblPathTerm L Nc Nf V_bg ℓ η σ A (D, w)‖ ≤ pathDblBound L * ‖A‖ := by
  have h1 := norm_doubledWordTrace_const_le (linkGauge_nonneg L Nc Nf)
    (dblPathCore L Nc Nf V_bg ℓ η σ) (doubledLetter_dblPathCore L Nc Nf V_bg ℓ η σ) A D w h
  rw [length_dblPathCore] at h1
  unfold pathDblBound dblPathTerm
  rw [mul_assoc]
  exact h1

theorem dblPathTerm_sub (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (A A' : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) :
    dblPathTerm L Nc Nf V_bg ℓ η σ (A - A') p =
      dblPathTerm L Nc Nf V_bg ℓ η σ A p - dblPathTerm L Nc Nf V_bg ℓ η σ A' p :=
  chartWordTrace_append_const_sub _ A A' p

theorem dblPathTerm_add_sub_two (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (A₁ A₂ A₀ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) :
    dblPathTerm L Nc Nf V_bg ℓ η σ (A₁ + A₂ - (2 : ℂ) • A₀) p =
      dblPathTerm L Nc Nf V_bg ℓ η σ A₁ p + dblPathTerm L Nc Nf V_bg ℓ η σ A₂ p -
        2 * dblPathTerm L Nc Nf V_bg ℓ η σ A₀ p :=
  chartWordTrace_append_const_add_sub_two _ A₁ A₂ A₀ p

/-- **THE TRACE OF THE WORD OF A PATH AT A MOVED FRAME** is the path term of the doubled chart
    with the matrix of the coarse value. -/
theorem chartWordTrace_pathLetters_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordTrace (pathLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ η σ v) w =
      dblPathTerm L Nc Nf V_bg ℓ η σ v.1.1 ((fun i ↦ (dv i : ℂ)), w) := by
  have h := chartWordVal_pathLetters_moved L Nc Nf V_bg ℓ η σ v dv w
  unfold dblPathTerm
  rw [chartWordTrace_append_const, ← h]
  rfl

/-! ## Section 5. The link action at a background as a function on the complexified chart -/

/-- The link action of the kernel at a background, as a function on the complexified chart. -/
def linkActHol (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (w : Fin (blockFibreDim L Nc Nf) → ℂ) : ℂ :=
  ((a / 192 : ℝ) : ℂ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) w

theorem differentiable_linkActHol (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L) :
    Differentiable ℂ (linkActHol L Nc Nf V_bg a ℓ v) := by
  intro w
  unfold linkActHol
  exact (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun η _ ↦
    DifferentiableAt.fun_sum fun σ _ ↦ differentiable_chartWordTrace _ w)

/-- **The real part of `linkActHol` at a real chart vector is the link action of the chart
    field.** -/
theorem re_linkActHol_ofReal (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    (linkActHol L Nc Nf V_bg a ℓ v (fun i ↦ (x i : ℂ))).re =
      stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg x) ℓ v := by
  rw [stapledLinkAct_chartField_eq]
  unfold linkActHol
  rw [Complex.re_ofReal_mul, Complex.re_sum]
  refine congrArg (fun s : ℝ ↦ a / 192 * s) (Finset.sum_congr rfl fun η _ ↦ ?_)
  rw [Complex.re_sum]

/-- The derivative of `linkActHol` at the centre. -/
theorem fderiv_linkActHol_zero (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) :
    fderiv ℂ (linkActHol L Nc Nf V_bg a ℓ v) 0 y =
      ((a / 192 : ℝ) : ℂ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        fderiv ℂ (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v)) 0 y := by
  have hin : ∀ η ∈ faceOffsets4D ℓ.2, DifferentiableAt ℂ
      (fun w ↦ ∑ σ : Equiv.Perm (Fin 4),
        chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) w) 0 :=
    fun η _ ↦ DifferentiableAt.fun_sum fun σ _ ↦ differentiable_chartWordTrace _ 0
  have hout : DifferentiableAt ℂ
      (fun w ↦ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) w) 0 :=
    DifferentiableAt.fun_sum hin
  have e1 : fderiv ℂ (linkActHol L Nc Nf V_bg a ℓ v) 0 =
      ((a / 192 : ℝ) : ℂ) • fderiv ℂ
        (fun w ↦ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) w) 0 :=
    fderiv_const_mul hout _
  have e2 : fderiv ℂ
      (fun w ↦ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) w) 0 =
      ∑ η ∈ faceOffsets4D ℓ.2, fderiv ℂ
        (fun w ↦ ∑ σ : Equiv.Perm (Fin 4),
          chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) w) 0 :=
    fderiv_fun_sum hin
  have e3 : ∀ η : Fin 4 → Bool, fderiv ℂ
      (fun w ↦ ∑ σ : Equiv.Perm (Fin 4),
        chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) w) 0 =
      ∑ σ : Equiv.Perm (Fin 4),
        fderiv ℂ (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v)) 0 :=
    fun η ↦ fderiv_fun_sum fun σ _ ↦ differentiable_chartWordTrace _ 0
  rw [e1, e2, _root_.smul_apply, smul_eq_mul, clm_sum_apply]
  refine congrArg (fun s : ℂ ↦ ((a / 192 : ℝ) : ℂ) * s) (Finset.sum_congr rfl fun η _ ↦ ?_)
  rw [e3 η, clm_sum_apply]

/-- **The real linear part of `linkActHol` at the centre is `linkActLinear`.** -/
theorem re_fderiv_linkActHol_zero (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    (fderiv ℂ (linkActHol L Nc Nf V_bg a ℓ v) 0 (fun i ↦ (x i : ℂ))).re =
      linkActLinear L Nc Nf V_bg a ℓ v x := by
  rw [fderiv_linkActHol_zero, Complex.re_ofReal_mul, Complex.re_sum]
  unfold linkActLinear
  refine congrArg (fun s : ℝ ↦ a / 192 * s) (Finset.sum_congr rfl fun η _ ↦ ?_)
  rw [Complex.re_sum]
  rfl

/-- **The real dilation defect of `linkActHol` is `linkActDefect`.** -/
theorem reDefect_linkActHol (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L) (μ : ℝ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    reDefect (linkActHol L Nc Nf V_bg a ℓ v) μ x = linkActDefect L Nc Nf V_bg a ℓ v μ x := by
  have h1 : reVal (linkActHol L Nc Nf V_bg a ℓ v) (μ • x) =
      stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg (μ • x)) ℓ v :=
    re_linkActHol_ofReal L Nc Nf V_bg a ℓ v (μ • x)
  have h2 : reVal (linkActHol L Nc Nf V_bg a ℓ v) x =
      stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg x) ℓ v :=
    re_linkActHol_ofReal L Nc Nf V_bg a ℓ v x
  have h3 : reVal (linkActHol L Nc Nf V_bg a ℓ v) 0 =
      stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg 0) ℓ v :=
    re_linkActHol_ofReal L Nc Nf V_bg a ℓ v 0
  rw [reDefect_eq, h1, h2, h3, re_fderiv_linkActHol_zero]
  rfl

/-! ## Section 6. The link action at a moved frame on the doubled chart -/

/-- The link action of the kernel at a moved frame, on the doubled chart, with a constant
    matrix in the place of the coarse value. -/
def dblLinkAct (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) : ℂ :=
  ((a / 192 : ℝ) : ℂ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    dblPathTerm L Nc Nf V_bg ℓ η σ A p

/-- **THE SLICE OF `dblLinkAct` AT A REAL MOVE IS THE LINK ACTION AT THE MOVED FRAME.** -/
theorem dblLinkAct_ofReal_move (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (dv : Fin (blockFibreDim L Nc Nf) → ℝ) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    dblLinkAct L Nc Nf V_bg a ℓ v.1.1 ((fun i ↦ (dv i : ℂ)), w) =
      linkActHol L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) a ℓ v w := by
  unfold dblLinkAct linkActHol
  refine congrArg (fun s : ℂ ↦ ((a / 192 : ℝ) : ℂ) * s)
    (Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_)
  exact (chartWordTrace_pathLetters_moved L Nc Nf V_bg ℓ η σ v dv w).symm

theorem differentiable_dblLinkAct (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    Differentiable ℂ (dblLinkAct L Nc Nf V_bg a ℓ A) := by
  intro p
  unfold dblLinkAct
  exact (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun η _ ↦
    DifferentiableAt.fun_sum fun σ _ ↦ differentiable_dblPathTerm L Nc Nf V_bg ℓ η σ A p)

/-- **THE BOUND OF THE LINK ACTION AT A MOVED FRAME.** Where the gauges of the links of the
    move and of the chart vector sum to at most `1 / 2`: at most `|a| (pathDblBound L ‖A‖)`,
    a number that holds no background. -/
theorem norm_dblLinkAct_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (D w : Fin (blockFibreDim L Nc Nf) → ℂ)
    (h : linkGauge L Nc Nf D + linkGauge L Nc Nf w ≤ 1 / 2) :
    ‖dblLinkAct L Nc Nf V_bg a ℓ A (D, w)‖ ≤ |a| * (pathDblBound L * ‖A‖) := by
  unfold dblLinkAct
  exact norm_pathAverage_le ℓ.2 _
    (fun η σ ↦ norm_dblPathTerm_le L Nc Nf V_bg ℓ η σ A D w h) a

theorem dblLinkAct_sub (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (A A' : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) :
    dblLinkAct L Nc Nf V_bg a ℓ (A - A') p =
      dblLinkAct L Nc Nf V_bg a ℓ A p - dblLinkAct L Nc Nf V_bg a ℓ A' p := by
  unfold dblLinkAct
  simp only [dblPathTerm_sub, Finset.sum_sub_distrib, mul_sub]

theorem dblLinkAct_add_sub_two (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (A₁ A₂ A₀ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) :
    dblLinkAct L Nc Nf V_bg a ℓ (A₁ + A₂ - (2 : ℂ) • A₀) p =
      dblLinkAct L Nc Nf V_bg a ℓ A₁ p + dblLinkAct L Nc Nf V_bg a ℓ A₂ p -
        2 * dblLinkAct L Nc Nf V_bg a ℓ A₀ p := by
  unfold dblLinkAct
  simp only [dblPathTerm_add_sub_two, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- **THE LINK ACTION AT A MOVED FRAME** is the real part of `dblLinkAct` at the complexified
    move and chart vector. -/
theorem stapledLinkAct_moved_eq_re (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    stapledLinkAct (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) x) ℓ v =
      (dblLinkAct L Nc Nf V_bg a ℓ v.1.1
        ((fun i ↦ (dv i : ℂ)), fun i ↦ (x i : ℂ))).re := by
  rw [dblLinkAct_ofReal_move, re_linkActHol_ofReal]

/-! ## Section 7. The move is read at the two blocks of the coarse link -/

/-- The chart fields of two backgrounds that agree at a link agree at the link. -/
theorem blockFibreGroupField_congr_bg (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V V' : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf)
    (h : V e = V' e) :
    blockFibreGroupField L Nc Nf V x e = blockFibreGroupField L Nc Nf V' x e := by
  change V e * expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf x e) =
    V' e * expEucl (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf x e)
  rw [h]

/-- **THE VALUE AT THE MASKED MOVE.** The slice of `dblLinkAct` at the move masked by the two
    blocks of the coarse link has, at a real chart vector, the link action at the moved frame
    as its real part. -/
theorem reVal_dblLinkAct_mask (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) (dv x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    reVal (frameSlice (dblLinkAct L Nc Nf V_bg a ℓ v.1.1)
        (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) x =
      stapledLinkAct (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) x) ℓ v := by
  have h : reVal (frameSlice (dblLinkAct L Nc Nf V_bg a ℓ v.1.1)
        (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) x =
      stapledLinkAct (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (blockFibreGroupField L Nc Nf V_bg (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) x)
        ℓ v :=
    (stapledLinkAct_moved_eq_re L Nc Nf V_bg a ℓ v
      (maskChart L Nc Nf (TwoBlock hNf ℓ) dv) x).symm
  rw [h]
  refine stapledLinkAct_congr_of_twoBlocks hNf (matrixPlaq L) a ℓ (fun e he ↦ ?_) v
  exact blockFibreGroupField_congr_bg L Nc Nf _ _ x e
    (blockFibreGroupField_maskChart L Nc Nf V_bg (TwoBlock hNf ℓ) dv e (fun _ ↦ he))

/-- **THE REAL LINEAR PART AT THE MASKED MOVE** is `linkActLinear` at the moved frame. -/
theorem re_fderiv_dblLinkAct_mask (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) (dv x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    (fderiv ℂ (frameSlice (dblLinkAct L Nc Nf V_bg a ℓ v.1.1)
        (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) 0 (fun i ↦ (x i : ℂ))).re =
      linkActLinear L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) a ℓ v x := by
  have hd : DifferentiableAt ℂ (frameSlice (dblLinkAct L Nc Nf V_bg a ℓ v.1.1)
      (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) 0 := by
    have h1 : DifferentiableAt ℂ
        (fun w : Fin (blockFibreDim L Nc Nf) → ℂ ↦
          (((fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dv i : ℝ) : ℂ)), w) :
            (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ))) 0 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    exact (differentiable_dblLinkAct L Nc Nf V_bg a ℓ v.1.1 _).comp 0 h1
  have key := re_fderiv_zero_congr_fun hd
    (differentiable_linkActHol L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) a ℓ v 0) x
    (fun t ↦ by
      have e1 := reVal_dblLinkAct_mask L hNf V_bg a ℓ v dv (t • x)
      have e2 := re_linkActHol_ofReal L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) a ℓ v
        (t • x)
      exact e1.trans e2.symm)
  rw [key, re_fderiv_linkActHol_zero]

/-- **THE REMAINDER OF THE SECOND ORDER AT THE MASKED MOVE.** -/
theorem reTaylor2_dblLinkAct_mask (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) (dv x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    reTaylor2 (frameSlice (dblLinkAct L Nc Nf V_bg a ℓ v.1.1)
        (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) x =
      stapledLinkAct (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) x) ℓ v -
        stapledLinkAct (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) 0) ℓ v -
        linkActLinear L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) a ℓ v x := by
  rw [reTaylor2_eq, reVal_dblLinkAct_mask, reVal_dblLinkAct_mask, re_fderiv_dblLinkAct_mask]

/-- **THE DILATION DEFECT AT THE MASKED MOVE** is `linkActDefect` at the moved frame. -/
theorem reDefect_dblLinkAct_mask (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) (μ : ℝ)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    reDefect (frameSlice (dblLinkAct L Nc Nf V_bg a ℓ v.1.1)
        (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) μ x =
      linkActDefect L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) a ℓ v μ x := by
  rw [reDefect_eq, reVal_dblLinkAct_mask, reVal_dblLinkAct_mask, reVal_dblLinkAct_mask,
    re_fderiv_dblLinkAct_mask]
  rfl

end

end Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D
