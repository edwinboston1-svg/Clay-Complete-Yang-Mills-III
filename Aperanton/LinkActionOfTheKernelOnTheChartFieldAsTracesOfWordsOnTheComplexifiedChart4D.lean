/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
import Aperanton.JetsOfTheStapledPathAndItsDifferencesAtOneTwoAndThreeBackgrounds4D

/-!
# The link action of the kernel on the chart field as traces of words on the complexified chart

Namespace `Aperanton.LinkActionOfTheKernelAsTracesOfWords4D`.

## What it binds
The stapled path `stapledPathHolonomy` and the link action `stapledLinkAct` of the kernel of a
block step; the stapled path in a monoid with a star, `stapledPathStar` (root 2046); the chart
field `blockFibreGroupField` with the matrix of the chart vector of a link `chartVecLin` and
its complex linear extension `cplxExt` (root 2090); the words of constant matrices and
exponentials on a complex chart, `ChartLetter`, `chartWordVal`, `chartWordTrace`,
`chartWordGauge`, `chartWordBound`, with the dilation defect of the trace of a word
(root 2086).

## What it proves
* `star_path_mul`, `star_four_mul`, `dsum_comb`: three rules of algebra.
* `chartWordVal_append`, `chartWordGauge_append`, `oneLetter`, `constLetter`,
  `chartLetterVal_oneLetter`, `chartLetterVal_constLetter`, `norm_X_oneLetter`,
  `norm_X_constLetter`: words in two parts, the unit letter and a constant letter.
* `matrix_condStepHol`, `matrix_fwdTransPath`, `matrix_stapledPathHolonomy`,
  `matrix_stapledPath_inv_mul`: THE STAPLED PATH OF A FIELD OF THE CARRIER, IN MATRICES. For
  every field `U` with values in the carrier, the matrix of `stapledPathHolonomy U ℓ η σ` is
  `stapledPathStar` of the matrices of the links, and the matrix of its inverse times a member
  `v` is the star of that path times the matrix of `v`.
* `fwdLetter`, `adjLetter`, `condFwdLetter`, `condAdjLetter`, `chartLetterVal_fwdLetter`,
  `chartLetterVal_adjLetter`, `chartLetterVal_condFwdLetter`, `chartLetterVal_condAdjLetter`:
  the letters `W exp X` and `exp (-X) Wᴴ` of a link of the chart field, and the letter of a
  conditional step.
* `fwdTransLetters`, `adjTransLetters`, `pathLetters`, `chartWordVal_fwdTransLetters`,
  `chartWordVal_adjTransLetters`, `chartWordVal_pathLetters`,
  `matrixPlaq_path_eq_re_chartWordTrace`: A PATH TERM OF THE KERNEL IS THE REAL PART OF THE
  TRACE OF A WORD OF ELEVEN LETTERS, the ten links of the path and the constant letter of the
  coarse value.
* `stapledLinkAct_chartField_eq`: THE LINK ACTION OF THE CHART FIELD is `a / 192` times the sum
  over the face offsets and the permutations of the real parts of the traces of these words at
  the real point.
* `norm_X_fwdLetter_le`, `norm_X_adjLetter_le`, `norm_X_condFwdLetter_le`,
  `norm_X_condAdjLetter_le`, `chartWordGauge_fwdTransLetters_le`,
  `chartWordGauge_adjTransLetters_le`, `chartWordGauge_pathLetters_le`: on the box of the
  radius `r` the gauge of the word of a path is at most `10 sqrt m r`.
* `pathLinear`, `pathDefect`, `pathDefect_eq_re_chartDefect`, `abs_path_dilationDefect_le`: THE
  DILATION DEFECT OF A PATH TERM. For `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and `R (10 sqrt m r) ≤ 1 / 2`,
  at every chart point `x` of the box of the radius `r`, with `w` the path term:
  `pathDefect = w (μ x) - μ ^ 2 w x + (μ ^ 2 - 1) w 0 + μ (μ - 1) pathLinear x` is at most
  `(μ - 1) (2 M μ₀ ^ 2 / R ^ 3)` in size,
  `M = traceNorm d * (‖1‖ * chartWordBound (pathLetters ..))`.
* `ofReal_add_chart`, `abs_pathDefect_sub_le`: ITS CHANGE ALONG A LINE. For `ρ ≥ 2`, a point of
  the box of the radius `r` and a step of the box of the radius `s` with
  `R (10 sqrt m r + ρ (10 sqrt m s)) ≤ 1 / 2`: at most `2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`.
* `linkActLinear`, `linkActDefect`, `linkActDefect_eq_sum`,
  `abs_stapledLinkAct_dilationDefect_le`, `abs_linkActDefect_sub_le`: THE DILATION DEFECT OF THE
  LINK ACTION, with its linear part `linkActLinear`: at most `(μ - 1)` times `|a| / 192` times
  the sum over the 192 paths of `2 M μ₀ ^ 2 / R ^ 3`; and its change along a line: at most
  `|a| / 192` times the sum over the paths of `2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`.

## Its place
The kernel part of the chart potential of the stapled block step is a sum over the coarse
links of the logarithm of the kernel, and the logarithm of the kernel is the link action less
a normaliser. The link action is `a / 192` times a sum of 192 path terms, and a path term is
the real part of the trace of a word of the ten links of its path, in the letters of root
2086. So its centred dilation defect with the linear part taken out is of the third order in
the chart vectors of the ten links, with a constant that holds the size of the matrices and
the number of the letters and no size of a box. With the plaquette terms (root 2090) these
are the terms of a chart potential; the line works towards the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066).

## Domain of the theorems
Every compact connected simple Lie group in its carrier, every pair of lattices of a block
step, every background, every coarse link, face offset and permutation, every coarse value.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.LinkActionOfTheKernelAsTracesOfWords4D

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

noncomputable section

/-! ## Section 1. Three rules of algebra -/

/-- The star of a path `T₁ (M₅ M₆) T₂*` times `v`, as the product of the eleven factors in the
    order of a word. -/
theorem star_path_mul {F : Type*} [Monoid F] [StarMul F] (T₁ M₅ M₆ T₂ v : F) :
    star (T₁ * (M₅ * M₆) * star T₂) * v =
      T₂ * ((star M₆ * (star M₅ * 1)) * (star T₁ * (v * 1))) := by
  rw [StarMul.star_mul, _root_.star_star, StarMul.star_mul, StarMul.star_mul, _root_.mul_one,
    _root_.mul_one]
  simp only [_root_.mul_assoc]

/-- The product of the stars of four factors, the last first, is the star of their product. -/
theorem star_four_mul {F : Type*} [Monoid F] [StarMul F] (c₀ c₁ c₂ c₃ : F) :
    star c₃ * (star c₂ * (star c₁ * star c₀)) = star (c₀ * c₁ * c₂ * c₃) := by
  rw [StarMul.star_mul, StarMul.star_mul, StarMul.star_mul]

/-- A double sum of a combination of four families. -/
theorem dsum_comb {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f₁ f₂ f₃ f₄ : ι → κ → ℝ)
    (c₂ c₃ c₄ : ℝ) :
    ∑ i ∈ s, ∑ k ∈ t, (f₁ i k - c₂ * f₂ i k + c₃ * f₃ i k + c₄ * f₄ i k) =
      ∑ i ∈ s, ∑ k ∈ t, f₁ i k - c₂ * ∑ i ∈ s, ∑ k ∈ t, f₂ i k +
        c₃ * ∑ i ∈ s, ∑ k ∈ t, f₃ i k + c₄ * ∑ i ∈ s, ∑ k ∈ t, f₄ i k := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-! ## Section 2. Words in two parts, the unit letter and a constant letter -/

section Words

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem chartWordVal_append (w w' : List (ChartLetter d E)) (y : E) :
    chartWordVal (w ++ w') y = chartWordVal w y * chartWordVal w' y := by
  unfold chartWordVal
  rw [List.map_append, List.prod_append]

theorem chartWordGauge_append (w w' : List (ChartLetter d E)) (y : E) :
    chartWordGauge (w ++ w') y = chartWordGauge w y + chartWordGauge w' y := by
  unfold chartWordGauge
  rw [List.map_append, List.sum_append]

/-- The unit letter: its matrix is the unit at every point. -/
def oneLetter : ChartLetter d E := ⟨1, 0, 1⟩

/-- A constant letter: its matrix is `A` at every point. -/
def constLetter (A : Matrix (Fin d) (Fin d) ℂ) : ChartLetter d E := ⟨A, 0, 1⟩

theorem chartLetterVal_oneLetter (y : E) :
    chartLetterVal (oneLetter : ChartLetter d E) y = 1 := by
  change (1 : Matrix (Fin d) (Fin d) ℂ) *
      NormedSpace.exp ((0 : E →L[ℂ] Matrix (Fin d) (Fin d) ℂ) y) * 1 = 1
  rw [_root_.zero_apply, NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one]

theorem chartLetterVal_constLetter (A : Matrix (Fin d) (Fin d) ℂ) (y : E) :
    chartLetterVal (constLetter A : ChartLetter d E) y = A := by
  change A * NormedSpace.exp ((0 : E →L[ℂ] Matrix (Fin d) (Fin d) ℂ) y) * 1 = A
  rw [_root_.zero_apply, NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one]

theorem norm_X_oneLetter (y : E) : ‖(oneLetter : ChartLetter d E).X y‖ = 0 := by
  change ‖(0 : E →L[ℂ] Matrix (Fin d) (Fin d) ℂ) y‖ = 0
  rw [_root_.zero_apply, norm_zero]

theorem norm_X_constLetter (A : Matrix (Fin d) (Fin d) ℂ) (y : E) :
    ‖(constLetter A : ChartLetter d E).X y‖ = 0 := by
  change ‖(0 : E →L[ℂ] Matrix (Fin d) (Fin d) ℂ) y‖ = 0
  rw [_root_.zero_apply, norm_zero]

end Words

/-! ## Section 3. The stapled path of a field of the carrier, in matrices -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The matrix of a conditional step of a field of the carrier. -/
theorem matrix_condStepHol (L : IsCompactConnectedSimpleLieGroup G) {Nf : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    ((condStepHol U y ν b).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
      condStepHol (fun e ↦ ((U e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) y ν b := by
  cases b <;> rfl

/-- The matrix of the transverse path of a field of the carrier. -/
theorem matrix_fwdTransPath (L : IsCompactConnectedSimpleLieGroup G) {Nf : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    ((fwdTransPath U z η σ).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
      fwdTransStar (fun e ↦ ((U e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) z η σ := by
  unfold fwdTransStar
  rw [← matrix_condStepHol L U z (σ 0) (η (σ 0)),
    ← matrix_condStepHol L U (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)),
    ← matrix_condStepHol L U
      (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2)),
    ← matrix_condStepHol L U
      (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
        (η (σ 2))) (σ 3) (η (σ 3))]
  rfl

/-- **THE STAPLED PATH OF A FIELD OF THE CARRIER, IN MATRICES.** The matrix of the stapled path
    of a coarse link is the stapled path of the matrices of the links, in the matrices with the
    conjugate transpose as the star. -/
theorem matrix_stapledPathHolonomy (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    ((stapledPathHolonomy U ℓ η σ).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
      stapledPathStar (fun e ↦ ((U e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ η σ := by
  unfold stapledPathStar
  rw [← matrix_fwdTransPath L U (dblSite4D ℓ.1) η σ,
    ← matrix_fwdTransPath L U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ]
  rfl

/-- The matrix of the inverse of the stapled path times a member of the carrier: the star of
    the stapled path of the matrices of the links, times the matrix of the member. -/
theorem matrix_stapledPath_inv_mul (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) :
    (((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
      star (stapledPathStar
        (fun e ↦ ((U e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ η σ) * v.1.1 := by
  rw [← matrix_stapledPathHolonomy L U ℓ η σ]
  rfl

/-! ## Section 4. The letters of a link of the chart field -/

/-- The letter of a link of the chart field: `W exp X`. -/
def fwdLetter (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (e : Link4D Nf) :
    ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ) :=
  ⟨(V_bg e).1.1, cplxExt (chartVecLin L Nc Nf e), 1⟩

/-- The letter of the adjoint of a link of the chart field: `exp (-X) Wᴴ`. -/
def adjLetter (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (e : Link4D Nf) :
    ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ) :=
  ⟨1, -cplxExt (chartVecLin L Nc Nf e), ((V_bg e).1.1)ᴴ⟩

/-- The letter of a conditional step: the letter of the link where the step is taken, the unit
    letter where it is not. -/
def condFwdLetter (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ) :=
  bif b then fwdLetter L Nc Nf V_bg (y, ν) else oneLetter

/-- The letter of the adjoint of a conditional step. -/
def condAdjLetter (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ) :=
  bif b then adjLetter L Nc Nf V_bg (y, ν) else oneLetter

/-- At a real chart point the letter of a link is the matrix of the link of the chart field. -/
theorem chartLetterVal_fwdLetter (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (e : Link4D Nf) :
    chartLetterVal (fwdLetter L Nc Nf V_bg e) (fun i ↦ (x i : ℂ)) =
      ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := by
  change (V_bg e).1.1 *
      NormedSpace.exp (cplxExt (chartVecLin L Nc Nf e) (fun i ↦ (x i : ℂ))) * 1 =
    (V_bg e).1.1 * NormedSpace.exp (chartVecLin L Nc Nf e x)
  rw [cplxExt_ofReal, Matrix.mul_one]

/-- At a real chart point the letter of the adjoint of a link is the star of the matrix of the
    link of the chart field. -/
theorem chartLetterVal_adjLetter (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (e : Link4D Nf) :
    chartLetterVal (adjLetter L Nc Nf V_bg e) (fun i ↦ (x i : ℂ)) =
      star ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := by
  rw [Matrix.star_eq_conjTranspose, chartField_link_matrix_conjTranspose]
  change 1 * NormedSpace.exp ((-cplxExt (chartVecLin L Nc Nf e)) (fun i ↦ (x i : ℂ))) *
      ((V_bg e).1.1)ᴴ =
    NormedSpace.exp (-chartVecLin L Nc Nf e x) * ((V_bg e).1.1)ᴴ
  rw [_root_.neg_apply, cplxExt_ofReal, Matrix.one_mul]

/-- At a real chart point the letter of a conditional step is the conditional step of the
    matrices of the links of the chart field. -/
theorem chartLetterVal_condFwdLetter (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    chartLetterVal (condFwdLetter L Nc Nf V_bg y ν b) (fun i ↦ (x i : ℂ)) =
      condStepHol (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) y ν b := by
  cases b
  · exact chartLetterVal_oneLetter _
  · exact chartLetterVal_fwdLetter L Nc Nf V_bg x (y, ν)

/-- At a real chart point the letter of the adjoint of a conditional step is the star of the
    conditional step. -/
theorem chartLetterVal_condAdjLetter (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    chartLetterVal (condAdjLetter L Nc Nf V_bg y ν b) (fun i ↦ (x i : ℂ)) =
      star (condStepHol (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) y ν b) := by
  cases b
  · exact (chartLetterVal_oneLetter _).trans (_root_.star_one _).symm
  · exact chartLetterVal_adjLetter L Nc Nf V_bg x (y, ν)

/-! ## Section 5. A path term is the real part of the trace of a word of eleven letters -/

/-- The four letters of the transverse path at a site. -/
def fwdTransLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : List (ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) :=
  [condFwdLetter L Nc Nf V_bg z (σ 0) (η (σ 0)),
    condFwdLetter L Nc Nf V_bg (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)),
    condFwdLetter L Nc Nf V_bg
      (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2)),
    condFwdLetter L Nc Nf V_bg
      (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
        (η (σ 2))) (σ 3) (η (σ 3))]

/-- The four letters of the star of the transverse path at a site, the last step first. -/
def adjTransLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : List (ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) :=
  [condAdjLetter L Nc Nf V_bg
      (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
        (η (σ 2))) (σ 3) (η (σ 3)),
    condAdjLetter L Nc Nf V_bg
      (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2)),
    condAdjLetter L Nc Nf V_bg (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)),
    condAdjLetter L Nc Nf V_bg z (σ 0) (η (σ 0))]

/-- The eleven letters of a path term of the kernel: the transverse path at the end of the
    coarse link, the adjoints of the two links along it, the star of the transverse path at
    its start, and the constant letter of the coarse value. -/
def pathLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) :
    List (ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) :=
  fwdTransLetters L Nc Nf V_bg (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ ++
    ([adjLetter L Nc Nf V_bg (shiftSite4D (blockSite4D ℓ.1 η : Site4D Nf) ℓ.2, ℓ.2),
        adjLetter L Nc Nf V_bg ((blockSite4D ℓ.1 η : Site4D Nf), ℓ.2)] ++
      (adjTransLetters L Nc Nf V_bg (dblSite4D ℓ.1) η σ ++ [constLetter v.1.1]))

/-- At a real chart point the word of the transverse path is the transverse path of the
    matrices of the links of the chart field. -/
theorem chartWordVal_fwdTransLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    chartWordVal (fwdTransLetters L Nc Nf V_bg z η σ) (fun i ↦ (x i : ℂ)) =
      fwdTransStar (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) z η σ := by
  unfold fwdTransLetters fwdTransStar
  rw [chartWordVal_cons, chartWordVal_cons, chartWordVal_cons, chartWordVal_cons,
    chartWordVal_nil, chartLetterVal_condFwdLetter L Nc Nf V_bg x,
    chartLetterVal_condFwdLetter L Nc Nf V_bg x, chartLetterVal_condFwdLetter L Nc Nf V_bg x,
    chartLetterVal_condFwdLetter L Nc Nf V_bg x, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- At a real chart point the word of the star of the transverse path is the star of the
    transverse path of the matrices of the links of the chart field. -/
theorem chartWordVal_adjTransLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    chartWordVal (adjTransLetters L Nc Nf V_bg z η σ) (fun i ↦ (x i : ℂ)) =
      star (fwdTransStar (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) z η σ) := by
  unfold adjTransLetters fwdTransStar
  rw [chartWordVal_cons, chartWordVal_cons, chartWordVal_cons, chartWordVal_cons,
    chartWordVal_nil, chartLetterVal_condAdjLetter L Nc Nf V_bg x,
    chartLetterVal_condAdjLetter L Nc Nf V_bg x, chartLetterVal_condAdjLetter L Nc Nf V_bg x,
    chartLetterVal_condAdjLetter L Nc Nf V_bg x, Matrix.mul_one]
  exact star_four_mul _ _ _ _

/-- **THE WORD OF A PATH TERM.** At a real chart point the word of the eleven letters of a path
    is the star of the stapled path of the matrices of the links of the chart field, times the
    matrix of the coarse value. -/
theorem chartWordVal_pathLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) :
    chartWordVal (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (x i : ℂ)) =
      star (stapledPathStar (fun e ↦ ((blockFibreGroupField L Nc Nf V_bg x e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ η σ) * v.1.1 := by
  unfold pathLetters stapledPathStar
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_append,
    chartWordVal_fwdTransLetters L Nc Nf V_bg x, chartWordVal_adjTransLetters L Nc Nf V_bg x,
    chartWordVal_cons, chartWordVal_cons, chartWordVal_nil, chartWordVal_cons,
    chartWordVal_nil, chartLetterVal_adjLetter L Nc Nf V_bg x,
    chartLetterVal_adjLetter L Nc Nf V_bg x, chartLetterVal_constLetter]
  exact (star_path_mul _ _ _ _ _).symm

/-- **A PATH TERM OF THE KERNEL IS THE REAL PART OF THE TRACE OF A WORD OF ELEVEN LETTERS.** At
    every background, every real chart point and every coarse value `v`: the plaquette function
    of the inverse of the stapled path of the chart field times `v` is the real part of the
    trace of the word of the path at the complexified point. -/
theorem matrixPlaq_path_eq_re_chartWordTrace (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) :
    matrixPlaq L ((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg x) ℓ η σ)⁻¹ * v) =
      (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (x i : ℂ))).re := by
  unfold chartWordTrace
  rw [chartWordVal_pathLetters,
    ← matrix_stapledPath_inv_mul L (blockFibreGroupField L Nc Nf V_bg x) ℓ η σ v]
  rfl

/-- **THE LINK ACTION OF THE CHART FIELD.** The link action of the kernel at the chart field is
    `a / 192` times the sum over the face offsets and the permutations of the real parts of the
    traces of the words of the paths at the complexified point. -/
theorem stapledLinkAct_chartField_eq (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg x) ℓ v =
      a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (x i : ℂ))).re := by
  rw [stapledLinkAct_def]
  refine congrArg (fun s : ℝ ↦ a / 192 * s)
    (Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_)
  exact matrixPlaq_path_eq_re_chartWordTrace L Nc Nf V_bg x ℓ η σ v

/-! ## Section 6. The gauge of the word of a path on the box -/

theorem norm_X_fwdLetter_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (e : Link4D Nf) :
    ‖(fwdLetter L Nc Nf V_bg e).X (fun i ↦ (x i : ℂ))‖ ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * r := by
  change ‖cplxExt (chartVecLin L Nc Nf e) (fun i ↦ (x i : ℂ))‖ ≤ _
  rw [cplxExt_ofReal, norm_chartVecLin]
  exact norm_blockFibreEuclField_le L Nc Nf x hr0 hx e

theorem norm_X_adjLetter_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (e : Link4D Nf) :
    ‖(adjLetter L Nc Nf V_bg e).X (fun i ↦ (x i : ℂ))‖ ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * r := by
  change ‖(-cplxExt (chartVecLin L Nc Nf e)) (fun i ↦ (x i : ℂ))‖ ≤ _
  rw [_root_.neg_apply, norm_neg, cplxExt_ofReal, norm_chartVecLin]
  exact norm_blockFibreEuclField_le L Nc Nf x hr0 hx e

theorem norm_X_condFwdLetter_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (y : Site4D Nf) (ν : Fin 4)
    (b : Bool) :
    ‖(condFwdLetter L Nc Nf V_bg y ν b).X (fun i ↦ (x i : ℂ))‖ ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * r := by
  cases b
  · exact (norm_X_oneLetter _).le.trans (mul_nonneg (Real.sqrt_nonneg _) hr0)
  · exact norm_X_fwdLetter_le L Nc Nf V_bg hr0 x hx (y, ν)

theorem norm_X_condAdjLetter_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (y : Site4D Nf) (ν : Fin 4)
    (b : Bool) :
    ‖(condAdjLetter L Nc Nf V_bg y ν b).X (fun i ↦ (x i : ℂ))‖ ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * r := by
  cases b
  · exact (norm_X_oneLetter _).le.trans (mul_nonneg (Real.sqrt_nonneg _) hr0)
  · exact norm_X_adjLetter_le L Nc Nf V_bg hr0 x hx (y, ν)

theorem chartWordGauge_fwdTransLetters_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (z : Site4D Nf)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    chartWordGauge (fwdTransLetters L Nc Nf V_bg z η σ) (fun i ↦ (x i : ℂ)) ≤
      4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) := by
  have h0 := norm_X_condFwdLetter_le L Nc Nf V_bg hr0 x hx z (σ 0) (η (σ 0))
  have h1 := norm_X_condFwdLetter_le L Nc Nf V_bg hr0 x hx
    (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))
  have h2 := norm_X_condFwdLetter_le L Nc Nf V_bg hr0 x hx
    (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))
  have h3 := norm_X_condFwdLetter_le L Nc Nf V_bg hr0 x hx
    (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
      (η (σ 2))) (σ 3) (η (σ 3))
  unfold fwdTransLetters
  rw [chartWordGauge_cons, chartWordGauge_cons, chartWordGauge_cons, chartWordGauge_cons,
    chartWordGauge_nil]
  linarith

theorem chartWordGauge_adjTransLetters_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (z : Site4D Nf)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    chartWordGauge (adjTransLetters L Nc Nf V_bg z η σ) (fun i ↦ (x i : ℂ)) ≤
      4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) := by
  have h0 := norm_X_condAdjLetter_le L Nc Nf V_bg hr0 x hx z (σ 0) (η (σ 0))
  have h1 := norm_X_condAdjLetter_le L Nc Nf V_bg hr0 x hx
    (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))
  have h2 := norm_X_condAdjLetter_le L Nc Nf V_bg hr0 x hx
    (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))
  have h3 := norm_X_condAdjLetter_le L Nc Nf V_bg hr0 x hx
    (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2)
      (η (σ 2))) (σ 3) (η (σ 3))
  unfold adjTransLetters
  rw [chartWordGauge_cons, chartWordGauge_cons, chartWordGauge_cons, chartWordGauge_cons,
    chartWordGauge_nil]
  linarith

/-- **THE GAUGE OF THE WORD OF A PATH.** On the box of the radius `r` the gauge of the word of
    a path is at most `10 sqrt m r`: ten exponents, each the chart vector of a link or zero. -/
theorem chartWordGauge_pathLetters_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    chartWordGauge (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (x i : ℂ)) ≤
      10 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) := by
  have hF := chartWordGauge_fwdTransLetters_le L Nc Nf V_bg hr0 x hx
    (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ
  have hA := chartWordGauge_adjTransLetters_le L Nc Nf V_bg hr0 x hx (dblSite4D ℓ.1) η σ
  have h6 := norm_X_adjLetter_le L Nc Nf V_bg hr0 x hx
    (shiftSite4D (blockSite4D ℓ.1 η : Site4D Nf) ℓ.2, ℓ.2)
  have h5 := norm_X_adjLetter_le L Nc Nf V_bg hr0 x hx ((blockSite4D ℓ.1 η : Site4D Nf), ℓ.2)
  unfold pathLetters
  rw [chartWordGauge_append, chartWordGauge_append, chartWordGauge_append, chartWordGauge_cons,
    chartWordGauge_cons, chartWordGauge_nil, chartWordGauge_cons, chartWordGauge_nil,
    norm_X_constLetter]
  linarith

/-! ## Section 7. The dilation defect of a path term and of the link action -/

/-- The linear part of a path term at the centre of the chart, a real linear function of the
    chart point. -/
def pathLinear (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  (fderiv ℂ (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v)) 0 (fun i ↦ (x i : ℂ))).re

/-- The centred dilation defect of a path term with its linear part taken out, at a real chart
    point: `w (μ x) - μ ^ 2 w x + (μ ^ 2 - 1) w 0 + μ (μ - 1) pathLinear x`. -/
def pathDefect (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) (μ : ℝ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  matrixPlaq L
      ((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg (μ • x)) ℓ η σ)⁻¹ * v) -
    μ ^ 2 * matrixPlaq L
      ((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg x) ℓ η σ)⁻¹ * v) +
    (μ ^ 2 - 1) * matrixPlaq L
      ((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg 0) ℓ η σ)⁻¹ * v) +
    μ * (μ - 1) * pathLinear L Nc Nf V_bg ℓ η σ v x

/-- The dilation defect of a path term is the real part of the dilation defect of the trace of
    its word at the complexified point. -/
theorem pathDefect_eq_re_chartDefect (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) (μ : ℝ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    pathDefect L Nc Nf V_bg ℓ η σ v μ x =
      (chartDefect (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v)) μ
        (fun i ↦ (x i : ℂ))).re := by
  have e0 : (fun i ↦ (((0 : Fin (blockFibreDim L Nc Nf) → ℝ) i : ℝ) : ℂ)) =
      (0 : Fin (blockFibreDim L Nc Nf) → ℂ) := by
    funext i
    rw [Pi.zero_apply, Pi.zero_apply, Complex.ofReal_zero]
  have w1 := matrixPlaq_path_eq_re_chartWordTrace L Nc Nf V_bg (μ • x) ℓ η σ v
  have w2 := matrixPlaq_path_eq_re_chartWordTrace L Nc Nf V_bg x ℓ η σ v
  have w3 := matrixPlaq_path_eq_re_chartWordTrace L Nc Nf V_bg 0 ℓ η σ v
  rw [ofReal_smul_chart] at w1
  rw [e0] at w3
  have e1 : ((μ : ℂ) ^ 2 * chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v)
      (fun i ↦ (x i : ℂ))).re =
      μ ^ 2 * (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (x i : ℂ))).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have e2 : (((μ : ℂ) ^ 2 - 1) * chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) 0).re =
      (μ ^ 2 - 1) * (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) 0).re := by
    have e : (μ : ℂ) ^ 2 - 1 = ((μ ^ 2 - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
  have e3 : ((μ : ℂ) * ((μ : ℂ) - 1) *
      fderiv ℂ (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v)) 0
        (fun i ↦ (x i : ℂ))).re =
      μ * (μ - 1) * pathLinear L Nc Nf V_bg ℓ η σ v x := by
    have e : (μ : ℂ) * ((μ : ℂ) - 1) = ((μ * (μ - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
    rfl
  unfold pathDefect chartDefect
  rw [Complex.add_re, Complex.add_re, Complex.sub_re, e1, e2, e3, w1, w2, w3]

/-- **THE DILATION DEFECT OF A PATH TERM.** For `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and
    `R (10 sqrt m r) ≤ 1 / 2`, at every chart point `x` of the box of the radius `r`: the path
    term `w` of the chart field has
    `|w (μ x) - μ ^ 2 w x + (μ ^ 2 - 1) w 0 + μ (μ - 1) pathLinear x|` at most
    `(μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`, `M` the bound of the word of the path. -/
theorem abs_path_dilationDefect_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hRr : R * (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 2)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |pathDefect L Nc Nf V_bg ℓ η σ v μ x| ≤
      (μ - 1) * (2 * (traceNorm L.repDim *
        (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
          chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ v))) * μ₀ ^ 2 / R ^ 3) := by
  have hR0 : 0 ≤ R := by linarith
  have hg := chartWordGauge_pathLetters_le L Nc Nf V_bg ℓ η σ v hr0 x hx
  have hy : R * chartWordGauge (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (x i : ℂ)) ≤
      1 / 2 := (mul_le_mul_of_nonneg_left hg hR0).trans hRr
  have key := norm_chartDefect_chartWordTrace_le (pathLetters L Nc Nf V_bg ℓ η σ v) hμ hμ₀ hR
    (fun i ↦ (x i : ℂ)) hy
  rw [pathDefect_eq_re_chartDefect]
  exact (Complex.abs_re_le_norm _).trans key

/-- The complexified point of a sum of two real chart points. -/
theorem ofReal_add_chart {D : ℕ} (x u : Fin D → ℝ) :
    (fun i ↦ (((x + u) i : ℝ) : ℂ)) = (fun i ↦ (x i : ℂ)) + fun i ↦ (u i : ℂ) := by
  funext i
  rw [Pi.add_apply, Pi.add_apply, Complex.ofReal_add]

/-- **THE CHANGE OF THE DILATION DEFECT OF A PATH TERM ALONG A LINE.** For `1 ≤ μ ≤ μ₀`,
    `4 μ₀ ≤ R`, `ρ ≥ 2`, a chart point `x` of the box of the radius `r` and a step `u` of the box
    of the radius `s` with `R (10 sqrt m r + ρ (10 sqrt m s)) ≤ 1 / 2`: the dilation defect of
    the path term changes from `x` to `x + u` by at most `2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`,
    `M` the bound of the word of the path. -/
theorem abs_pathDefect_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) {μ μ₀ R ρ r s : ℝ} (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hRr : R * (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) +
      ρ * (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * s))) ≤ 1 / 2)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |pathDefect L Nc Nf V_bg ℓ η σ v μ (x + u) - pathDefect L Nc Nf V_bg ℓ η σ v μ x| ≤
      2 * ((μ - 1) * (2 * (traceNorm L.repDim *
        (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
          chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ v))) * μ₀ ^ 2 / R ^ 3)) / ρ := by
  have hR0 : 0 ≤ R := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hgx := chartWordGauge_pathLetters_le L Nc Nf V_bg ℓ η σ v hr0 x hx
  have hgu := chartWordGauge_pathLetters_le L Nc Nf V_bg ℓ η σ v hs0 u hu
  have hxu : R * (chartWordGauge (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (x i : ℂ)) +
      ρ * chartWordGauge (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (u i : ℂ))) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left
      (add_le_add hgx (mul_le_mul_of_nonneg_left hgu hρ0)) hR0).trans hRr
  have key := norm_chartDefect_chartWordTrace_sub_le (pathLetters L Nc Nf V_bg ℓ η σ v) hμ hμ₀
    hR hρ (fun i ↦ (x i : ℂ)) (fun i ↦ (u i : ℂ)) hxu
  rw [pathDefect_eq_re_chartDefect, pathDefect_eq_re_chartDefect, ofReal_add_chart,
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans key

/-- The linear part of the link action at the centre of the chart. -/
def linkActLinear (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    pathLinear L Nc Nf V_bg ℓ η σ v x

/-- The centred dilation defect of the link action of the kernel with its linear part taken
    out, at a real chart point: `A (μ x) - μ ^ 2 A x + (μ ^ 2 - 1) A 0 + μ (μ - 1)
    linkActLinear x`, `A` the link action of the chart field. -/
def linkActDefect (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L) (μ : ℝ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg (μ • x)) ℓ v -
    μ ^ 2 * stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg x) ℓ v +
    (μ ^ 2 - 1) * stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg 0) ℓ v +
    μ * (μ - 1) * linkActLinear L Nc Nf V_bg a ℓ v x

/-- The dilation defect of the link action is `a / 192` times the sum over the paths of the
    dilation defects of the path terms. -/
theorem linkActDefect_eq_sum (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L) (μ : ℝ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkActDefect L Nc Nf V_bg a ℓ v μ x =
      a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        pathDefect L Nc Nf V_bg ℓ η σ v μ x := by
  have hcomb := dsum_comb (faceOffsets4D ℓ.2) (Finset.univ : Finset (Equiv.Perm (Fin 4)))
    (fun η σ ↦ matrixPlaq L
      ((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg (μ • x)) ℓ η σ)⁻¹ * v))
    (fun η σ ↦ matrixPlaq L
      ((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg x) ℓ η σ)⁻¹ * v))
    (fun η σ ↦ matrixPlaq L
      ((stapledPathHolonomy (blockFibreGroupField L Nc Nf V_bg 0) ℓ η σ)⁻¹ * v))
    (fun η σ ↦ pathLinear L Nc Nf V_bg ℓ η σ v x) (μ ^ 2) (μ ^ 2 - 1) (μ * (μ - 1))
  unfold linkActDefect pathDefect linkActLinear
  rw [hcomb, stapledLinkAct_def, stapledLinkAct_def, stapledLinkAct_def]
  ring

/-- **THE DILATION DEFECT OF THE LINK ACTION OF THE KERNEL.** For `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and
    `R (10 sqrt m r) ≤ 1 / 2`, at every chart point `x` of the box of the radius `r`: the link
    action `A` of the chart field at a coarse link and a coarse value has
    `|A (μ x) - μ ^ 2 A x + (μ ^ 2 - 1) A 0 + μ (μ - 1) linkActLinear x|` at most `(μ - 1)`
    times `|a| / 192` times the sum over the paths of `2 M μ₀ ^ 2 / R ^ 3`, `M` the bound of
    the word of the path. -/
theorem abs_stapledLinkAct_dilationDefect_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hRr : R * (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 2)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |linkActDefect L Nc Nf V_bg a ℓ v μ x| ≤
      (μ - 1) * (|a| / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        2 * (traceNorm L.repDim * (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
          chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ v))) * μ₀ ^ 2 / R ^ 3) := by
  have hD : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        pathDefect L Nc Nf V_bg ℓ η σ v μ x| ≤
      ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (μ - 1) * (2 * (traceNorm L.repDim *
          (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
            chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ v))) * μ₀ ^ 2 / R ^ 3) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦
        abs_path_dilationDefect_le L Nc Nf V_bg ℓ η σ v hμ hμ₀ hR hr0 hRr x hx))
  have hB : ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (μ - 1) * (2 * (traceNorm L.repDim *
          (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
            chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ v))) * μ₀ ^ 2 / R ^ 3) =
      (μ - 1) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        2 * (traceNorm L.repDim * (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
          chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ v))) * μ₀ ^ 2 / R ^ 3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ ↦ (Finset.mul_sum _ _ _).symm
  have ha : 0 ≤ |a| / 192 := div_nonneg (abs_nonneg a) (by norm_num)
  rw [hB] at hD
  rw [linkActDefect_eq_sum, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  refine (mul_le_mul_of_nonneg_left hD ha).trans (le_of_eq ?_)
  ring

/-- **THE CHANGE OF THE DILATION DEFECT OF THE LINK ACTION ALONG A LINE.** For `1 ≤ μ ≤ μ₀`,
    `4 μ₀ ≤ R`, `ρ ≥ 2`, a chart point `x` of the box of the radius `r` and a step `u` of the box
    of the radius `s` with `R (10 sqrt m r + ρ (10 sqrt m s)) ≤ 1 / 2`: the dilation defect of
    the link action changes from `x` to `x + u` by at most `|a| / 192` times the sum over the
    paths of `2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`. -/
theorem abs_linkActDefect_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    {μ μ₀ R ρ r s : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hRr : R * (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) +
      ρ * (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * s))) ≤ 1 / 2)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |linkActDefect L Nc Nf V_bg a ℓ v μ (x + u) - linkActDefect L Nc Nf V_bg a ℓ v μ x| ≤
      |a| / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        2 * ((μ - 1) * (2 * (traceNorm L.repDim *
          (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
            chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ v))) * μ₀ ^ 2 / R ^ 3)) / ρ := by
  have hdiff : linkActDefect L Nc Nf V_bg a ℓ v μ (x + u) -
        linkActDefect L Nc Nf V_bg a ℓ v μ x =
      a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (pathDefect L Nc Nf V_bg ℓ η σ v μ (x + u) - pathDefect L Nc Nf V_bg ℓ η σ v μ x) := by
    rw [linkActDefect_eq_sum, linkActDefect_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (fun t : ℝ ↦ a / 192 * t) (Finset.sum_congr rfl fun η _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
  have hD : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (pathDefect L Nc Nf V_bg ℓ η σ v μ (x + u) -
          pathDefect L Nc Nf V_bg ℓ η σ v μ x)| ≤
      ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        2 * ((μ - 1) * (2 * (traceNorm L.repDim *
          (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
            chartWordBound (pathLetters L Nc Nf V_bg ℓ η σ v))) * μ₀ ^ 2 / R ^ 3)) / ρ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦
        abs_pathDefect_sub_le L Nc Nf V_bg ℓ η σ v hμ hμ₀ hR hρ hr0 hs0 hRr x u hx hu))
  have ha : 0 ≤ |a| / 192 := div_nonneg (abs_nonneg a) (by norm_num)
  rw [hdiff, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  exact mul_le_mul_of_nonneg_left hD ha

end Lattice

end

end Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
