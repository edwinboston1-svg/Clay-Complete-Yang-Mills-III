/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
import Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
/-!
# A plaquette term of the chart field as the trace of a word on the complexified chart

Namespace
`Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D`.

## What it binds

The chart field `blockFibreGroupField` of a block fibre around a background, the plaquette
function `matrixPlaq` of a plaquette holonomy, the chart vector `blockFibreEuclField` of a
link with the chart `chartToLie` of the tangent space (root 2028), and the words of constant
matrices and exponentials on a complex chart with their dilation defect (root 2086).

## What it proves

1. `cplxExt`, `cplxExt_apply`, `cplxExt_ofReal`: the complex linear extension
   `y ↦ ∑ i, y i • T (e i)` of a real linear map `T` from a real chart to the complex matrices;
   at a real point it is `T`.
2. `chartVecLin`, `chartVecLin_conjTranspose`, `norm_chartVecLin`: the matrix of the chart
   vector of a link is a real linear function of the chart coordinates, it is skew, and its
   Frobenius norm is the norm of the chart vector.
3. `plaqLetters`, `matrixPlaq_chartField_eq_re_chartWordTrace`: A PLAQUETTE TERM IS THE REAL
   PART OF THE TRACE OF A WORD OF FOUR LETTERS. At every background and every real chart
   point, the plaquette function of the chart field is the real part of `chartWordTrace` of
   the four letters `W₁ exp X₁`, `W₂ exp X₂`, `exp (- X₃) W₃ᴴ`, `exp (- X₄) W₄ᴴ` at the
   complexified point.
4. `chartWordGauge_plaqLetters_ofReal_le`: on the box of the radius `r` the gauge of that word
   is at most `4 sqrt m r`.
5. `plaqLinear`, `ofReal_smul_chart`, `abs_plaquette_dilationDefect_le`: THE DILATION DEFECT OF A
   PLAQUETTE TERM. For `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and `R (4 sqrt m r) ≤ 1 / 2`, at every chart
   point `x` of the box of the radius `r`, with `w` the plaquette term:
   `|w (μ x) - μ ^ 2 w x + (μ ^ 2 - 1) w 0 + μ (μ - 1) plaqLinear x|` is at most
   `(μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`, `M = traceNorm d * (‖1‖ * chartWordBound (plaqLetters ..))`.

## Its place

The Wilson part of the chart potential of the stapled block step is the coupling times a sum
of plaquette terms of the chart field. Statement 5 is the centred dilation defect of one of
them with its linear part taken out: with `R` of the order `1 / (sqrt m r)` and `r` of the
order of the inverse root of the coupling it is of the order `(μ - 1) r ^ 3`, the third order
that the law in the dial asks, and the constant holds the size of the matrices and no size of
a box. `plaqLinear` is a real linear function of the chart point; the sum of the linear parts
of all the terms of the fibre energy is its first variation at the centre of the chart. It
works towards the hypotheses `hchart` and `hsup` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (the law in the dial for three families) and,
through them, the premises `hlin` and `hε` of `multiRung_dialShare_product_invSq_bounds`
(root 1010) and the rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every compact connected simple Lie group in its carrier, every pair of lattices of a block
step, every background, every plaquette of the fine lattice.
-/

set_option autoImplicit false

namespace Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D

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

noncomputable section

/-! ## Section 1. The complex linear extension of a real linear map of a chart -/

section Extension

variable {D d : ℕ}

/-- The complex linear extension of a real linear map of a chart, as a linear map. -/
def cplxExtLin (T : (Fin D → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ) :
    (Fin D → ℂ) →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun y := ∑ i : Fin D, y i • T (Pi.single i 1)
  map_add' y y' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The complex linear extension, to the complexified chart, of a real linear map from a real
    chart to the complex matrices. -/
def cplxExt (T : (Fin D → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ) :
    (Fin D → ℂ) →L[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toContinuousLinearMap (cplxExtLin T)

theorem cplxExt_apply (T : (Fin D → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ) (y : Fin D → ℂ) :
    cplxExt T y = ∑ i : Fin D, y i • T (Pi.single i 1) := rfl

/-- At a real point the complex linear extension is the map. -/
theorem cplxExt_ofReal (T : (Fin D → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ) (x : Fin D → ℝ) :
    cplxExt T (fun i ↦ (x i : ℂ)) = T x := by
  have hx0 : x = ∑ i : Fin D, x i • (Pi.single i (1 : ℝ) : Fin D → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hx : T x = ∑ i : Fin D, x i • T (Pi.single i 1) := by
    conv_lhs => rw [hx0]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  rw [cplxExt_apply, hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Complex.coe_smul (x i) (T (Pi.single i 1))

end Extension

/-! ## Section 2. The chart vector of a link as a real linear map -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The matrix of the chart vector of a link is additive in the chart coordinates. -/
theorem chartVecMat_add (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (e : Link4D Nf)
    (x x' : Fin (blockFibreDim L Nc Nf) → ℝ) :
    (chartToLie (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf (x + x') e)).1 =
      (chartToLie (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf x e)).1 +
        (chartToLie (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf x' e)).1 := by
  rw [blockFibreEuclField_add, map_add, Submodule.coe_add]

/-- The matrix of the chart vector of a link is homogeneous in the chart coordinates. -/
theorem chartVecMat_smul (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (e : Link4D Nf)
    (c : ℝ) (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    (chartToLie (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf (c • x) e)).1 =
      c • (chartToLie (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf x e)).1 := by
  rw [blockFibreEuclField_smul, map_smul, Submodule.coe_smul]

/-- The matrix of the chart vector of a link, as a real linear function of the chart
    coordinates. -/
def chartVecLin (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (e : Link4D Nf) :
    (Fin (blockFibreDim L Nc Nf) → ℝ) →ₗ[ℝ] Matrix (Fin L.repDim) (Fin L.repDim) ℂ where
  toFun x := (chartToLie (carrierRange L) (isClosed_carrierRange L)
    (blockFibreEuclField L Nc Nf x e)).1
  map_add' x x' := chartVecMat_add L Nc Nf e x x'
  map_smul' c x := chartVecMat_smul L Nc Nf e c x

theorem chartVecLin_apply (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (e : Link4D Nf)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    chartVecLin L Nc Nf e x = (chartToLie (carrierRange L) (isClosed_carrierRange L)
      (blockFibreEuclField L Nc Nf x e)).1 := rfl

/-- The matrix of the chart vector of a link is skew. -/
theorem chartVecLin_conjTranspose (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (e : Link4D Nf)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    (chartVecLin L Nc Nf e x)ᴴ = -chartVecLin L Nc Nf e x := by
  rw [chartVecLin_apply]
  exact lieTangent_skew (chartToLie (carrierRange L) (isClosed_carrierRange L)
    (blockFibreEuclField L Nc Nf x e)).2

/-- The Frobenius norm of the matrix of the chart vector of a link is the norm of the chart
    vector. -/
theorem norm_chartVecLin (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (e : Link4D Nf)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    ‖chartVecLin L Nc Nf e x‖ = ‖blockFibreEuclField L Nc Nf x e‖ := by
  rw [chartVecLin_apply, ← frobNorm_eq_frob, frobNorm_chartToLie]

/-! ## Section 3. A plaquette term is the real part of the trace of a word of four letters -/

/-- The four letters of a plaquette of the chart field around a background. -/
def plaqLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) :
    List (ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) :=
  [⟨(V_bg (p.1, p.2.1.1)).1.1, cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.1)), 1⟩,
    ⟨(V_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.1,
      cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.1, p.2.1.2)), 1⟩,
    ⟨1, -cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.2, p.2.1.1)),
      ((V_bg (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.1)ᴴ⟩,
    ⟨1, -cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.2)), ((V_bg (p.1, p.2.1.2)).1.1)ᴴ⟩]

/-- The matrix of a link of the chart field: the matrix of the background times the
    exponential of the matrix of the chart vector. -/
theorem chartField_link_matrix (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (e : Link4D Nf) :
    ((blockFibreGroupField L Nc Nf V_bg x e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
      (V_bg e).1.1 * NormedSpace.exp (chartVecLin L Nc Nf e x) := rfl

/-- The conjugate transpose of the matrix of a link of the chart field. -/
theorem chartField_link_matrix_conjTranspose (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (e : Link4D Nf) :
    ((blockFibreGroupField L Nc Nf V_bg x e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)ᴴ =
      NormedSpace.exp (-chartVecLin L Nc Nf e x) * ((V_bg e).1.1)ᴴ := by
  rw [chartField_link_matrix, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose,
    chartVecLin_conjTranspose]

/-- **A PLAQUETTE TERM IS THE REAL PART OF THE TRACE OF A WORD OF FOUR LETTERS.** At every
    background and every real chart point the plaquette function of the chart field is the
    real part of the trace of the word of the four letters of the plaquette at the
    complexified point. -/
theorem matrixPlaq_chartField_eq_re_chartWordTrace (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (p : Plaquette4D Nf) :
    matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p) =
      (chartWordTrace (plaqLetters L Nc Nf V_bg p) (fun i ↦ (x i : ℂ))).re := by
  have hw : chartWordVal (plaqLetters L Nc Nf V_bg p) (fun i ↦ (x i : ℂ)) =
      plaqWord
        ((blockFibreGroupField L Nc Nf V_bg x (p.1, p.2.1.1)).1.1 :
          Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
        (blockFibreGroupField L Nc Nf V_bg x (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.1
        (blockFibreGroupField L Nc Nf V_bg x (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.1
        (blockFibreGroupField L Nc Nf V_bg x (p.1, p.2.1.2)).1.1 := by
    unfold plaqWord
    rw [chartField_link_matrix_conjTranspose L Nc Nf V_bg x (shiftSite4D p.1 p.2.1.2, p.2.1.1),
      chartField_link_matrix_conjTranspose L Nc Nf V_bg x (p.1, p.2.1.2),
      chartField_link_matrix L Nc Nf V_bg x (p.1, p.2.1.1),
      chartField_link_matrix L Nc Nf V_bg x (shiftSite4D p.1 p.2.1.1, p.2.1.2)]
    simp only [plaqLetters, chartWordVal, chartLetterVal, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, _root_.neg_apply, cplxExt_ofReal,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [matrixPlaq_plaquetteHolonomy4D_eq, ← hw]
  rfl

/-! ## Section 4. The gauge of the word of a plaquette on the box -/

/-- On the box of the radius `r` the gauge of the word of a plaquette is at most
    `4 sqrt m r`. -/
theorem chartWordGauge_plaqLetters_ofReal_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    chartWordGauge (plaqLetters L Nc Nf V_bg p) (fun i ↦ (x i : ℂ)) ≤
      4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) := by
  have h1 := norm_blockFibreEuclField_le L Nc Nf x hr0 hx (p.1, p.2.1.1)
  have h2 := norm_blockFibreEuclField_le L Nc Nf x hr0 hx (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  have h3 := norm_blockFibreEuclField_le L Nc Nf x hr0 hx (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  have h4 := norm_blockFibreEuclField_le L Nc Nf x hr0 hx (p.1, p.2.1.2)
  simp only [plaqLetters, chartWordGauge, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, _root_.neg_apply, norm_neg, cplxExt_ofReal, norm_chartVecLin,
    add_zero]
  linarith

/-! ## Section 5. The dilation defect of a plaquette term -/

/-- The linear part of a plaquette term at the centre of the chart, a real linear function of
    the chart point. -/
def plaqLinear (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  (fderiv ℂ (chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0 (fun i ↦ (x i : ℂ))).re

/-- The complexified point of a multiple of a real chart point. -/
theorem ofReal_smul_chart {D : ℕ} (μ : ℝ) (x : Fin D → ℝ) :
    (fun i ↦ (((μ • x) i : ℝ) : ℂ)) = (μ : ℂ) • fun i ↦ (x i : ℂ) := by
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]

/-- **THE DILATION DEFECT OF A PLAQUETTE TERM.** For `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and
    `R (4 sqrt m r) ≤ 1 / 2`, at every chart point `x` of the box of the radius `r`: the
    plaquette term `w` of the chart field has
    `|w (μ x) - μ ^ 2 w x + (μ ^ 2 - 1) w 0 + μ (μ - 1) plaqLinear x|` at most
    `(μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`, `M` the bound of the word of the plaquette. -/
theorem abs_plaquette_dilationDefect_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {μ μ₀ R r : ℝ} (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 2)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (μ • x)) p) -
        μ ^ 2 * matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p) +
        (μ ^ 2 - 1) *
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg 0) p) +
        μ * (μ - 1) * plaqLinear L Nc Nf V_bg p x| ≤
      (μ - 1) * (2 * (traceNorm L.repDim *
        (‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖ *
          chartWordBound (plaqLetters L Nc Nf V_bg p))) * μ₀ ^ 2 / R ^ 3) := by
  have hR0 : 0 ≤ R := by linarith
  have hg := chartWordGauge_plaqLetters_ofReal_le L Nc Nf V_bg p hr0 x hx
  have hy : R * chartWordGauge (plaqLetters L Nc Nf V_bg p) (fun i ↦ (x i : ℂ)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hg hR0).trans hRr
  have key := norm_chartDefect_chartWordTrace_le (plaqLetters L Nc Nf V_bg p) hμ hμ₀ hR
    (fun i ↦ (x i : ℂ)) hy
  have e0 : (fun i ↦ (((0 : Fin (blockFibreDim L Nc Nf) → ℝ) i : ℝ) : ℂ)) =
      (0 : Fin (blockFibreDim L Nc Nf) → ℂ) := by
    funext i
    rw [Pi.zero_apply, Pi.zero_apply, Complex.ofReal_zero]
  have w1 := matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg (μ • x) p
  have w2 := matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg x p
  have w3 := matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg 0 p
  rw [ofReal_smul_chart] at w1
  rw [e0] at w3
  have e1 : ((μ : ℂ) ^ 2 * chartWordTrace (plaqLetters L Nc Nf V_bg p)
      (fun i ↦ (x i : ℂ))).re =
      μ ^ 2 * (chartWordTrace (plaqLetters L Nc Nf V_bg p) (fun i ↦ (x i : ℂ))).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have e2 : (((μ : ℂ) ^ 2 - 1) * chartWordTrace (plaqLetters L Nc Nf V_bg p) 0).re =
      (μ ^ 2 - 1) * (chartWordTrace (plaqLetters L Nc Nf V_bg p) 0).re := by
    have e : (μ : ℂ) ^ 2 - 1 = ((μ ^ 2 - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
  have e3 : ((μ : ℂ) * ((μ : ℂ) - 1) *
      fderiv ℂ (chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0 (fun i ↦ (x i : ℂ))).re =
      μ * (μ - 1) * plaqLinear L Nc Nf V_bg p x := by
    have e : (μ : ℂ) * ((μ : ℂ) - 1) = ((μ * (μ - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul]
    rfl
  have hre : (chartDefect (chartWordTrace (plaqLetters L Nc Nf V_bg p)) μ
      (fun i ↦ (x i : ℂ))).re =
      matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (μ • x)) p) -
        μ ^ 2 * matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p) +
        (μ ^ 2 - 1) *
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg 0) p) +
        μ * (μ - 1) * plaqLinear L Nc Nf V_bg p x := by
    unfold chartDefect
    rw [Complex.add_re, Complex.add_re, Complex.sub_re, e1, e2, e3, w1, w2, w3]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans key

end Lattice

end

end Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
