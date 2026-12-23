/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PairMeanOfThePathsOfACoarseLinkOverOneTwoAndThreeBackgroundsAndItsDifferences4D
import Aperanton.RadiusOfThePathsOfACoarseLinkAsATermOnAGaugeBallOfTheComplexifiedChart4D

/-!
# The radius of the paths of a coarse link and its logarithm over one, two and three backgrounds

Namespace `Aperanton.RadiusOfThePathsOverSeveralBackgrounds4D`.

## What it binds
The mean over the pairs of the paths of a coarse link for a field of matrices `matPairMean`,
with the bounds of its differences over three, two and one backgrounds `Diff33Le`, `Diff23Le`,
`Diff3Le` (root 2122); the differences of a holomorphic function of a family on nodes
(root 2117); the radius of the paths `rangePathRadius` and the mean over the pairs
`pathPairMean` of a field of the matrix range (root 2109).

## What it proves
* `logRootHalf`, `rootHalf`, `norm_rootHalf`, `norm_logRootHalf_le`, `rootHalf_ofReal`,
  `logRootHalf_ofReal`, `rootHalf_disc`: the root of half a complex number and half the
  logarithm of half of it; on the disc of the radius `1 / 2` around a real `c` with
  `1 ≤ c ≤ D` both are differentiable, the first at most `sqrt ((D + 1 / 2) / 2)` and the
  second at most `((D + 1 / 2) / 2 + 8) / 2`; at a positive real they are the real root of
  half and its logarithm.
* `nodeC`, `nodeB`, `interp3_nodeC`, `interp33_nodeC`, `interp23_node`, `diff33_sum_le`,
  `diff23_sum_le`, `diff3_sum_le`, `inv_six_facts`: the nodes of the interpolating
  polynomials, and the numbers of the radii `1 / (6 D σ)`, `1 / (6 D a)`.
* `abs_mixed22_comp_of_diff33`, `abs_mixed12_comp_of_diff23`, `abs_secondDiff3_comp_of_diff3`:
  A HOLOMORPHIC FUNCTION OF A FAMILY WITH BOUNDS OF ITS DIFFERENCES. For a real family with
  `Diff33Le R D σ a`, the middle value at least `1`, `72 D σ ≤ 1`, `72 D a ≤ 1`, and a
  function differentiable and at most `M` on the disc of the radius `1 / 2` around the middle
  value: the mixed second difference of the function of the family is at most
  `20736 M (6 D) ^ 4 σ ^ 2 a ^ 2`; for two times three nodes `576 M (6 D) ^ 3 Δ a ^ 2`; for
  three nodes `64 M (6 D) ^ 2 a ^ 2`.
* `abs_mixed22_sqrt_half_of_diff33`, `abs_mixed22_log_sqrt_half_of_diff33`,
  `abs_mixed12_sqrt_half_of_diff23`, `abs_mixed12_log_sqrt_half_of_diff23`,
  `abs_secondDiff3_sqrt_half_of_diff3`, `abs_secondDiff3_log_sqrt_half_of_diff3`: the same for
  the root of half the family and for the logarithm of that root.
* `pairConst`, `matPathRadius`, `abs_mixed22_matPathRadius_le`,
  `abs_mixed22_log_matPathRadius_le`, `abs_mixed12_matPathRadius_le`,
  `abs_mixed12_log_matPathRadius_le`, `abs_secondDiff3_matPathRadius_le`,
  `abs_secondDiff3_log_matPathRadius_le`: THE RADIUS OF THE PATHS AND ITS LOGARITHM OVER THREE,
  TWO AND ONE BACKGROUNDS. For links `W x b * F x k` with background triples of the bounds
  `ε x`, `φ x` and chart triples of the bounds `2 n x`, `3 n x ^ 2`, the sums of `ε`, `φ`, `n`
  over the ten links of every path at most `σ / 2`, `σ ^ 2 / 2`, `a / 2`, the middle mean over
  the pairs at least `1`, and `σ`, `a` at most `1 / (72 d exp 5)`: the mixed second difference
  of the radius of the paths is at most
  `20736 sqrt ((d exp 5 + 1 / 2) / 2) (6 d exp 5) ^ 4 σ ^ 2 a ^ 2` and that of its logarithm at
  most `20736 (((d exp 5 + 1 / 2) / 2 + 8) / 2) (6 d exp 5) ^ 4 σ ^ 2 a ^ 2`; the like over two
  backgrounds at the distances `δ x` and over one background.
* `rangePathRadius_eq_matPathRadius`, `pathPairMean_eq_of_matrices`,
  `rangePathRadius_eq_of_matrices`, `abs_mixed22_rangePathRadius_le`,
  `abs_mixed12_rangePathRadius_le`, `abs_secondDiff3_rangePathRadius_le`: the same for fields
  of the matrix range of a compact connected simple Lie group whose links are the products
  `W x b * F x k`, with the mean over the pairs of the middle field at least `1`.

## Its place
The classical part of the regional chart potential holds, for every active coarse link, the
radius of its paths and the logarithm of that radius (roots 2113, 2114). The second differences
of the classical points of minimum over three coarse fields ask the second differences of those
terms over three backgrounds and three points of the chart, with the product of the sizes of
the two moves; these statements give them in the format of the frame that moves with the
background (root 2046). They work towards the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066).

## Domain of the theorems
The scalar statements for every real family; the statements on the matrices for the complex
square matrices of every size and all four-dimensional periodic lattices; the last statements
for every compact connected simple Lie group in its carrier.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.RadiusOfThePathsOverSeveralBackgrounds4D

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

noncomputable section

/-! ## Section 1. The root and the logarithm of half a complex number -/

/-- Half the logarithm of half a complex number. -/
def logRootHalf (w : ℂ) : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.log (((1 / 2 : ℝ) : ℂ) * w)

/-- The root of half a complex number, as the exponential of half the logarithm. -/
def rootHalf (w : ℂ) : ℂ := Complex.exp (logRootHalf w)

theorem half_mul_re (w : ℂ) : (((1 / 2 : ℝ) : ℂ) * w).re = 1 / 2 * w.re :=
  Complex.re_ofReal_mul _ _

theorem norm_half_mul (w : ℂ) : ‖((1 / 2 : ℝ) : ℂ) * w‖ = 1 / 2 * ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

theorem differentiableAt_logRootHalf {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ logRootHalf w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ ((1 / 2 : ℝ) : ℂ) * w) w :=
    (differentiableAt_id).const_mul _
  have hpos : 0 < (((1 / 2 : ℝ) : ℂ) * w).re := by
    rw [half_mul_re]
    linarith
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (((1 / 2 : ℝ) : ℂ) * w)) w :=
    h1.clog (Complex.mem_slitPlane_iff.mpr (Or.inl hpos))
  have e : logRootHalf = fun w : ℂ ↦ ((1 / 2 : ℝ) : ℂ) * Complex.log (((1 / 2 : ℝ) : ℂ) * w) :=
    rfl
  rw [e]
  exact h2.const_mul _

theorem differentiableAt_rootHalf {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ rootHalf w := by
  have h := differentiableAt_logRootHalf hw
  have e : rootHalf = fun w : ℂ ↦ Complex.exp (logRootHalf w) := rfl
  rw [e]
  exact h.cexp

/-- The norm of the root of half a complex number that is not zero. -/
theorem norm_rootHalf {w : ℂ} (hw : 0 < ‖w‖) : ‖rootHalf w‖ = Real.sqrt (1 / 2 * ‖w‖) := by
  unfold rootHalf logRootHalf
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re, norm_half_mul,
    exp_half_log (by positivity)]

/-- The norm of half the logarithm of half a complex number of the norm between `1 / 2` and
    `B`. -/
theorem norm_logRootHalf_le {w : ℂ} {B : ℝ} (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ B) :
    ‖logRootHalf w‖ ≤ (B / 2 + 8) / 2 := by
  have hpos : 0 < 1 / 2 * ‖w‖ := by positivity
  have hn := Complex.norm_le_abs_re_add_abs_im (Complex.log (((1 / 2 : ℝ) : ℂ) * w))
  rw [Complex.log_re, Complex.log_im, norm_half_mul] at hn
  have hl := abs_log_le_add_inv hpos
  have hinv : (1 / 2 * ‖w‖)⁻¹ ≤ 4 :=
    calc (1 / 2 * ‖w‖)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith : (1 : ℝ) / 4 ≤ 1 / 2 * ‖w‖)
      _ = 4 := by norm_num
  have ha := Complex.abs_arg_le_pi (((1 / 2 : ℝ) : ℂ) * w)
  have hπ := Real.pi_le_four
  unfold logRootHalf
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- At a positive real number the root of half is the real root. -/
theorem rootHalf_ofReal {p : ℝ} (hp : 0 < p) :
    rootHalf ((p : ℝ) : ℂ) = ((Real.sqrt (p / 2) : ℝ) : ℂ) := by
  have ht : 0 < 1 / 2 * p := by positivity
  unfold rootHalf logRootHalf
  rw [← Complex.ofReal_mul, ← Complex.ofReal_log ht.le, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, exp_half_log ht]
  congr 2
  ring

/-- At a positive real number half the logarithm of half is the logarithm of the real root. -/
theorem logRootHalf_ofReal {p : ℝ} (hp : 0 < p) :
    logRootHalf ((p : ℝ) : ℂ) = ((Real.log (Real.sqrt (p / 2)) : ℝ) : ℂ) := by
  have ht : 0 ≤ 1 / 2 * p := by positivity
  have hq : 0 ≤ p / 2 := by positivity
  unfold logRootHalf
  rw [← Complex.ofReal_mul, ← Complex.ofReal_log ht, ← Complex.ofReal_mul, Real.log_sqrt hq]
  congr 1
  have e : 1 / 2 * p = p / 2 := by ring
  rw [e]
  ring

/-- **THE ROOT AND THE LOGARITHM OF HALF ON A DISC.** For a real `c` with `1 ≤ c ≤ D` and
    `‖w - c‖ ≤ 1 / 2`: both functions are differentiable at `w`, the root of half is at most
    `sqrt ((D + 1 / 2) / 2)` and half the logarithm of half at most `((D + 1 / 2) / 2 + 8) / 2`
    there. -/
theorem rootHalf_disc {c D : ℝ} (hc1 : 1 ≤ c) (hcD : c ≤ D) {w : ℂ}
    (hw : ‖w - ((c : ℝ) : ℂ)‖ ≤ 1 / 2) :
    (DifferentiableAt ℂ rootHalf w ∧ ‖rootHalf w‖ ≤ Real.sqrt ((D + 1 / 2) / 2)) ∧
      (DifferentiableAt ℂ logRootHalf w ∧ ‖logRootHalf w‖ ≤ ((D + 1 / 2) / 2 + 8) / 2) := by
  have hre : |(w - ((c : ℝ) : ℂ)).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hw
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  have hwre : 1 / 2 ≤ w.re := by linarith [(abs_le.mp hre).1]
  have hnorm_ge : 1 / 2 ≤ ‖w‖ := hwre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w))
  have hnorm_le : ‖w‖ ≤ D + 1 / 2 := by
    have h := norm_add_le (w - ((c : ℝ) : ℂ)) ((c : ℝ) : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h
    linarith
  have hpos : 0 < ‖w‖ := by linarith
  refine ⟨⟨differentiableAt_rootHalf (by linarith), ?_⟩,
    ⟨differentiableAt_logRootHalf (by linarith), norm_logRootHalf_le hnorm_ge hnorm_le⟩⟩
  rw [norm_rootHalf hpos]
  exact Real.sqrt_le_sqrt (by linarith)

/-! ## Section 2. The nodes of the interpolating polynomials -/

/-- The three nodes `-1`, `0`, `1`. -/
def nodeC : Fin 3 → ℂ
  | 0 => -1
  | 1 => 0
  | 2 => 1

/-- The two nodes `0`, `1`. -/
def nodeB : Fin 2 → ℂ
  | 0 => 0
  | 1 => 1

theorem norm_nodeC_le : ∀ k : Fin 3, ‖nodeC k‖ ≤ 1
  | 0 => by
    change ‖(-1 : ℂ)‖ ≤ 1
    rw [norm_neg, norm_one]
  | 1 => by
    change ‖(0 : ℂ)‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  | 2 => by
    change ‖(1 : ℂ)‖ ≤ 1
    rw [norm_one]

theorem norm_nodeB_le : ∀ b : Fin 2, ‖nodeB b‖ ≤ 1
  | 0 => by
    change ‖(0 : ℂ)‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  | 1 => by
    change ‖(1 : ℂ)‖ ≤ 1
    rw [norm_one]

theorem interp3_nodeC (F : Fin 3 → ℂ) : ∀ k : Fin 3, interp3 F (nodeC k) = F k
  | 0 => interp3_neg_one F
  | 1 => interp3_zero F
  | 2 => interp3_one F

theorem interp33_nodeC (R : Fin 3 → Fin 3 → ℂ) :
    ∀ b k : Fin 3, interp33 R (nodeC b) (nodeC k) = R b k
  | 0, k => (interp33_neg_one R (nodeC k)).trans (interp3_nodeC (R 0) k)
  | 1, k => (interp33_zero R (nodeC k)).trans (interp3_nodeC (R 1) k)
  | 2, k => (interp33_one R (nodeC k)).trans (interp3_nodeC (R 2) k)

theorem interp23_node (R : Fin 2 → Fin 3 → ℂ) :
    ∀ (b : Fin 2) (k : Fin 3), interp23 R (nodeB b) (nodeC k) = R b k
  | 0, k => (interp23_zero R (nodeC k)).trans (interp3_nodeC (R 0) k)
  | 1, k => (interp23_one R (nodeC k)).trans (interp3_nodeC (R 1) k)

/-! ## Section 3. A holomorphic function of a family with bounds of its differences -/

/-- The numbers of the radii: for `D v = 1 / 6` and `0 ≤ v ≤ 1 / 6` the bound of the
    interpolating polynomial of a family with `Diff33Le` at the radii `v / σ`, `v / a` is at
    most `1 / 2`. -/
theorem diff33_sum_le {D σ a v : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hv : D * v = 1 / 6)
    (hv0 : 0 ≤ v) (hv6 : v ≤ 1 / 6) :
    2 * D * a / 2 * (v / a) + 2 * D * a ^ 2 / 2 * (v / a) ^ 2 +
      (2 * D * σ + 4 * D * σ * a / 2 * (v / a) + 4 * D * σ * a ^ 2 / 2 * (v / a) ^ 2) / 2 *
        (v / σ) +
      (2 * D * σ ^ 2 + 4 * D * σ ^ 2 * a / 2 * (v / a) +
        4 * D * σ ^ 2 * a ^ 2 / 2 * (v / a) ^ 2) / 2 * (v / σ) ^ 2 ≤ 1 / 2 := by
  have hE : 2 * D * a / 2 * (v / a) + 2 * D * a ^ 2 / 2 * (v / a) ^ 2 +
      (2 * D * σ + 4 * D * σ * a / 2 * (v / a) + 4 * D * σ * a ^ 2 / 2 * (v / a) ^ 2) / 2 *
        (v / σ) +
      (2 * D * σ ^ 2 + 4 * D * σ ^ 2 * a / 2 * (v / a) +
        4 * D * σ ^ 2 * a ^ 2 / 2 * (v / a) ^ 2) / 2 * (v / σ) ^ 2 =
      D * v + D * v * v + (D * v + D * v * v + D * v * v ^ 2) +
        (D * v * v + D * v * v ^ 2 + D * v * v ^ 3) := by
    field_simp
    ring
  rw [hE, hv]
  have h2 : v ^ 2 ≤ 1 / 36 := by
    have h := pow_le_pow_left₀ hv0 hv6 2
    norm_num at h
    exact h
  have h3 : v ^ 3 ≤ 1 / 216 := by
    have h := pow_le_pow_left₀ hv0 hv6 3
    norm_num at h
    exact h
  linarith

/-- The same for a family with `Diff23Le` at the radii `v / Δ`, `v / a`. -/
theorem diff23_sum_le {D Δ a v : ℝ} (hΔ : 0 < Δ) (ha : 0 < a) (hv : D * v = 1 / 6)
    (hv0 : 0 ≤ v) (hv6 : v ≤ 1 / 6) :
    2 * D * a / 2 * (v / a) + 2 * D * a ^ 2 / 2 * (v / a) ^ 2 +
      v / Δ * (D * Δ + 2 * D * Δ * a / 2 * (v / a) + 2 * D * Δ * a ^ 2 / 2 * (v / a) ^ 2) ≤
      1 / 2 := by
  have hE : 2 * D * a / 2 * (v / a) + 2 * D * a ^ 2 / 2 * (v / a) ^ 2 +
      v / Δ * (D * Δ + 2 * D * Δ * a / 2 * (v / a) + 2 * D * Δ * a ^ 2 / 2 * (v / a) ^ 2) =
      D * v + D * v * v + (D * v + D * v * v + D * v * v ^ 2) := by
    field_simp
  rw [hE, hv]
  have h2 : v ^ 2 ≤ 1 / 36 := by
    have h := pow_le_pow_left₀ hv0 hv6 2
    norm_num at h
    exact h
  linarith

/-- The same for a family with `Diff3Le` at the radius `v / a`. -/
theorem diff3_sum_le {D a v : ℝ} (ha : 0 < a) (hv : D * v = 1 / 6) (hv0 : 0 ≤ v)
    (hv6 : v ≤ 1 / 6) :
    2 * D * a / 2 * (v / a) + 2 * D * a ^ 2 / 2 * (v / a) ^ 2 ≤ 1 / 2 := by
  have hE : 2 * D * a / 2 * (v / a) + 2 * D * a ^ 2 / 2 * (v / a) ^ 2 =
      D * v + D * v * v := by
    field_simp
  rw [hE, hv]
  linarith

/-- The inverse of `6 D`: its product with `D`, its sign, its size, and the radii it gives. -/
theorem inv_six_facts {D s : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hs' : 72 * D * s ≤ 1) :
    D * (1 / (6 * D)) = 1 / 6 ∧ 0 ≤ 1 / (6 * D) ∧ 1 / (6 * D) ≤ 1 / 6 ∧
      12 ≤ 1 / (6 * D) / s := by
  have hD0 : 0 < D := by linarith
  refine ⟨by field_simp, by positivity, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · rw [le_div_iff₀ hs, le_div_iff₀ (by positivity)]
    linarith

/-- **THREE TIMES THREE NODES.** For a real family with `Diff33Le R D σ a`, the middle value at
    least `1`, `72 D σ ≤ 1`, `72 D a ≤ 1`, and a real function `gr` that is, on the reals at
    least `1 / 2`, the restriction of a function `g` differentiable and at most `M` on the disc
    of the radius `1 / 2` around the middle value:
    `|mixed22 (gr ∘ R)| ≤ 20736 M (6 D) ^ 4 σ ^ 2 a ^ 2`. -/
theorem abs_mixed22_comp_of_diff33 {R : Fin 3 → Fin 3 → ℝ} {D σ a M : ℝ}
    (hR : Diff33Le R D σ a) (hσ : 0 < σ) (ha : 0 < a) (hσ' : 72 * D * σ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (gr : ℝ → ℝ) (g : ℂ → ℂ)
    (hg : ∀ w : ℂ, ‖w - ((R 1 1 : ℝ) : ℂ)‖ ≤ 1 / 2 → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ p : ℝ, 1 / 2 ≤ p → g ((p : ℝ) : ℂ) = ((gr p : ℝ) : ℂ)) (hmid : 1 ≤ R 1 1) :
    |mixed22 (fun b k ↦ gr (R b k))| ≤ 20736 * M * (6 * D) ^ 4 * σ ^ 2 * a ^ 2 := by
  have hD : 1 ≤ D := hmid.trans ((le_abs_self _).trans hR.mid)
  have hD0 : 0 < D := by linarith
  obtain ⟨hv, hv0, hv6, hT₁⟩ := inv_six_facts hD hσ hσ'
  obtain ⟨-, -, -, hT₂⟩ := inv_six_facts hD ha ha'
  have hsum := diff33_sum_le hσ ha hv hv0 hv6
  have hnode : ∀ b k : Fin 3, 1 / 2 ≤ R b k := by
    intro b k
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
  have key := abs_mixed22_comp_le R gr g hT₁ hT₂ hg (fun b k ↦ hreal (R b k) (hnode b k))
    hR.d01 hR.d02 hR.d10 hR.d11 hR.d12 hR.d20 hR.d21 hR.d22 hsum
  refine key.trans (le_of_eq ?_)
  field_simp

/-- **TWO TIMES THREE NODES.** For a real family with `Diff23Le R D Δ a`, the middle value of
    the first row at least `1`, `72 D Δ ≤ 1`, `72 D a ≤ 1`:
    `|mixed12 (gr ∘ R)| ≤ 576 M (6 D) ^ 3 Δ a ^ 2`. -/
theorem abs_mixed12_comp_of_diff23 {R : Fin 2 → Fin 3 → ℝ} {D Δ a M : ℝ}
    (hR : Diff23Le R D Δ a) (hΔ : 0 < Δ) (ha : 0 < a) (hΔ' : 72 * D * Δ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (gr : ℝ → ℝ) (g : ℂ → ℂ)
    (hg : ∀ w : ℂ, ‖w - ((R 0 1 : ℝ) : ℂ)‖ ≤ 1 / 2 → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ p : ℝ, 1 / 2 ≤ p → g ((p : ℝ) : ℂ) = ((gr p : ℝ) : ℂ)) (hmid : 1 ≤ R 0 1) :
    |mixed12 (fun b k ↦ gr (R b k))| ≤ 576 * M * (6 * D) ^ 3 * Δ * a ^ 2 := by
  have hD : 1 ≤ D := hmid.trans ((le_abs_self _).trans hR.mid)
  have hD0 : 0 < D := by linarith
  obtain ⟨hv, hv0, hv6, hT₁⟩ := inv_six_facts hD hΔ hΔ'
  obtain ⟨-, -, -, hT₂⟩ := inv_six_facts hD ha ha'
  have hsum := diff23_sum_le hΔ ha hv hv0 hv6
  have hnode : ∀ (b : Fin 2) (k : Fin 3), 1 / 2 ≤ R b k := by
    intro b k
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
  have key := abs_mixed12_comp_le R gr g (by linarith : (4 : ℝ) ≤ 1 / (6 * D) / Δ) hT₂ hg
    (fun b k ↦ hreal (R b k) (hnode b k)) hR.d01 hR.d02 hR.d10 hR.d11 hR.d12 hsum
  refine key.trans (le_of_eq ?_)
  field_simp

/-- **THREE NODES.** For a real family with `Diff3Le F D a`, the middle value at least `1` and
    `72 D a ≤ 1`: `|secondDiff3 (gr ∘ F)| ≤ 64 M (6 D) ^ 2 a ^ 2`. -/
theorem abs_secondDiff3_comp_of_diff3 {F : Fin 3 → ℝ} {D a M : ℝ} (hF : Diff3Le F D a)
    (ha : 0 < a) (ha' : 72 * D * a ≤ 1) (gr : ℝ → ℝ) (g : ℂ → ℂ)
    (hg : ∀ w : ℂ, ‖w - ((F 1 : ℝ) : ℂ)‖ ≤ 1 / 2 → DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M)
    (hreal : ∀ p : ℝ, 1 / 2 ≤ p → g ((p : ℝ) : ℂ) = ((gr p : ℝ) : ℂ)) (hmid : 1 ≤ F 1) :
    |secondDiff3 (fun k ↦ gr (F k))| ≤ 64 * M * (6 * D) ^ 2 * a ^ 2 := by
  have hD : 1 ≤ D := hmid.trans ((le_abs_self _).trans hF.mid)
  have hD0 : 0 < D := by linarith
  obtain ⟨hv, hv0, hv6, hT⟩ := inv_six_facts hD ha ha'
  have hsum := diff3_sum_le ha hv hv0 hv6
  have h2 : |F 2 + F 0 - F 1 - F 1| ≤ 2 * D * a ^ 2 := hF.d2
  have hnode : ∀ k : Fin 3, 1 / 2 ≤ F k := by
    intro k
    have h := (norm_interp3_ofReal_sub_le F
      ((norm_nodeC_le k).trans (by linarith : (1 : ℝ) ≤ 1 / (6 * D) / a)) hF.d1 h2).trans hsum
    rw [interp3_nodeC] at h
    have h' : ‖((F k - F 1 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
      rw [Complex.ofReal_sub]
      exact h
    rw [Complex.norm_real, Real.norm_eq_abs] at h'
    linarith [(abs_le.mp h').1]
  have key := abs_secondDiff3_comp_le F gr g (by linarith : (8 : ℝ) ≤ 1 / (6 * D) / a) hg
    (fun k ↦ hreal (F k) (hnode k)) hF.d1 h2 hsum
  refine key.trans (le_of_eq ?_)
  field_simp

/-! ## Section 4. The root of half and its logarithm of a family with bounds of its differences -/

theorem abs_mixed22_sqrt_half_of_diff33 {R : Fin 3 → Fin 3 → ℝ} {D σ a : ℝ}
    (hR : Diff33Le R D σ a) (hσ : 0 < σ) (ha : 0 < a) (hσ' : 72 * D * σ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ R 1 1) :
    |mixed22 (fun b k ↦ Real.sqrt (R b k / 2))| ≤
      20736 * Real.sqrt ((D + 1 / 2) / 2) * (6 * D) ^ 4 * σ ^ 2 * a ^ 2 :=
  abs_mixed22_comp_of_diff33 hR hσ ha hσ' ha' (fun p ↦ Real.sqrt (p / 2)) rootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hR.mid) hw).1)
    (fun _ hp ↦ rootHalf_ofReal (by linarith)) hmid

theorem abs_mixed22_log_sqrt_half_of_diff33 {R : Fin 3 → Fin 3 → ℝ} {D σ a : ℝ}
    (hR : Diff33Le R D σ a) (hσ : 0 < σ) (ha : 0 < a) (hσ' : 72 * D * σ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ R 1 1) :
    |mixed22 (fun b k ↦ Real.log (Real.sqrt (R b k / 2)))| ≤
      20736 * (((D + 1 / 2) / 2 + 8) / 2) * (6 * D) ^ 4 * σ ^ 2 * a ^ 2 :=
  abs_mixed22_comp_of_diff33 hR hσ ha hσ' ha' (fun p ↦ Real.log (Real.sqrt (p / 2)))
    logRootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hR.mid) hw).2)
    (fun _ hp ↦ logRootHalf_ofReal (by linarith)) hmid

theorem abs_mixed12_sqrt_half_of_diff23 {R : Fin 2 → Fin 3 → ℝ} {D Δ a : ℝ}
    (hR : Diff23Le R D Δ a) (hΔ : 0 < Δ) (ha : 0 < a) (hΔ' : 72 * D * Δ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ R 0 1) :
    |mixed12 (fun b k ↦ Real.sqrt (R b k / 2))| ≤
      576 * Real.sqrt ((D + 1 / 2) / 2) * (6 * D) ^ 3 * Δ * a ^ 2 :=
  abs_mixed12_comp_of_diff23 hR hΔ ha hΔ' ha' (fun p ↦ Real.sqrt (p / 2)) rootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hR.mid) hw).1)
    (fun _ hp ↦ rootHalf_ofReal (by linarith)) hmid

theorem abs_mixed12_log_sqrt_half_of_diff23 {R : Fin 2 → Fin 3 → ℝ} {D Δ a : ℝ}
    (hR : Diff23Le R D Δ a) (hΔ : 0 < Δ) (ha : 0 < a) (hΔ' : 72 * D * Δ ≤ 1)
    (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ R 0 1) :
    |mixed12 (fun b k ↦ Real.log (Real.sqrt (R b k / 2)))| ≤
      576 * (((D + 1 / 2) / 2 + 8) / 2) * (6 * D) ^ 3 * Δ * a ^ 2 :=
  abs_mixed12_comp_of_diff23 hR hΔ ha hΔ' ha' (fun p ↦ Real.log (Real.sqrt (p / 2)))
    logRootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hR.mid) hw).2)
    (fun _ hp ↦ logRootHalf_ofReal (by linarith)) hmid

theorem abs_secondDiff3_sqrt_half_of_diff3 {F : Fin 3 → ℝ} {D a : ℝ} (hF : Diff3Le F D a)
    (ha : 0 < a) (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ F 1) :
    |secondDiff3 (fun k ↦ Real.sqrt (F k / 2))| ≤
      64 * Real.sqrt ((D + 1 / 2) / 2) * (6 * D) ^ 2 * a ^ 2 :=
  abs_secondDiff3_comp_of_diff3 hF ha ha' (fun p ↦ Real.sqrt (p / 2)) rootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hF.mid) hw).1)
    (fun _ hp ↦ rootHalf_ofReal (by linarith)) hmid

theorem abs_secondDiff3_log_sqrt_half_of_diff3 {F : Fin 3 → ℝ} {D a : ℝ}
    (hF : Diff3Le F D a) (ha : 0 < a) (ha' : 72 * D * a ≤ 1) (hmid : 1 ≤ F 1) :
    |secondDiff3 (fun k ↦ Real.log (Real.sqrt (F k / 2)))| ≤
      64 * (((D + 1 / 2) / 2 + 8) / 2) * (6 * D) ^ 2 * a ^ 2 :=
  abs_secondDiff3_comp_of_diff3 hF ha ha' (fun p ↦ Real.log (Real.sqrt (p / 2))) logRootHalf
    (fun _ hw ↦ (rootHalf_disc hmid ((le_abs_self _).trans hF.mid) hw).2)
    (fun _ hp ↦ logRootHalf_ofReal (by linarith)) hmid

/-! ## Section 5. The radius of the paths of a coarse link over three, two and one backgrounds -/

/-- The constant of the differences of the mean over the pairs of the paths: `d exp 5`. -/
def pairConst (d : ℕ) : ℝ := (d : ℝ) * Real.exp 5

/-- The radius of the paths of a coarse link for a field of matrices: the root of half the
    mean over the pairs of its paths. -/
def matPathRadius {d : ℕ} {Nf Nc : Fin 4 → ℕ} (M : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Nc) : ℝ := Real.sqrt (matPairMean M ℓ / 2)

/-- **THREE BACKGROUNDS: THE RADIUS.** With the hypotheses of `diff33Le_matPairMean`, the
    middle mean over the pairs at least `1`, and `σ`, `a` at most `1 / (72 d exp 5)`: the mixed
    second difference of the radius of the paths over three backgrounds and three points of
    the chart is at most a number times `σ ^ 2 a ^ 2`. -/
theorem abs_mixed22_matPathRadius_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (ε φ n : Link4D Nf → ℝ)
    (hW : ∀ x, UTriple (W x 2) (W x 1) (W x 0) (ε x) (φ x))
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (h1 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map ε).sum ≤ σ / 2)
    (h2 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map φ).sum ≤ σ ^ 2 / 2)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (hσ' : 72 * pairConst d * σ ≤ 1) (ha' : 72 * pairConst d * a ≤ 1)
    (hmid : 1 ≤ matPairMean (fun x ↦ W x 1 * F x 1) ℓ) :
    |mixed22 (fun b k ↦ matPathRadius (fun x ↦ W x b * F x k) ℓ)| ≤
      20736 * Real.sqrt ((pairConst d + 1 / 2) / 2) * (6 * pairConst d) ^ 4 * σ ^ 2 * a ^ 2 :=
  abs_mixed22_sqrt_half_of_diff33 (diff33Le_matPairMean W F ε φ n hW hF ℓ hσ ha h1 h2 h3)
    hσ ha hσ' ha' hmid

/-- **THREE BACKGROUNDS: THE LOGARITHM OF THE RADIUS.** -/
theorem abs_mixed22_log_matPathRadius_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (ε φ n : Link4D Nf → ℝ)
    (hW : ∀ x, UTriple (W x 2) (W x 1) (W x 0) (ε x) (φ x))
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (h1 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map ε).sum ≤ σ / 2)
    (h2 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map φ).sum ≤ σ ^ 2 / 2)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (hσ' : 72 * pairConst d * σ ≤ 1) (ha' : 72 * pairConst d * a ≤ 1)
    (hmid : 1 ≤ matPairMean (fun x ↦ W x 1 * F x 1) ℓ) :
    |mixed22 (fun b k ↦ Real.log (matPathRadius (fun x ↦ W x b * F x k) ℓ))| ≤
      20736 * (((pairConst d + 1 / 2) / 2 + 8) / 2) * (6 * pairConst d) ^ 4 * σ ^ 2 * a ^ 2 :=
  abs_mixed22_log_sqrt_half_of_diff33
    (diff33Le_matPairMean W F ε φ n hW hF ℓ hσ ha h1 h2 h3) hσ ha hσ' ha' hmid

/-- **TWO BACKGROUNDS: THE RADIUS.** With the hypotheses of `diff23Le_matPairMean`, the mean
    over the pairs at the first background and the middle point at least `1`, and `Δ`, `a` at
    most `1 / (72 d exp 5)`: the difference over the two backgrounds of the second difference
    of the radius of the paths in the chart is at most a number times `Δ a ^ 2`. -/
theorem abs_mixed12_matPathRadius_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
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
    |mixed12 (fun b k ↦ matPathRadius (fun x ↦ W x b * F x k) ℓ)| ≤
      576 * Real.sqrt ((pairConst d + 1 / 2) / 2) * (6 * pairConst d) ^ 3 * Δ * a ^ 2 :=
  abs_mixed12_sqrt_half_of_diff23
    (diff23Le_matPairMean W F δ n hW0 hW1 hδ hF ℓ hΔ ha h1 h3) hΔ ha hΔ' ha' hmid

/-- **TWO BACKGROUNDS: THE LOGARITHM OF THE RADIUS.** -/
theorem abs_mixed12_log_matPathRadius_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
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
    |mixed12 (fun b k ↦ Real.log (matPathRadius (fun x ↦ W x b * F x k) ℓ))| ≤
      576 * (((pairConst d + 1 / 2) / 2 + 8) / 2) * (6 * pairConst d) ^ 3 * Δ * a ^ 2 :=
  abs_mixed12_log_sqrt_half_of_diff23
    (diff23Le_matPairMean W F δ n hW0 hW1 hδ hF ℓ hΔ ha h1 h3) hΔ ha hΔ' ha' hmid

/-- **ONE BACKGROUND: THE RADIUS.** With the hypotheses of `diff3Le_matPairMean`, the mean
    over the pairs at the middle point at least `1` and `a` at most `1 / (72 d exp 5)`: the
    second difference of the radius of the paths in the chart is at most a number times
    `a ^ 2`. -/
theorem abs_secondDiff3_matPathRadius_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (n : Link4D Nf → ℝ)
    (hW : ∀ x, W x ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {a : ℝ} (ha : 0 < a)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (ha' : 72 * pairConst d * a ≤ 1)
    (hmid : 1 ≤ matPairMean (fun x ↦ W x * F x 1) ℓ) :
    |secondDiff3 (fun k ↦ matPathRadius (fun x ↦ W x * F x k) ℓ)| ≤
      64 * Real.sqrt ((pairConst d + 1 / 2) / 2) * (6 * pairConst d) ^ 2 * a ^ 2 :=
  abs_secondDiff3_sqrt_half_of_diff3 (diff3Le_matPairMean W F n hW hF ℓ ha h3) ha ha' hmid

/-- **ONE BACKGROUND: THE LOGARITHM OF THE RADIUS.** -/
theorem abs_secondDiff3_log_matPathRadius_le {d : ℕ} {Nf Nc : Fin 4 → ℕ}
    (W : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (F : Link4D Nf → Fin 3 → Matrix (Fin d) (Fin d) ℂ) (n : Link4D Nf → ℝ)
    (hW : ∀ x, W x ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {a : ℝ} (ha : 0 < a)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (ha' : 72 * pairConst d * a ≤ 1)
    (hmid : 1 ≤ matPairMean (fun x ↦ W x * F x 1) ℓ) :
    |secondDiff3 (fun k ↦ Real.log (matPathRadius (fun x ↦ W x * F x k) ℓ))| ≤
      64 * (((pairConst d + 1 / 2) / 2 + 8) / 2) * (6 * pairConst d) ^ 2 * a ^ 2 :=
  abs_secondDiff3_log_sqrt_half_of_diff3 (diff3Le_matPairMean W F n hW hF ℓ ha h3) ha ha'
    hmid

/-! ## Section 6. Fields of the matrix range -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The radius of the paths of a field of the matrix range is that of its matrices. -/
theorem rangePathRadius_eq_matPathRadius (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) :
    rangePathRadius L U ℓ =
      matPathRadius (fun e ↦ ((U e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) ℓ := by
  unfold rangePathRadius matPathRadius
  rw [pathPairMean_eq_matPairMean]

/-- For fields of the matrix range whose matrices are the products `W x b * F x k`: the mean
    over the pairs of the paths and the radius of the paths are those of the products. -/
theorem pathPairMean_eq_of_matrices (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L)
    (X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hU : ∀ x, ((U x).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = X x) (ℓ : Link4D Nc) :
    pathPairMean (matrixPlaq L) U ℓ = matPairMean X ℓ := by
  rw [pathPairMean_eq_matPairMean]
  congr 1
  funext x
  exact hU x

theorem rangePathRadius_eq_of_matrices (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L)
    (X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hU : ∀ x, ((U x).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = X x) (ℓ : Link4D Nc) :
    rangePathRadius L U ℓ = matPathRadius X ℓ := by
  unfold rangePathRadius matPathRadius
  rw [pathPairMean_eq_of_matrices L U X hU ℓ]

/-- **THREE BACKGROUNDS, FIELDS OF THE MATRIX RANGE.** For nine fields `U b k` of the matrix
    range whose links are the products `W x b * F x k`, with the hypotheses of
    `abs_mixed22_matPathRadius_le` and the mean over the pairs of the middle field at least
    `1`: the mixed second differences of the radius of the paths and of its logarithm. -/
theorem abs_mixed22_rangePathRadius_le (L : IsCompactConnectedSimpleLieGroup G)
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
    |mixed22 (fun b k ↦ rangePathRadius L (U b k) ℓ)| ≤
        20736 * Real.sqrt ((pairConst L.repDim + 1 / 2) / 2) * (6 * pairConst L.repDim) ^ 4 *
          σ ^ 2 * a ^ 2 ∧
      |mixed22 (fun b k ↦ Real.log (rangePathRadius L (U b k) ℓ))| ≤
        20736 * (((pairConst L.repDim + 1 / 2) / 2 + 8) / 2) * (6 * pairConst L.repDim) ^ 4 *
          σ ^ 2 * a ^ 2 := by
  have e : ∀ b k, rangePathRadius L (U b k) ℓ = matPathRadius (fun x ↦ W x b * F x k) ℓ :=
    fun b k ↦ rangePathRadius_eq_of_matrices L (U b k) _ (hU b k) ℓ
  have hm : 1 ≤ matPairMean (fun x ↦ W x 1 * F x 1) ℓ := by
    rw [← pathPairMean_eq_of_matrices L (U 1 1) _ (hU 1 1) ℓ]
    exact hmid
  simp only [e]
  exact ⟨abs_mixed22_matPathRadius_le W F ε φ n hW hF ℓ hσ ha h1 h2 h3 hσ' ha' hm,
    abs_mixed22_log_matPathRadius_le W F ε φ n hW hF ℓ hσ ha h1 h2 h3 hσ' ha' hm⟩

/-- **TWO BACKGROUNDS, FIELDS OF THE MATRIX RANGE.** -/
theorem abs_mixed12_rangePathRadius_le (L : IsCompactConnectedSimpleLieGroup G)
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
    |mixed12 (fun b k ↦ rangePathRadius L (U b k) ℓ)| ≤
        576 * Real.sqrt ((pairConst L.repDim + 1 / 2) / 2) * (6 * pairConst L.repDim) ^ 3 *
          Δ * a ^ 2 ∧
      |mixed12 (fun b k ↦ Real.log (rangePathRadius L (U b k) ℓ))| ≤
        576 * (((pairConst L.repDim + 1 / 2) / 2 + 8) / 2) * (6 * pairConst L.repDim) ^ 3 *
          Δ * a ^ 2 := by
  have e : ∀ b k, rangePathRadius L (U b k) ℓ = matPathRadius (fun x ↦ W x b * F x k) ℓ :=
    fun b k ↦ rangePathRadius_eq_of_matrices L (U b k) _ (hU b k) ℓ
  have hm : 1 ≤ matPairMean (fun x ↦ W x 0 * F x 1) ℓ := by
    rw [← pathPairMean_eq_of_matrices L (U 0 1) _ (hU 0 1) ℓ]
    exact hmid
  simp only [e]
  exact ⟨abs_mixed12_matPathRadius_le W F δ n hW0 hW1 hδ hF ℓ hΔ ha h1 h3 hΔ' ha' hm,
    abs_mixed12_log_matPathRadius_le W F δ n hW0 hW1 hδ hF ℓ hΔ ha h1 h3 hΔ' ha' hm⟩

/-- **ONE BACKGROUND, FIELDS OF THE MATRIX RANGE.** -/
theorem abs_secondDiff3_rangePathRadius_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Fin 3 → Link4D Nf → carrierRange L)
    (W : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (F : Link4D Nf → Fin 3 → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hU : ∀ k x, ((U k x).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = W x * F x k)
    (n : Link4D Nf → ℝ)
    (hW : ∀ x, W x ∈ Matrix.unitaryGroup (Fin L.repDim) ℂ)
    (hF : ∀ x, UTriple (F x 2) (F x 1) (F x 0) (2 * n x) (3 * n x ^ 2))
    (ℓ : Link4D Nc) {a : ℝ} (ha : 0 < a)
    (h3 : ∀ η τ, ((stapledPathLinks Nf ℓ η τ).map n).sum ≤ a / 2)
    (ha' : 72 * pairConst L.repDim * a ≤ 1)
    (hmid : 1 ≤ pathPairMean (matrixPlaq L) (U 1) ℓ) :
    |secondDiff3 (fun k ↦ rangePathRadius L (U k) ℓ)| ≤
        64 * Real.sqrt ((pairConst L.repDim + 1 / 2) / 2) * (6 * pairConst L.repDim) ^ 2 *
          a ^ 2 ∧
      |secondDiff3 (fun k ↦ Real.log (rangePathRadius L (U k) ℓ))| ≤
        64 * (((pairConst L.repDim + 1 / 2) / 2 + 8) / 2) * (6 * pairConst L.repDim) ^ 2 *
          a ^ 2 := by
  have e : ∀ k, rangePathRadius L (U k) ℓ = matPathRadius (fun x ↦ W x * F x k) ℓ :=
    fun k ↦ rangePathRadius_eq_of_matrices L (U k) _ (hU k) ℓ
  have hm : 1 ≤ matPairMean (fun x ↦ W x * F x 1) ℓ := by
    rw [← pathPairMean_eq_of_matrices L (U 1) _ (hU 1) ℓ]
    exact hmid
  simp only [e]
  exact ⟨abs_secondDiff3_matPathRadius_le W F n hW hF ℓ ha h3 ha' hm,
    abs_secondDiff3_log_matPathRadius_le W F n hW hF ℓ ha h3 ha' hm⟩

end Lattice


end

end Aperanton.RadiusOfThePathsOverSeveralBackgrounds4D
