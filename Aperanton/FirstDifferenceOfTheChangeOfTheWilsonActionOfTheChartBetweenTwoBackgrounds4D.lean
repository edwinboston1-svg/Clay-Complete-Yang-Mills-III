/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
import Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D

/-!
# The first difference of the change of the Wilson action of the chart between two backgrounds

Namespace
`Aperanton.FirstDifferenceOfTheChangeOfTheWilsonActionOfTheChartBetweenTwoBackgrounds4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Wilson's action `wilsonAction4D (matrixPlaq L) β` of the chart field of the block step
(`blockFibreGroupField`: the background times the exponential of the chart vector of the
link), the plaquette words and the triples of unitary matrices of root 2025, the chart links
as triples and the distance `plaqBgDist` of two backgrounds on a plaquette (root 2028), the
sums over the plaquettes and over the links of root 2035.

## What it proves

1. `plaqLinkAbs`, `plaqLinkAbs_nonneg`, `plaqLinkAbs_sq_le`, `sum_plaqLinkAbs_sq_le`: the sum
   over the four links of a plaquette of the norms of the chart vectors; its square is at most
   `4 plaqLinkSq`, and the sum of the squares over the plaquettes at most `24 ∑_j v_j²`.
2. `plaquette_chart_change_first_diff_le`: THE FIRST DIFFERENCE OF THE CHANGE OF A PLAQUETTE
   TERM. For two backgrounds and chart vectors `u`, `v` of the box (`sqrt m r ≤ 1/16`):
   `|(Re tr U'_p - Re tr U_p)(u + v) - (Re tr U'_p - Re tr U_p)(u)|
     ≤ 2 plaqBgDist p * plaqLinkAbs v p`.
3. `plaqBgDist_sq_le`, `sum_plaqBgDist_sq_le`: the square of the distance on a plaquette is at
   most four times the sum of the squares on its four links, and the sum over the plaquettes
   at most `24` times the sum over the links of the squared Frobenius distances of the two
   backgrounds.
4. `abs_wilsonAction_chart_change_first_diff_le`: THE WILSON ACTION. The first difference in
   the chart coordinates of the change of the Wilson action between two backgrounds is at
   most `|β|` times the sum over the plaquettes of `2 plaqBgDist p * plaqLinkAbs v p`.
5. `sq_wilsonAction_chart_change_first_diff_le`: its square is at most
   `2304 β² (∑_e frobNorm (V'_e - V_e)²) (∑_j v_j²)`.

## The row

Root 2028 and root 2035 hold the SECOND differences in the chart coordinates of the change of
a plaquette term and of the Wilson action between two backgrounds (the term of the kind of
the envelope of a marginal step). The marginal steps of root 864, of root 872 and of the sets
1223xk and 1223xl take, beside it, the odd difference of the two-level density in the coarse
variable as a function of the fine coordinates, through the square of its first differences.
For a chart whose background moves with the coarse variable the Wilson part of that odd
difference is half the change of the Wilson action between the two backgrounds, and (5) is
the bound of the square of its first differences: of the first order in the move of the
background and of the first order in the displacement of the chart coordinates.

## The constant at the values its hypotheses force

For the fibre form `q_fib dx = c β ∑_j dx_j²` (a fibre of the stiffness `c β` in the chart
coordinates), the odd difference `s = (W' - W) / 2` has `(s x - s x')² ≤ V_s q_fib (x - x')`
with `V_s = (576 β / c) ∑_e frobNorm (V'_e - V_e)²`: of the first order in `β` and in the
squared distance of the backgrounds in the norm of the links. On a constant move of one link
by a matrix of the Frobenius norm `ε` it reads `576 β ε² / c`.

## The controls

With `V' = V` both sides of (2), (4), (5) are zero. With `v = 0` both sides are zero.

## The field it works towards

The constant `C_cross` of the stage step of root 872 (and of the sets 1223xk, 1223xl) for the
Wilson part of a two-level density whose fine chart moves with the coarse variable, on the
way to the stiffness of the integrated slices at the rungs below the top (part (d) of the
rung theorem; the fields `hrung`, `hpos`, `hneg` of root 2215; the moment clause of root 626).

## Domain of the theorems

Every compact connected simple Lie group, all four-dimensional periodic lattices, every pair
of background fields with values in the matrix range, chart vectors of the whole lattice with
coordinates of size at most `r`, `sqrt m r ≤ 1/16`.
-/

set_option autoImplicit false

namespace Aperanton.FirstDifferenceOfTheChangeOfTheWilsonActionOfTheChartBetweenTwoBackgrounds4D

noncomputable section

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
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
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
open Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D

/-! ## Section 1. The four links of a plaquette -/

/-- The square of a sum of four numbers is at most four times the sum of their squares. -/
theorem add_four_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

/-- **(1) `plaqLinkAbs`.** The sum over the four links of a plaquette of the norms of the chart
    vectors. -/
def plaqLinkAbs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) (p : Plaquette4D Nf) : ℝ :=
  ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.1)‖ +
    ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ +
    ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ +
    ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.2)‖

/-- `plaqLinkAbs` is not negative. -/
theorem plaqLinkAbs_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) (p : Plaquette4D Nf) :
    0 ≤ plaqLinkAbs L Nc Nf v p := by
  unfold plaqLinkAbs
  exact add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)) (norm_nonneg _)

/-- **(1) `plaqLinkAbs_sq_le`.** The square of `plaqLinkAbs` is at most `4 plaqLinkSq`. -/
theorem plaqLinkAbs_sq_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) (p : Plaquette4D Nf) :
    plaqLinkAbs L Nc Nf v p ^ 2 ≤ 4 * plaqLinkSq L Nc Nf v p := by
  unfold plaqLinkAbs plaqLinkSq
  exact add_four_sq_le _ _ _ _

/-- **(1) `sum_plaqLinkAbs_sq_le`.** The sum over the plaquettes of the squares of
    `plaqLinkAbs` is at most `24` times the sum of the squares of the coordinates. -/
theorem sum_plaqLinkAbs_sq_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) :
    ∑ p : Plaquette4D Nf, plaqLinkAbs L Nc Nf v p ^ 2 ≤ 24 * ∑ j, v j ^ 2 := by
  have ha : ∑ p : Plaquette4D Nf, plaqLinkAbs L Nc Nf v p ^ 2 ≤
      ∑ p : Plaquette4D Nf, 4 * plaqLinkSq L Nc Nf v p :=
    Finset.sum_le_sum fun p _ ↦ plaqLinkAbs_sq_le L Nc Nf v p
  have hb : ∑ p : Plaquette4D Nf, 4 * plaqLinkSq L Nc Nf v p = 24 * ∑ j, v j ^ 2 := by
    rw [← Finset.mul_sum, sum_plaqLinkSq, sum_norm_sq_blockFibreEuclField]
    ring
  exact ha.trans_eq hb

/-! ## Section 2. One plaquette term -/

/-- **(2) `plaquette_chart_change_first_diff_le`.** THE FIRST DIFFERENCE OF THE CHANGE OF A
    PLAQUETTE TERM BETWEEN TWO BACKGROUNDS: of the first order in the distance of the
    backgrounds on the four links and of the first order in the chart coordinates. -/
theorem plaquette_chart_change_first_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg V_bg' : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hv : ∀ j, |v j| ≤ r) :
    |(matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' (u + v)) p) -
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (u + v)) p)) -
        (matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' u) p) -
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg u) p))| ≤
      2 * plaqBgDist L V_bg V_bg' p * plaqLinkAbs L Nc Nf v p := by
  have t := chartLink_utriple L Nc Nf u v hr0 hr hu hv
  have key := abs_re_trace_plaqWord_sub_first_le
    (V_bg (p.1, p.2.1.1)).1.2 (V_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.2
    (V_bg (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.2
    (V_bg' (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.2
    (V_bg' (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.2 (V_bg' (p.1, p.2.1.2)).1.2
    (W₄ := (V_bg (p.1, p.2.1.2)).1.1) (W₁' := (V_bg' (p.1, p.2.1.1)).1.1)
    (t (p.1, p.2.1.1)) (t (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (t (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (t (p.1, p.2.1.2))
  rw [matrixPlaq_plaquetteHolonomy4D_eq, matrixPlaq_plaquetteHolonomy4D_eq,
    matrixPlaq_plaquetteHolonomy4D_eq, matrixPlaq_plaquetteHolonomy4D_eq]
  simp only [blockFibreGroupField_link_matrix]
  refine key.trans (le_of_eq ?_)
  unfold plaqBgDist plaqLinkAbs
  ring

/-! ## Section 3. The distance of two backgrounds, summed -/

/-- **(3) `plaqBgDist_sq_le`.** The square of the distance of two backgrounds on a plaquette is
    at most four times the sum of the squares of the distances on its four links. -/
theorem plaqBgDist_sq_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V V' : Link4D N → carrierRange L) (p : Plaquette4D N) :
    plaqBgDist L V V' p ^ 2 ≤
      4 * ∑ k : Fin 4,
        frobNorm (((V' (plaqFourLinks4D p k)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
          (V (plaqFourLinks4D p k)).1.1) ^ 2 := by
  rw [Fin.sum_univ_four]
  unfold plaqBgDist
  exact add_four_sq_le _ _ _ _

/-- **(3) `sum_plaqBgDist_sq_le`.** The sum over the plaquettes of the squares of the distances
    of two backgrounds is at most `24` times the sum over the links of the squared Frobenius
    distances. -/
theorem sum_plaqBgDist_sq_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (V V' : Link4D N → carrierRange L) :
    ∑ p : Plaquette4D N, plaqBgDist L V V' p ^ 2 ≤
      24 * ∑ e : Link4D N,
        frobNorm (((V' e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - (V e).1.1) ^ 2 := by
  have h1 : ∑ p : Plaquette4D N, plaqBgDist L V V' p ^ 2 ≤
      ∑ p : Plaquette4D N, 4 * ∑ k : Fin 4,
        frobNorm (((V' (plaqFourLinks4D p k)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
          (V (plaqFourLinks4D p k)).1.1) ^ 2 :=
    Finset.sum_le_sum fun p _ ↦ plaqBgDist_sq_le L V V' p
  have h2 := sum_plaq_weight_four_links (fun _ : Plaquette4D N ↦ (1 : ℝ))
    (fun e : Link4D N ↦
      frobNorm (((V' e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - (V e).1.1) ^ 2)
  simp only [one_mul, plaqLinkWeight_one] at h2
  have h3 : ∑ p : Plaquette4D N, 4 * ∑ k : Fin 4,
        frobNorm (((V' (plaqFourLinks4D p k)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
          (V (plaqFourLinks4D p k)).1.1) ^ 2 =
      24 * ∑ e : Link4D N,
        frobNorm (((V' e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - (V e).1.1) ^ 2 := by
    rw [← Finset.mul_sum, h2, ← Finset.mul_sum]
    ring
  exact h1.trans_eq h3

/-! ## Section 4. The Wilson action -/

/-- **(4) `abs_wilsonAction_chart_change_first_diff_le`.** THE FIRST DIFFERENCE IN THE CHART
    COORDINATES OF THE CHANGE OF THE WILSON ACTION BETWEEN TWO BACKGROUNDS. -/
theorem abs_wilsonAction_chart_change_first_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg V_bg' : Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hv : ∀ j, |v j| ≤ r) :
    |(wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' (u + v)) -
          wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg (u + v))) -
        (wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' u) -
          wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg u))| ≤
      |β| * ∑ p : Plaquette4D Nf,
        2 * plaqBgDist L V_bg V_bg' p * plaqLinkAbs L Nc Nf v p := by
  have key : ∀ x : Fin (blockFibreDim L Nc Nf) → ℝ,
      wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' x) -
        wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x) =
      β * ∑ p : Plaquette4D Nf,
        (matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' x) p) -
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)) := by
    intro x
    unfold wilsonAction4D
    rw [Finset.sum_sub_distrib, mul_sub]
  rw [key (u + v), key u, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
    plaquette_chart_change_first_diff_le L Nc Nf V_bg V_bg' p hr0 hr u v hu hv)

/-- **(5) `sq_wilsonAction_chart_change_first_diff_le`.** The square of the first difference in
    the chart coordinates of the change of the Wilson action between two backgrounds is at
    most `2304 β²` times the sum over the links of the squared Frobenius distances of the
    backgrounds times the sum of the squares of the coordinates of the displacement. -/
theorem sq_wilsonAction_chart_change_first_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg V_bg' : Link4D Nf → carrierRange L) (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hv : ∀ j, |v j| ≤ r) :
    ((wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' (u + v)) -
          wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg (u + v))) -
        (wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' u) -
          wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg u))) ^ 2 ≤
      2304 * β ^ 2 *
        (∑ e : Link4D Nf,
          frobNorm (((V_bg' e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
            (V_bg e).1.1) ^ 2) *
        ∑ j, v j ^ 2 := by
  have h1 := abs_wilsonAction_chart_change_first_diff_le L Nc Nf V_bg V_bg' β hr0 hr u v hu hv
  obtain ⟨X, hX⟩ : ∃ X : ℝ,
      X = (wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' (u + v)) -
          wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg (u + v))) -
        (wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg' u) -
          wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg u)) := ⟨_, rfl⟩
  rw [← hX] at h1
  rw [← hX]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      S = ∑ p : Plaquette4D Nf, plaqBgDist L V_bg V_bg' p * plaqLinkAbs L Nc Nf v p :=
    ⟨_, rfl⟩
  have hsum : ∑ p : Plaquette4D Nf,
        2 * plaqBgDist L V_bg V_bg' p * plaqLinkAbs L Nc Nf v p = 2 * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum] at h1
  obtain ⟨F, hF⟩ : ∃ F : ℝ,
      F = ∑ e : Link4D Nf,
        frobNorm (((V_bg' e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
          (V_bg e).1.1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ j, v j ^ 2 := ⟨_, rfl⟩
  rw [← hF, ← hT]
  have hF0 : 0 ≤ F := by
    rw [hF]
    exact Finset.sum_nonneg fun e _ ↦ sq_nonneg _
  have hCS : S ^ 2 ≤
      (∑ p : Plaquette4D Nf, plaqBgDist L V_bg V_bg' p ^ 2) *
        ∑ p : Plaquette4D Nf, plaqLinkAbs L Nc Nf v p ^ 2 := by
    rw [hS]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Plaquette4D Nf))
      (fun p ↦ plaqBgDist L V_bg V_bg' p) (fun p ↦ plaqLinkAbs L Nc Nf v p)
  have hD : ∑ p : Plaquette4D Nf, plaqBgDist L V_bg V_bg' p ^ 2 ≤ 24 * F := by
    rw [hF]
    exact sum_plaqBgDist_sq_le L V_bg V_bg'
  have hA : ∑ p : Plaquette4D Nf, plaqLinkAbs L Nc Nf v p ^ 2 ≤ 24 * T := by
    rw [hT]
    exact sum_plaqLinkAbs_sq_le L Nc Nf v
  have hA0 : 0 ≤ ∑ p : Plaquette4D Nf, plaqLinkAbs L Nc Nf v p ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  have hprod : S ^ 2 ≤ 24 * F * (24 * T) :=
    hCS.trans (mul_le_mul hD hA hA0 (by linarith))
  have hXsq : X ^ 2 ≤ (|β| * (2 * S)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg X) h1 2
    rw [sq_abs] at h
    exact h
  have hb2 : (|β| * (2 * S)) ^ 2 = 4 * β ^ 2 * S ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
    ring
  have hβ0 : 0 ≤ 4 * β ^ 2 := by positivity
  calc X ^ 2 ≤ (|β| * (2 * S)) ^ 2 := hXsq
    _ = 4 * β ^ 2 * S ^ 2 := hb2
    _ ≤ 4 * β ^ 2 * (24 * F * (24 * T)) := mul_le_mul_of_nonneg_left hprod hβ0
    _ = 2304 * β ^ 2 * F * T := by ring

end

end Aperanton.FirstDifferenceOfTheChangeOfTheWilsonActionOfTheChartBetweenTwoBackgrounds4D
