/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
import Aperanton.FirstVariationOfAFunctionWithSecondDifferencesBoundedByAForm4D
import Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
/-!
# Second differences of a plaquette term of the chart field at one and at two backgrounds

Namespace
`Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D`.

## What it binds

The chart field of the block step (`blockFibreGroupField`: the background times the exponential
of the chart vector of the link, `blockFibreEuclField`, `expEucl`, `chartToLie`), the plaquette
holonomy and the plaquette function of the matrix range (`plaquetteHolonomy4D`, `matrixPlaq`),
the triples of unitary matrices and the plaquette words of root 2025, and the forms of the
second degree and the bounds of second differences of root 2022 (`IsQuadForm`,
`SecondDiffLe`).

## What it proves

1. `frobNorm_one`, `isQuadForm_const_mul`, `isQuadForm_norm_sq_comp`: the Frobenius norm of the
   unit matrix is `sqrt d`; a nonnegative multiple of a form of the second degree is one, and so
   is the square of the norm of an additive image in an inner product space.
2. `blockFibreEuclField_add`, `blockFibreEuclField_sub`, `blockFibreEuclField_smul`,
   `norm_blockFibreEuclField_le`: the chart vector of a link is linear in the chart vector, and
   on the box of a radius `r` its norm is at most `sqrt m * r`, `m` the dimension of the group.
3. `expEucl_utriple`, `chartLink_utriple`: for chart vectors `u`, `v` of the box with
   `sqrt m * r <= 1/16`, the exponential factor of every link at `u + v`, `u`, `u - v` is a
   triple of unitary matrices with the bounds `2 |v_e|` and `3 |v_e| ^ 2`, `|v_e|` the norm of
   the chart vector of the link of `v`.
4. `blockFibreGroupField_link_matrix`, `matrixPlaq_plaquetteHolonomy4D_eq`: the matrix of a
   link of the chart field is the matrix of the background times the exponential factor; the
   plaquette function of a holonomy is the real trace of the plaquette word of its four link
   matrices.
5. `plaqLinkSq`, `plaqBgDist`, `isQuadForm_plaqLinkSq`, `plaqLinkSq_le`: the sum of `|v_e| ^ 2`
   over the four links of a plaquette is a form of the second degree in `v`, at most
   `4 m r ^ 2` on the box; the sum over the four links of the Frobenius distances of two
   backgrounds.
6. `plaquette_chart_second_diff_le`, `secondDiffLe_plaquette_chart`: THE SECOND DIFFERENCE OF A
   PLAQUETTE TERM. At every background and for `u`, `v` of the box, the second difference of
   `Re tr U_p` in the chart coordinates is at most `15 sqrt d` times `plaqLinkSq v p`.
7. `plaquette_chart_change_second_diff_le`, `secondDiffLe_plaquette_chart_change`: THE CHANGE
   UNDER A MOVE OF THE BACKGROUND. For two backgrounds the second difference in the chart
   coordinates of `Re tr U'_p - Re tr U_p` is at most `15` times the distance `plaqBgDist` of
   the two backgrounds on the four links times `plaqLinkSq v p`: of the first order in the move
   of the background and of the second order in the chart coordinates.

## The field it works towards

The chart potential of the block step is the Wilson action of the chart field plus the kernel
and the Jacobian terms, and the Wilson action is the coupling times the sum of the plaquette
terms. Statement 6 is the hypothesis `SecondDiffLe` of root 2022 for a plaquette term, and
statement 7 is that hypothesis for the change of a plaquette term between two backgrounds, with
a form that carries the size of the move of the background. With them the change of the Wilson
part of the chart potential under a move of the background that follows the minimiser is of the
second order about the centre of the chart, term by term. It works towards the dial share
errors `hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and, through them, the
rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every compact connected simple Lie group, all four-dimensional periodic lattices, every
background field with values in the matrix range, chart vectors of the whole lattice.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D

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

noncomputable section

/-! ## Section 1. The Frobenius norm of the unit matrix; forms of the second degree -/

private lemma dite_pos_pc {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : dite P a b = a h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_pc {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : dite P a b = b h := by
  simp only [h, ↓reduceDIte]

/-- The Frobenius norm of the unit matrix. -/
theorem frobNorm_one (d : ℕ) :
    frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) = Real.sqrt (d : ℝ) := by
  have hsq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
    rw [← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
    exact Complex.natCast_re d
  rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]

/-- A nonnegative multiple of a form of the second degree. -/
theorem isQuadForm_const_mul {E : Type*} [AddCommGroup E] [Module ℝ E] {q : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hq : IsQuadForm q) : IsQuadForm (fun v ↦ c * q v) where
  nonneg v := mul_nonneg hc (hq.nonneg v)
  half v := by
    rw [hq.half]
    ring
  para u w := by
    have a := hq.para u w
    linear_combination c * a

/-- The square of the norm of an additive image in an inner product space is a form of the
    second degree. -/
theorem isQuadForm_norm_sq_comp {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E → F)
    (hadd : ∀ u w, T (u + w) = T u + T w) (hsub : ∀ u w, T (u - w) = T u - T w)
    (hhalf : ∀ v, T ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • T v) :
    IsQuadForm (fun v ↦ ‖T v‖ ^ 2) where
  nonneg v := sq_nonneg _
  half v := by
    rw [hhalf, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  para u w := by
    rw [hadd, hsub]
    have h := parallelogram_law_with_norm ℝ (T u) (T w)
    linarith [h]

/-! ## Section 2. The chart vector of a link -/

/-- The chart vector of a link is additive in the chart vector. -/
theorem blockFibreEuclField_add
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (x x' : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf) :
    blockFibreEuclField L Nc Nf (x + x') e =
      blockFibreEuclField L Nc Nf x e + blockFibreEuclField L Nc Nf x' e := by
  unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [dite_pos_pc he, dite_pos_pc he, dite_pos_pc he, ← WithLp.toLp_add]
    rfl
  · rw [dite_neg_pc he, dite_neg_pc he, dite_neg_pc he, add_zero]

/-- The chart vector of a link of a difference of chart vectors. -/
theorem blockFibreEuclField_sub
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (x x' : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf) :
    blockFibreEuclField L Nc Nf (x - x') e =
      blockFibreEuclField L Nc Nf x e - blockFibreEuclField L Nc Nf x' e := by
  unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [dite_pos_pc he, dite_pos_pc he, dite_pos_pc he, ← WithLp.toLp_sub]
    rfl
  · rw [dite_neg_pc he, dite_neg_pc he, dite_neg_pc he, sub_zero]

/-- The chart vector of a link of a multiple of a chart vector. -/
theorem blockFibreEuclField_smul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (c : ℝ) (x : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf) :
    blockFibreEuclField L Nc Nf (c • x) e = c • blockFibreEuclField L Nc Nf x e := by
  unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [dite_pos_pc he, dite_pos_pc he, ← WithLp.toLp_smul]
    rfl
  · rw [dite_neg_pc he, dite_neg_pc he, smul_zero]

/-- On the box of a radius `r` the chart vector of a link has a norm of at most
    `sqrt m * r`. -/
theorem norm_blockFibreEuclField_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hx : ∀ j, |x j| ≤ r)
    (e : Link4D Nf) :
    ‖blockFibreEuclField L Nc Nf x e‖ ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r := by
  unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [dite_pos_pc he]
    have hsq : ‖WithLp.toLp 2 (coordBlockSlice x (nonTreeIndexEquiv Nc Nf ⟨e, he⟩))‖ ^ 2 ≤
        (Real.sqrt (blockFibreLieDim L : ℝ) * r) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      refine (Finset.sum_le_sum (g := fun _ ↦ r ^ 2) fun i _ ↦ ?_).trans_eq ?_
      · change (coordBlockSlice x (nonTreeIndexEquiv Nc Nf ⟨e, he⟩) i) ^ 2 ≤ r ^ 2
        unfold coordBlockSlice
        exact sq_le_sq' (abs_le.mp (hx _)).1 (abs_le.mp (hx _)).2
      · simp [Finset.sum_const, nsmul_eq_mul]
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr0)] at habs
    exact habs
  · rw [dite_neg_pc he, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hr0

/-! ## Section 3. The exponential factor of a link as a triple -/

/-- **The triple of the exponential chart.** For `2 ‖ξ‖ + ‖η‖ ≤ 1/2` the matrices of the
    exponential chart at `ξ + η`, `ξ`, `ξ - η` are a triple with the bounds `2 ‖η‖` and
    `3 ‖η‖ ^ 2`. -/
theorem expEucl_utriple {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (ξ η : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))) (h : 2 * ‖ξ‖ + ‖η‖ ≤ 1 / 2) :
    UTriple ((expEucl H hCl (ξ + η)).1.1 : Matrix (Fin d) (Fin d) ℂ)
      ((expEucl H hCl ξ).1.1) ((expEucl H hCl (ξ - η)).1.1)
      (2 * ‖η‖) (3 * ‖η‖ ^ 2) := by
  have eP : ((expEucl H hCl (ξ + η)).1.1 : Matrix (Fin d) (Fin d) ℂ) =
      NormedSpace.exp ((chartToLie H hCl ξ).1 + (chartToLie H hCl η).1) := by
    change NormedSpace.exp ((chartToLie H hCl (ξ + η)).1) = _
    rw [map_add, Submodule.coe_add]
  have eM : ((expEucl H hCl (ξ - η)).1.1 : Matrix (Fin d) (Fin d) ℂ) =
      NormedSpace.exp ((chartToLie H hCl ξ).1 - (chartToLie H hCl η).1) := by
    change NormedSpace.exp ((chartToLie H hCl (ξ - η)).1) = _
    rw [map_sub, Submodule.coe_sub]
  have eZ : ((expEucl H hCl ξ).1.1 : Matrix (Fin d) (Fin d) ℂ) =
      NormedSpace.exp ((chartToLie H hCl ξ).1) := rfl
  have hP : NormedSpace.exp ((chartToLie H hCl ξ).1 + (chartToLie H hCl η).1) ∈
      Matrix.unitaryGroup (Fin d) ℂ := eP ▸ (expEucl H hCl (ξ + η)).1.2
  have hZ : NormedSpace.exp ((chartToLie H hCl ξ).1) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    (expEucl H hCl ξ).1.2
  have hM : NormedSpace.exp ((chartToLie H hCl ξ).1 - (chartToLie H hCl η).1) ∈
      Matrix.unitaryGroup (Fin d) ℂ := eM ▸ (expEucl H hCl (ξ - η)).1.2
  have key := utriple_exp hP hZ hM
    (by rw [frobNorm_chartToLie, frobNorm_chartToLie]; exact h)
  rw [frobNorm_chartToLie] at key
  rw [eP, eZ, eM]
  exact key

/-- **The exponential factor of a link of the chart field as a triple.** For chart vectors
    `u`, `v` with coordinates of size at most `r` and `sqrt m * r ≤ 1/16`. -/
theorem chartLink_utriple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (u v : Fin (blockFibreDim L Nc Nf) → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (hu : ∀ j, |u j| ≤ r) (hv : ∀ j, |v j| ≤ r) (e : Link4D Nf) :
    UTriple
      ((expEucl (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf (u + v) e)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      ((expEucl (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf u e)).1.1)
      ((expEucl (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf (u - v) e)).1.1)
      (2 * ‖blockFibreEuclField L Nc Nf v e‖) (3 * ‖blockFibreEuclField L Nc Nf v e‖ ^ 2) := by
  have hξ := (norm_blockFibreEuclField_le L Nc Nf u hr0 hu e).trans hr
  have hη := (norm_blockFibreEuclField_le L Nc Nf v hr0 hv e).trans hr
  rw [blockFibreEuclField_add, blockFibreEuclField_sub]
  exact expEucl_utriple (carrierRange L) (isClosed_carrierRange L) _ _ (by linarith)

/-! ## Section 4. The plaquette term in the chart coordinates -/

/-- The matrix of a link of the chart field: the matrix of the background times the
    exponential factor of the link. -/
theorem blockFibreGroupField_link_matrix
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (e : Link4D Nf) :
    ((blockFibreGroupField L Nc Nf V_bg x e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
      (V_bg e).1.1 * (expEucl (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf x e)).1.1 := rfl

/-- The plaquette function of a holonomy is the real trace of the plaquette word of its four
    link matrices. -/
theorem matrixPlaq_plaquetteHolonomy4D_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (U : Link4D N → carrierRange L) (p : Plaquette4D N) :
    matrixPlaq L (plaquetteHolonomy4D U p) =
      (Matrix.trace (plaqWord ((U (p.1, p.2.1.1)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
        (U (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.1
        (U (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.1 (U (p.1, p.2.1.2)).1.1)).re := rfl

/-- The sum of the squares of the norms of the chart vectors of the four links of a
    plaquette. -/
def plaqLinkSq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) (p : Plaquette4D Nf) : ℝ :=
  ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.1)‖ ^ 2 +
    ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
    ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 +
    ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.2)‖ ^ 2

/-- The sum over the four links of a plaquette of the Frobenius distances of two
    backgrounds. -/
def plaqBgDist
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (V V' : Link4D N → carrierRange L) (p : Plaquette4D N) : ℝ :=
  frobNorm (((V' (p.1, p.2.1.1)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
      (V (p.1, p.2.1.1)).1.1) +
    frobNorm (((V' (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.1 :
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.1) +
    frobNorm (((V' (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.1 :
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.1) +
    frobNorm (((V' (p.1, p.2.1.2)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
      (V (p.1, p.2.1.2)).1.1)

/-- The sum over the four links of a plaquette of the squares of the norms of the chart
    vectors is a form of the second degree. -/
theorem isQuadForm_plaqLinkSq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (p : Plaquette4D Nf) :
    IsQuadForm (fun v : Fin (blockFibreDim L Nc Nf) → ℝ ↦ plaqLinkSq L Nc Nf v p) := by
  have h : ∀ e : Link4D Nf,
      IsQuadForm (fun v : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        ‖blockFibreEuclField L Nc Nf v e‖ ^ 2) := fun e ↦
    isQuadForm_norm_sq_comp (fun v ↦ blockFibreEuclField L Nc Nf v e)
      (fun u w ↦ blockFibreEuclField_add L Nc Nf u w e)
      (fun u w ↦ blockFibreEuclField_sub L Nc Nf u w e)
      (fun v ↦ blockFibreEuclField_smul L Nc Nf (1 / 2) v e)
  exact isQuadForm_add (isQuadForm_add (isQuadForm_add (h _) (h _)) (h _)) (h _)

/-- On the box of a radius `r` the form of a plaquette is at most `4 m r ^ 2`. -/
theorem plaqLinkSq_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hv : ∀ j, |v j| ≤ r)
    (p : Plaquette4D Nf) :
    plaqLinkSq L Nc Nf v p ≤ 4 * ((blockFibreLieDim L : ℝ) * r ^ 2) := by
  have h : ∀ e : Link4D Nf,
      ‖blockFibreEuclField L Nc Nf v e‖ ^ 2 ≤ (blockFibreLieDim L : ℝ) * r ^ 2 := fun e ↦ by
    have h1 := norm_blockFibreEuclField_le L Nc Nf v hr0 hv e
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
  unfold plaqLinkSq
  linarith [h (p.1, p.2.1.1), h (shiftSite4D p.1 p.2.1.1, p.2.1.2),
    h (shiftSite4D p.1 p.2.1.2, p.2.1.1), h (p.1, p.2.1.2)]

/-- **The second difference of a plaquette term in the chart coordinates.** At every
    background, for chart vectors `u`, `v` with coordinates of size at most `r` and
    `sqrt m * r ≤ 1/16`. -/
theorem plaquette_chart_second_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hv : ∀ j, |v j| ≤ r) :
    |matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (u + v)) p) +
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (u - v)) p) -
        2 * matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg u) p)| ≤
      15 * Real.sqrt (L.repDim : ℝ) * plaqLinkSq L Nc Nf v p := by
  have t : ∀ e : Link4D Nf, UTriple
      ((V_bg e).1.1 * (expEucl (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf (u + v) e)).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      ((V_bg e).1.1 * (expEucl (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf u e)).1.1)
      ((V_bg e).1.1 * (expEucl (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf (u - v) e)).1.1)
      (2 * ‖blockFibreEuclField L Nc Nf v e‖) (3 * ‖blockFibreEuclField L Nc Nf v e‖ ^ 2) :=
    fun e ↦ utriple_const_mul (V_bg e).1.2 (chartLink_utriple L Nc Nf u v hr0 hr hu hv e)
  have key := abs_re_trace_plaqWord_second_le (t (p.1, p.2.1.1))
    (t (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (t (shiftSite4D p.1 p.2.1.2, p.2.1.1))
    (t (p.1, p.2.1.2)) (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
  rw [Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, frobNorm_one] at key
  have hw := wordSecond_exp_le ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.1)‖
    ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖
    ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖
    ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.2)‖
  rw [matrixPlaq_plaquetteHolonomy4D_eq, matrixPlaq_plaquetteHolonomy4D_eq,
    matrixPlaq_plaquetteHolonomy4D_eq]
  simp only [blockFibreGroupField_link_matrix]
  refine key.trans ((mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  unfold plaqLinkSq
  ring

/-- **The second difference of the change of a plaquette term between two backgrounds.** Of
    the first order in the distance of the backgrounds on the four links and of the second
    order in the chart coordinates. -/
theorem plaquette_chart_change_second_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg V_bg' : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16)
    (u v : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hv : ∀ j, |v j| ≤ r) :
    |(matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' (u + v)) p) -
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (u + v)) p)) +
        (matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' (u - v)) p) -
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (u - v)) p)) -
        2 * (matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' u) p) -
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg u) p))| ≤
      15 * plaqBgDist L V_bg V_bg' p * plaqLinkSq L Nc Nf v p := by
  have t := chartLink_utriple L Nc Nf u v hr0 hr hu hv
  have key := abs_re_trace_plaqWord_sub_second_le
    (V_bg (p.1, p.2.1.1)).1.2 (V_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.2
    (V_bg (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.2
    (V_bg' (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1.2
    (V_bg' (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1.2 (V_bg' (p.1, p.2.1.2)).1.2
    (W₄ := (V_bg (p.1, p.2.1.2)).1.1) (W₁' := (V_bg' (p.1, p.2.1.1)).1.1)
    (t (p.1, p.2.1.1)) (t (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    (t (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (t (p.1, p.2.1.2))
  have hw := wordSecond_exp_le ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.1)‖
    ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖
    ‖blockFibreEuclField L Nc Nf v (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖
    ‖blockFibreEuclField L Nc Nf v (p.1, p.2.1.2)‖
  have hd0 : 0 ≤ plaqBgDist L V_bg V_bg' p := by
    unfold plaqBgDist
    exact add_nonneg (add_nonneg (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
      (frobNorm_nonneg _)) (frobNorm_nonneg _)
  rw [matrixPlaq_plaquetteHolonomy4D_eq, matrixPlaq_plaquetteHolonomy4D_eq,
    matrixPlaq_plaquetteHolonomy4D_eq, matrixPlaq_plaquetteHolonomy4D_eq,
    matrixPlaq_plaquetteHolonomy4D_eq, matrixPlaq_plaquetteHolonomy4D_eq]
  simp only [blockFibreGroupField_link_matrix]
  refine key.trans ((mul_le_mul_of_nonneg_left hw hd0).trans (le_of_eq ?_))
  unfold plaqLinkSq
  ring

/-! ## Section 5. The bounds of the second differences on the box -/

/-- Two points of the box of a radius `r` are `u + v` and `u - v` with `u` and `v` of
    coordinates of size at most `r`. -/
theorem abs_le_of_add_sub_mem_boxSet {D : ℕ} {r : ℝ} {u v : Fin D → ℝ}
    (h1 : u + v ∈ boxSet D (-r) r) (h2 : u - v ∈ boxSet D (-r) r) (j : Fin D) :
    |u j| ≤ r ∧ |v j| ≤ r := by
  have a : (u + v) j ∈ Set.Icc (-r) r := h1 j (Set.mem_univ j)
  have b : (u - v) j ∈ Set.Icc (-r) r := h2 j (Set.mem_univ j)
  simp only [Pi.add_apply, Pi.sub_apply, Set.mem_Icc] at a b
  constructor <;> rw [abs_le] <;> constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **The bound of the second differences of a plaquette term on the box.** -/
theorem secondDiffLe_plaquette_chart
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16) :
    SecondDiffLe (boxSet (blockFibreDim L Nc Nf) (-r) r)
      (fun x ↦ matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p))
      (fun v ↦ 15 * Real.sqrt (L.repDim : ℝ) * plaqLinkSq L Nc Nf v p) := by
  intro u v h1 h2
  exact plaquette_chart_second_diff_le L Nc Nf V_bg p hr0 hr u v
    (fun j ↦ (abs_le_of_add_sub_mem_boxSet h1 h2 j).1)
    (fun j ↦ (abs_le_of_add_sub_mem_boxSet h1 h2 j).2)

/-- **The bound of the second differences of the change of a plaquette term between two
    backgrounds, on the box.** -/
theorem secondDiffLe_plaquette_chart_change
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg V_bg' : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 16) :
    SecondDiffLe (boxSet (blockFibreDim L Nc Nf) (-r) r)
      (fun x ↦ matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg' x) p) -
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p))
      (fun v ↦ 15 * plaqBgDist L V_bg V_bg' p * plaqLinkSq L Nc Nf v p) := by
  intro u v h1 h2
  exact plaquette_chart_change_second_diff_le L Nc Nf V_bg V_bg' p hr0 hr u v
    (fun j ↦ (abs_le_of_add_sub_mem_boxSet h1 h2 j).1)
    (fun j ↦ (abs_le_of_add_sub_mem_boxSet h1 h2 j).2)

end

end Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
