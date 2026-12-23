/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
import Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
import Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# The moved background of a regional chart, and a point of minimum as the zero of its chart

Namespace
`Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D`.

## What it binds

`regChartField`, `regChartField_zero` of root 2113; `liftFromCarrier` of root 929; `logVec`,
`expEucl_biLipschitz_tenth`, `isOpen_expBall`, `expEucl_image_ball` of root 480;
`coordBlockSlice_embedRegChartVec_in`, `coordBlockSlice_embedRegChartVec_out`.

## What it proves

1. `joinSlices`, `coordBlockSlice_joinSlices`, `apply_eq_coordBlockSlice`,
   `norm_toLp_slice_le`: a chart vector from its slices, and the norm of a slice on a box.
2. `eventually_exp_mul_exp`: for a closed subgroup of a unitary group, `‖x‖` below the radius
   of the exponential chart and every `y` near `0`: the logarithm of `exp x * exp y` has that
   product as its exponential and is within `3 ‖y‖` of `x`.
3. `chartCompose x y`: the chart vector whose slice at every link is the logarithm of the
   product of the exponentials of the slices of `x` and `y`; `eventually_chartCompose`: for
   `x` with coordinates of size at most `r' < r` and every `y` near `0` the exponentials of
   its slices are those products, and it is a point of the box of the radius `r`.
4. `movedBg`: the non-tree gauge of the region whose background field is the fine field of
   the regional chart at a chart point; `nonTreeBgToGroupField_movedBg`. With
   `nonTreeBgToGroupField_of_nonTree`, `nonTreeBgToGroupField_of_tree`, `patchNonTree_of_mem`,
   `patchNonTree_of_not_mem`, `regEuclField_of_mem`, `regEuclField_of_not`.
5. `regChartField_movedBg`: the chart field of the moved background at `y` is the chart field
   of the first background at any `x'` whose slices have the products of the exponentials.
6. `isLocalMin_movedChart`: A POINT OF MINIMUM INSIDE THE BOX IS A LOCAL POINT OF MINIMUM AT
   THE ZERO OF ITS OWN CHART. For every function `F` of the fine field and a chart point `xs`
   with coordinates of size at most `r' < r` at which `x ↦ F (chart field at x)` is least on
   the box of the radius `r`: in the regional chart at the background moved to `xs`,
   `y ↦ F (chart field at y)` has a local point of minimum at `y = 0`.

## The field it works towards

The frame of the law in the dial (the plan page of the wall, 24.21 item 3, 24.22 item 2): the
chart is taken at a background that is a point of minimum of the classical part of the chart
potential, so that the term of the first degree of the centred dilation defect
(`famDefect_regPotentialFam`, with the linear parts of the words and of the radius) is
`(μ - μ ^ 2) κ` times the first variation of the classical part at the zero of the chart,
which is zero at a local point of minimum. The classical part is a function of the fine field
(`classicalChart` with the radius term), so (6) applies to it at the points of minimum of
`ClassicalMinimiserDisplacement`.

## Domain of the theorems

(2), (3): every closed subgroup of a unitary group. (4) to (6): every compact connected
simple Lie group, every region, every function of the fine field; `sqrt m r` at most the
radius of the exponential chart.
-/

set_option autoImplicit false

namespace Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D

noncomputable section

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
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D

private lemma dite_pos_mbg {α : Type*} {P : Prop} [Decidable P] (h : P)
    (f : P → α) (g : ¬ P → α) : (if hp : P then f hp else g hp) = f h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_mbg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (f : P → α) (g : ¬ P → α) : (if hp : P then f hp else g hp) = g h := by
  simp only [h, ↓reduceDIte]

/-! ## Section 1. A chart vector from its slices -/

/-- The chart vector with the given slices. -/
def joinSlices {K m : ℕ} (s : Fin K → Fin m → ℝ) : Fin (K * m) → ℝ :=
  fun idx ↦ s (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- The slices of the chart vector with given slices are those slices. -/
theorem coordBlockSlice_joinSlices {K m : ℕ} (s : Fin K → Fin m → ℝ) (k : Fin K) :
    coordBlockSlice (joinSlices s) k = s k := by
  funext j
  unfold coordBlockSlice joinSlices
  have h : ∀ (hlt : k.1 * m + j.1 < K * m),
      finProdFinEquiv.symm (⟨k.1 * m + j.1, hlt⟩ : Fin (K * m)) = (k, j) := by
    intro hlt
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val]
    ring
  rw [h]

/-- A coordinate of a chart vector is a coordinate of one of its slices. -/
theorem apply_eq_coordBlockSlice {K m : ℕ} (x : Fin (K * m) → ℝ) (idx : Fin (K * m)) :
    x idx = coordBlockSlice x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  unfold coordBlockSlice
  congr 1
  apply Fin.ext
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply idx)
  rw [finProdFinEquiv_apply_val] at h
  simp only
  rw [← h]
  ring

/-- On the box of a radius `r` a slice of a chart vector has a norm of at most
    `sqrt m * r`. -/
theorem norm_toLp_slice_le {K m : ℕ} (x : Fin (K * m) → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hx : ∀ i, |x i| ≤ r) (k : Fin K) :
    ‖(WithLp.toLp 2 (coordBlockSlice x k) : EuclideanSpace ℝ (Fin m))‖ ≤
      Real.sqrt (m : ℝ) * r := by
  have hsq : ‖(WithLp.toLp 2 (coordBlockSlice x k) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
      (Real.sqrt (m : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (Finset.sum_le_sum (g := fun _ ↦ r ^ 2) fun i _ ↦ ?_).trans_eq ?_
    · change (coordBlockSlice x k i) ^ 2 ≤ r ^ 2
      unfold coordBlockSlice
      exact sq_le_sq' (abs_le.mp (hx _)).1 (abs_le.mp (hx _)).2
    · simp [Finset.sum_const, nsmul_eq_mul]
  have habs := sq_le_sq.mp hsq
  rw [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr0)] at habs
  exact habs

/-! ## Section 2. The product of two points of the exponential chart, read in the chart -/

section Chart

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

/-- **THE PRODUCT OF A POINT OF THE EXPONENTIAL CHART AND A POINT NEAR THE UNIT IS A POINT OF THE
    CHART NEAR THE FIRST.** For `‖x‖` below the radius of the chart and every `y` near `0`:
    the logarithm of `exp x * exp y` has that product as its exponential and is within
    `3 ‖y‖` of `x`. -/
theorem eventually_exp_mul_exp (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))
    (hx : ‖x‖ < haarChartRadius H hClosed) :
    ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))),
      expEucl H hClosed (logVec H hClosed (expEucl H hClosed x * expEucl H hClosed y)) =
          expEucl H hClosed x * expEucl H hClosed y ∧
        ‖logVec H hClosed (expEucl H hClosed x * expEucl H hClosed y) - x‖ ≤ 3 * ‖y‖ := by
  have hopen := isOpen_expBall H hClosed (le_refl (haarChartRadius H hClosed))
  have hmem : expEucl H hClosed x * expEucl H hClosed 0 ∈
      expBall H hClosed (haarChartRadius H hClosed) := by
    rw [expEucl_zero, mul_one, ← expEucl_image_ball]
    exact ⟨x, mem_ball_zero_iff.mpr hx, rfl⟩
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ↦
      expEucl H hClosed x * expEucl H hClosed y :=
    continuous_const.mul (continuous_expEucl H hClosed)
  have h1 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))),
      expEucl H hClosed x * expEucl H hClosed y ∈
        expBall H hClosed (haarChartRadius H hClosed) :=
    hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
  have h2 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))),
      ‖y‖ ≤ 1 / 10 := by
    filter_upwards [Metric.closedBall_mem_nhds
      (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))
      (by norm_num : (0 : ℝ) < 1 / 10)] with y hy
    exact mem_closedBall_zero_iff.mp hy
  filter_upwards [h1, h2] with y hy1 hy2
  rw [← expEucl_image_ball] at hy1
  obtain ⟨x', hx', hx'eq⟩ := hy1
  have hR := haarChartRadius_le_tenth H hClosed
  have hx'n : ‖x'‖ ≤ 1 / 10 := by
    have h := mem_ball_zero_iff.mp hx'
    linarith
  have hxn : ‖x‖ ≤ 1 / 10 := by linarith
  have hlog : logVec H hClosed (expEucl H hClosed x * expEucl H hClosed y) = x' := by
    rw [← hx'eq, logVec_expEucl H hClosed hx'n]
  refine ⟨by rw [hlog, hx'eq], ?_⟩
  rw [hlog]
  have hbi := (expEucl_biLipschitz_tenth H hClosed hx'n hxn).1
  have hmat : ((expEucl H hClosed x').1 : Matrix (Fin d) (Fin d) ℂ) -
      ((expEucl H hClosed x).1 : Matrix (Fin d) (Fin d) ℂ) =
      (expEucl H hClosed x).1.1 * ((expEucl H hClosed y).1.1 - 1) := by
    rw [hx'eq]
    change (expEucl H hClosed x).1.1 * (expEucl H hClosed y).1.1 -
      (expEucl H hClosed x).1.1 = _
    rw [Matrix.mul_sub, Matrix.mul_one]
  rw [hmat, frobNorm_unitary_mul d (expEucl H hClosed x).1] at hbi
  have hy' := expEucl_sub_one_le H hClosed hy2
  linarith

/-- The chart vector whose slice at every link is the logarithm of the product of the
    exponentials of the slices of `x` and of `y`. -/
def chartCompose {K : ℕ} (x y : Fin (K * lieDimSubgroup H hClosed) → ℝ) :
    Fin (K * lieDimSubgroup H hClosed) → ℝ :=
  joinSlices fun k ↦ (logVec H hClosed
    (expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x k)) *
      expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice y k)))).ofLp

/-- The slice of `chartCompose x y` at a link. -/
theorem toLp_coordBlockSlice_chartCompose {K : ℕ}
    (x y : Fin (K * lieDimSubgroup H hClosed) → ℝ) (k : Fin K) :
    (WithLp.toLp 2 (coordBlockSlice (chartCompose H hClosed x y) k) :
        EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) =
      logVec H hClosed (expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x k)) *
        expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice y k))) := by
  unfold chartCompose
  rw [coordBlockSlice_joinSlices]

/-- **THE COMPOSITION OF A CHART VECTOR INSIDE THE BOX WITH A SMALL CHART VECTOR.** For `x` with
    coordinates of size at most `r' < r` and slices below the radius of the chart, and every
    `y` near `0`: at every link the exponential of the slice of `chartCompose x y` is the
    product of the exponentials of the slices of `x` and of `y`, and `chartCompose x y` is a
    point of the box of the radius `r`. -/
theorem eventually_chartCompose {K : ℕ} {r r' : ℝ} (hr : r' < r)
    (x : Fin (K * lieDimSubgroup H hClosed) → ℝ) (hx' : ∀ i, |x i| ≤ r')
    (hxs : ∀ k : Fin K, ‖(WithLp.toLp 2 (coordBlockSlice x k) :
      EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ < haarChartRadius H hClosed) :
    ∀ᶠ y in 𝓝 (0 : Fin (K * lieDimSubgroup H hClosed) → ℝ),
      (∀ k : Fin K,
        expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice (chartCompose H hClosed x y) k)) =
          expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x k)) *
            expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice y k))) ∧
        ∀ i, chartCompose H hClosed x y i ∈ Set.Icc (-r) r := by
  have hA : ∀ k : Fin K, ∀ᶠ y in 𝓝 (0 : Fin (K * lieDimSubgroup H hClosed) → ℝ),
      (expEucl H hClosed (logVec H hClosed
            (expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x k)) *
              expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice y k)))) =
          expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x k)) *
            expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice y k)) ∧
        ‖logVec H hClosed
            (expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x k)) *
              expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice y k))) -
            WithLp.toLp 2 (coordBlockSlice x k)‖ ≤
          3 * ‖(WithLp.toLp 2 (coordBlockSlice y k) :
            EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖) ∧
        ‖(WithLp.toLp 2 (coordBlockSlice y k) :
          EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤ (r - r') / 3 := by
    intro k
    have hc : Continuous fun y : Fin (K * lieDimSubgroup H hClosed) → ℝ ↦
        (WithLp.toLp 2 (coordBlockSlice y k) :
          EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _)
    have ht : Filter.Tendsto (fun y : Fin (K * lieDimSubgroup H hClosed) → ℝ ↦
        (WithLp.toLp 2 (coordBlockSlice y k) :
          EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))))
        (𝓝 0) (𝓝 0) := hc.tendsto 0
    have h1 := ht.eventually (eventually_exp_mul_exp H hClosed _ (hxs k))
    have h2 := ht.eventually (Metric.closedBall_mem_nhds
      (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))
      (by linarith : (0 : ℝ) < (r - r') / 3))
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨hy1, mem_closedBall_zero_iff.mp hy2⟩
  filter_upwards [Filter.eventually_all.mpr hA] with y hy
  refine ⟨fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [toLp_coordBlockSlice_chartCompose]
    exact (hy _).1.1
  · have hc := apply_eq_coordBlockSlice (chartCompose H hClosed x y) i
    have hxi := apply_eq_coordBlockSlice x i
    have hn := (hy (finProdFinEquiv.symm i).1).1.2
    rw [← toLp_coordBlockSlice_chartCompose H hClosed x y] at hn
    have hcoord := PiLp.norm_apply_le
      ((WithLp.toLp 2 (coordBlockSlice (chartCompose H hClosed x y)
          (finProdFinEquiv.symm i).1) :
        EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) -
        WithLp.toLp 2 (coordBlockSlice x (finProdFinEquiv.symm i).1))
      (finProdFinEquiv.symm i).2
    rw [Real.norm_eq_abs] at hcoord
    have hcoord' : |coordBlockSlice (chartCompose H hClosed x y) (finProdFinEquiv.symm i).1
          (finProdFinEquiv.symm i).2 -
        coordBlockSlice x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2| ≤
        ‖(WithLp.toLp 2 (coordBlockSlice (chartCompose H hClosed x y)
            (finProdFinEquiv.symm i).1) :
          EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) -
          WithLp.toLp 2 (coordBlockSlice x (finProdFinEquiv.symm i).1)‖ := hcoord
    have hb := (hy (finProdFinEquiv.symm i).1).2
    have hx0 := hx' i
    rw [hxi] at hx0
    have habs := abs_sub_abs_le_abs_sub
      (coordBlockSlice (chartCompose H hClosed x y) (finProdFinEquiv.symm i).1
        (finProdFinEquiv.symm i).2)
      (coordBlockSlice x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
    rw [hc, Set.mem_Icc, ← abs_le]
    linarith

end Chart

/-! ## Section 3. The moved background of a regional chart -/

/-- The patched non-tree gauge at a link of the region. -/
theorem patchNonTree_of_mem {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_in : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (w : NonTreeLink4D Nc Nf) (hw : fineBlock4D hNf w.1.1 ∈ Λ) :
    patchNonTree hNf Λ W_in W_out w = W_in ⟨w, hw⟩ := by
  unfold patchNonTree
  rw [dite_pos_mbg hw]

/-- The patched non-tree gauge at a link off the region. -/
theorem patchNonTree_of_not_mem {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_in : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (w : NonTreeLink4D Nc Nf) (hw : fineBlock4D hNf w.1.1 ∉ Λ) :
    patchNonTree hNf Λ W_in W_out w = W_out ⟨w, hw⟩ := by
  unfold patchNonTree
  rw [dite_neg_mbg hw]

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The background field of a non-tree gauge at a non-tree link. -/
theorem nonTreeBgToGroupField_of_nonTree (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (W : NonTreeLink4D Nc Nf → G) (e : Link4D Nf)
    (he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    nonTreeBgToGroupField L W e = carrierOnto L (W ⟨e, he⟩) := by
  unfold nonTreeBgToGroupField extendTreeOne
  rw [dite_pos_mbg he]

/-- The background field of a non-tree gauge at a tree link is the unit. -/
theorem nonTreeBgToGroupField_of_tree (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (W : NonTreeLink4D Nc Nf → G) (e : Link4D Nf)
    (he : ¬ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    nonTreeBgToGroupField L W e = 1 := by
  unfold nonTreeBgToGroupField extendTreeOne
  rw [dite_neg_mbg he]

/-- The chart vector of a non-tree link of the region, in the regional chart: the slice of
    the link. -/
theorem regEuclField_of_mem (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (e : Link4D Nf)
    (he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)) (hw : fineBlock4D hNf e.1 ∈ Λ) :
    blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ x) e =
      WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf Λ ⟨⟨e, he⟩, hw⟩)) := by
  unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
  rw [dite_pos_mbg he]
  exact congrArg (WithLp.toLp 2)
    (coordBlockSlice_embedRegChartVec_in L hNf Λ x ⟨e, he⟩ hw)

/-- The chart vector of a tree link, and of a link off the region, is zero in the regional
    chart. -/
theorem regEuclField_of_not (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (e : Link4D Nf)
    (h : ¬ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) ∨ fineBlock4D hNf e.1 ∉ Λ) :
    blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ x) e = 0 := by
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have hw : fineBlock4D hNf e.1 ∉ Λ := h.resolve_left (not_not.mpr he)
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    rw [dite_pos_mbg he, coordBlockSlice_embedRegChartVec_out L hNf Λ x ⟨e, he⟩ hw]
    rfl
  · unfold blockFibreEuclField extendTreeZero
    rw [dite_neg_mbg he]

/-- **THE MOVED BACKGROUND.** The non-tree gauge of the region whose background field is the
    fine field of the regional chart at the chart point `x`: at every non-tree link of the
    region a lift to the group of the chart field at the link. -/
def movedBg (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) : NonTreeIn4D Nc Nf hNf Λ → G :=
  fun w ↦ liftFromCarrier L (regChartField L hNf Λ W_bg W_out x w.1.1)

/-- **THE BACKGROUND FIELD OF THE MOVED BACKGROUND IS THE CHART FIELD AT THE CHART POINT.** -/
theorem nonTreeBgToGroupField_movedBg (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    nonTreeBgToGroupField L (patchNonTree hNf Λ (movedBg L hNf Λ W_bg W_out x) W_out) =
      regChartField L hNf Λ W_bg W_out x := by
  funext e
  have hchart : regChartField L hNf Λ W_bg W_out x e =
      nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e *
        expEucl (carrierRange L) (isClosed_carrierRange L)
          (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ x) e) := rfl
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · by_cases hw : fineBlock4D hNf e.1 ∈ Λ
    · rw [nonTreeBgToGroupField_of_nonTree L _ e he,
        patchNonTree_of_mem hNf Λ _ W_out ⟨e, he⟩ hw]
      unfold movedBg
      exact (liftFromCarrier_laws L).2 _
    · rw [nonTreeBgToGroupField_of_nonTree L _ e he,
        patchNonTree_of_not_mem hNf Λ _ W_out ⟨e, he⟩ hw, hchart,
        regEuclField_of_not L hNf Λ x e (Or.inr hw), expEucl_zero, mul_one,
        nonTreeBgToGroupField_of_nonTree L _ e he,
        patchNonTree_of_not_mem hNf Λ _ W_out ⟨e, he⟩ hw]
  · rw [nonTreeBgToGroupField_of_tree L _ e he, hchart,
      regEuclField_of_not L hNf Λ x e (Or.inl he), expEucl_zero, mul_one,
      nonTreeBgToGroupField_of_tree L _ e he]

/-- **THE CHART FIELD OF THE MOVED BACKGROUND IS A CHART FIELD OF THE FIRST BACKGROUND.** If at
    every link of the region the exponential of the slice of `x'` is the product of the
    exponentials of the slices of `xs` and of `y`, the chart field of the background moved to
    `xs` at `y` is the chart field of the first background at `x'`. -/
theorem regChartField_movedBg (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (xs y x' : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (h : ∀ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
      expEucl (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice x' k)) =
        expEucl (carrierRange L) (isClosed_carrierRange L)
            (WithLp.toLp 2 (coordBlockSlice xs k)) *
          expEucl (carrierRange L) (isClosed_carrierRange L)
            (WithLp.toLp 2 (coordBlockSlice y k))) :
    regChartField L hNf Λ (movedBg L hNf Λ W_bg W_out xs) W_out y =
      regChartField L hNf Λ W_bg W_out x' := by
  funext e
  have hb := congrFun (nonTreeBgToGroupField_movedBg L hNf Λ W_bg W_out xs) e
  have hprod : expEucl (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ xs) e) *
      expEucl (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ y) e) =
      expEucl (carrierRange L) (isClosed_carrierRange L)
        (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ x') e) := by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · rw [regEuclField_of_mem L hNf Λ xs e he hw, regEuclField_of_mem L hNf Λ y e he hw,
          regEuclField_of_mem L hNf Λ x' e he hw]
        exact (h _).symm
      · rw [regEuclField_of_not L hNf Λ xs e (Or.inr hw),
          regEuclField_of_not L hNf Λ y e (Or.inr hw),
          regEuclField_of_not L hNf Λ x' e (Or.inr hw), expEucl_zero, mul_one]
    · rw [regEuclField_of_not L hNf Λ xs e (Or.inl he),
        regEuclField_of_not L hNf Λ y e (Or.inl he),
        regEuclField_of_not L hNf Λ x' e (Or.inl he), expEucl_zero, mul_one]
  calc regChartField L hNf Λ (movedBg L hNf Λ W_bg W_out xs) W_out y e
      = nonTreeBgToGroupField L
            (patchNonTree hNf Λ (movedBg L hNf Λ W_bg W_out xs) W_out) e *
          expEucl (carrierRange L) (isClosed_carrierRange L)
            (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ y) e) := rfl
    _ = regChartField L hNf Λ W_bg W_out xs e *
          expEucl (carrierRange L) (isClosed_carrierRange L)
            (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ y) e) := by rw [hb]
    _ = nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e *
          (expEucl (carrierRange L) (isClosed_carrierRange L)
              (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ xs) e) *
            expEucl (carrierRange L) (isClosed_carrierRange L)
              (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ y) e)) :=
        mul_assoc _ _ _
    _ = nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e *
          expEucl (carrierRange L) (isClosed_carrierRange L)
            (blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ x') e) := by rw [hprod]
    _ = regChartField L hNf Λ W_bg W_out x' e := rfl

/-! ## Section 4. A point of minimum inside the box is a local point of minimum at the zero of
its own chart -/

/-- **A POINT OF MINIMUM INSIDE THE BOX IS A LOCAL POINT OF MINIMUM AT THE ZERO OF ITS OWN
    CHART.** A function `F` of the fine field; `xs` a chart point with coordinates of size at
    most `r' < r`, `sqrt m r` at most the radius of the exponential chart, at which
    `x ↦ F (chart field at x)` is least on the box of the radius `r`. Then in the regional
    chart at the background moved to `xs`, `y ↦ F (chart field at y)` has a local point of
    minimum at `y = 0`. -/
theorem isLocalMin_movedChart (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (F : (Link4D Nf → carrierRange L) → ℝ) {r r' : ℝ} (hr'0 : 0 ≤ r') (hr : r' < r)
    (hrad : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (xs : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hxs : ∀ i, |xs i| ≤ r')
    (hmin : ∀ x : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      F (regChartField L hNf Λ W_bg W_out xs) ≤ F (regChartField L hNf Λ W_bg W_out x)) :
    IsLocalMin (fun y : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      F (regChartField L hNf Λ (movedBg L hNf Λ W_bg W_out xs) W_out y)) 0 := by
  have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
    three_le_finrank_lieTangent L
  have hm : 0 < blockFibreLieDim L := by
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  have hsq : 0 < Real.sqrt (blockFibreLieDim L : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hsl : ∀ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
      ‖(WithLp.toLp 2 (coordBlockSlice xs k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ <
        haarChartRadius (carrierRange L) (isClosed_carrierRange L) := by
    intro k
    have h1 := norm_toLp_slice_le xs hr'0 hxs k
    have h2 := mul_lt_mul_of_pos_left hr hsq
    linarith
  have hev := eventually_chartCompose (carrierRange L) (isClosed_carrierRange L) hr xs hxs
    hsl
  have hzero : regChartField L hNf Λ (movedBg L hNf Λ W_bg W_out xs) W_out 0 =
      regChartField L hNf Λ W_bg W_out xs := by
    rw [regChartField_zero, nonTreeBgToGroupField_movedBg]
  change ∀ᶠ y in 𝓝 (0 : Fin (regBlockFibreDim L hNf Λ) → ℝ),
    F (regChartField L hNf Λ (movedBg L hNf Λ W_bg W_out xs) W_out 0) ≤
      F (regChartField L hNf Λ (movedBg L hNf Λ W_bg W_out xs) W_out y)
  filter_upwards [hev] with y hy
  rw [hzero, regChartField_movedBg L hNf Λ W_bg W_out xs y
    (chartCompose (carrierRange L) (isClosed_carrierRange L) xs y) hy.1]
  exact hmin _ hy.2

end Carrier

end

end Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
