/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThePotentialOfOneBlockStepIsSmoothInTheExponentialCharts4D
import Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D
import Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D
import Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D
/-!
# Four fields near the unit field in the coordinates of the chart, and their words to second order

Namespace
`Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D`.

## What it binds

Four points `x 0, x 1, x 2, x 3` of the exponential chart of SU(2), the corners of a parallelogram,
with weights `a` and `b` for the differences in its two directions; `fourSize a b x` is their size
(set 1222ua), `chartE` the exponential, `dev g` the quaternion of `g` less one and `chartLin` the
linear part of the chart. For fields: `combLink` is a link in the gauge of a comb and `rowForm` the
linear part of a weighted sum of the links of a box after a move (sets 1222tj, 1222tk).

## What it proves

1. `norm_cross_comp_le`, `fourSize_comp_le`: A FUNCTION WITH A SMALL DERIVATIVE AT FOUR POINTS. If
   the derivative is zero at zero and changes by at most `c` times the distance, the second
   difference of the function over four points in the ball with the radius `ρ` is at most `c` times
   the product of the two first differences and `3 c ρ` times the second difference of the points;
   the size of the four values is at most `2 c` times the square of the size of the points.
2. `exists_four_coordinates`: FOUR POINTS OF THE CHART AGAINST THEIR FOUR VALUES. With two numbers
   `C` and `ρ₀`: if the points are within `ρ₀` of zero and their values have the size `s ≤ 1` beside
   one, then the points have the size `C s`, for all weights, and the values are the linear parts of
   the points up to `C s ^ 2`.
3. `WordLaw`, `word_combLink`, `word_place`: LAWS OF WORDS. A property that holds for the empty word
   and goes over to products and inverses holds for every link in the gauge of a comb, after every
   move of the torus, with `17 n` letters on a box of `n` places a side.
4. `size_rowForm_le`, `size_row_sub_le`: THE ROWS OF A BOX TO THE SECOND ORDER in any ring with a
   size.

## The proof

For 1 the difference in the first direction is a function of the point whose derivative is at most
`c` times this difference. For 2 the first differences of the points are bounded by those of the
values with the factor two, since the remainder of the chart loses a tenth of them at most; then the
second difference is bounded in the same way, with the product of the two first differences as an
error. The order counts, because the weights are not bounded. For 3 a comb path is taken apart into
its lines.

## The row

The second derivatives of the action of a level are held in the coordinates of one chart at the unit
field. Four fields near the unit in the size of set 1222ua have coordinates with the same size, so
these derivatives bound the second difference of the action over the four fields. The rows of the
sum of squares are compared with their linear parts in the same size.

## The constants at the values the hypotheses force

`C` and `ρ₀` read the second derivatives of the exponential of SU(2) over the ball with the radius
one half, and nothing else: no torus, no weight, no coupling.

## The controls

For four equal points only the largest norm is left, and 2 is the bound of the logarithm by the
distance from the unit. The forged claim leaves out the bound of the points; the exponential of a
full turn refutes it.

## The field it works towards

The second difference of the action of a level over four fields, and with it the exchange of
outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`norm_sub_le_of_lip`; `norm_cross_comp_le`; `fourSize_comp_le`; `exists_lipschitz_fderiv`;
`exists_chart_remainder`; `norm_le_chartLin`; `FourCoordinates`; `exists_four_coordinates`;
`WordLaw`; `word_line`; `word_seg`; `word_comb`; `word_combLink`; `word_pullBack`; `word_place`;
`majorant_mono`; `order2_mono`; `wordLaw_order2`; `wordLaw_size`; `rowForm_sub`; `size_row_le`;
`size_rowForm_le`; `size_row_sub_le`.

## The domain of the statements

Section 1: every two normed spaces. Section 2: SU(2) and its exponential chart. Sections 3 and 4:
every torus of four dimensions, every group with a homomorphism into a ring with a size that takes
multiples by real numbers to at most the multiples of the size.
-/

set_option autoImplicit false

namespace Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D



noncomputable section

open Finset
open scoped Quaternion ContDiff Topology
open Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_succ → axisHol_succ
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D (Tangent2 chartE
  chartE_zero)
open Aperanton.ThePotentialOfOneBlockStepIsSmoothInTheExponentialCharts4D (contDiff_quat_chartE)
open Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D (two_le_infinity)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt seg mix
  comb comb_succ num num_lt)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap)
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev dev_one sumField
  combLink combSum)
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D (Place
  moveField rowForm)
open Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D (rowForm_map)
open Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D (chartLin
  two_mul_sq_chartLin norm_dev_chartE_sub_le)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D

/-! ## Section 1. A function with a small derivative at four points -/

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F} {R c : ℝ}

/-- The differences over the ball with the radius `ρ` of a function whose derivative is zero at
    zero and changes by at most `c` times the distance. -/
theorem norm_sub_le_of_lip (hf : ∀ x, ‖x‖ ≤ R → HasFDerivAt f (f' x) x)
    (hl : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f' x - f' y‖ ≤ c * ‖x - y‖) (h0 : f' 0 = 0) (hc : 0 ≤ c)
    {ρ : ℝ} (hρ : ρ ≤ R) {x y : E} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    ‖f x - f y‖ ≤ c * ρ * ‖x - y‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans hx
  have h1 : ∀ z ∈ Metric.closedBall (0 : E) ρ,
      HasFDerivWithinAt f (f' z) (Metric.closedBall 0 ρ) z := fun z hz ↦
    (hf z ((mem_closedBall_zero_iff.mp hz).trans hρ)).hasFDerivWithinAt
  have h2 : ∀ z ∈ Metric.closedBall (0 : E) ρ, ‖f' z‖ ≤ c * ρ := by
    intro z hz
    have h3 := mem_closedBall_zero_iff.mp hz
    have h4 := hl z 0 (h3.trans hρ) (by rw [norm_zero]; exact hρ0.trans hρ)
    rw [h0, sub_zero, sub_zero] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left h3 hc)
  exact (convex_closedBall (0 : E) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le h1 h2
    (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)

/-- **THE SECOND DIFFERENCE OF SUCH A FUNCTION** at four points of the ball with the radius `ρ`: the
    product of the differences in the two directions, and the second difference of the points times
    the radius. -/
theorem norm_cross_comp_le (hf : ∀ x, ‖x‖ ≤ R → HasFDerivAt f (f' x) x)
    (hl : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f' x - f' y‖ ≤ c * ‖x - y‖) (h0 : f' 0 = 0) (hc : 0 ≤ c)
    {ρ : ℝ} (hρ : 3 * ρ ≤ R) {x : Fin 4 → E} (hx : ∀ i, ‖x i‖ ≤ ρ) :
    ‖cross fun i ↦ f (x i)‖ ≤ c * (firstOf x * secondOf x) + 3 * c * ρ * ‖cross x‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg (x 0)).trans (hx 0)
  have hρ1 : ρ ≤ R := by linarith only [hρ0, hρ]
  obtain ⟨u, hu⟩ : ∃ u, u = x 1 - x 0 := ⟨_, rfl⟩
  have u1 : ‖u‖ ≤ 2 * ρ := by
    rw [hu]
    exact (norm_sub_le _ _).trans (by linarith only [hx 0, hx 1])
  have u2 : ‖u‖ ≤ firstOf x := by
    rw [hu]
    exact le_max_left _ _
  have u3 : ∀ z : E, ‖z‖ ≤ ρ → ‖z + u‖ ≤ 3 * ρ := fun z hz ↦
    (norm_add_le _ _).trans (by linarith only [hz, u1])
  -- the difference in the first direction as a function of the point
  have g1 : ∀ z ∈ Metric.closedBall (0 : E) ρ, HasFDerivWithinAt (fun z ↦ f (z + u) - f z)
      (f' (z + u) - f' z) (Metric.closedBall 0 ρ) z := by
    intro z hz
    have h3 := mem_closedBall_zero_iff.mp hz
    have h5 : HasFDerivAt (fun z ↦ f (z + u)) (f' (z + u)) z :=
      (hasFDerivAt_comp_add_right u).mpr (hf _ ((u3 z h3).trans hρ))
    exact (h5.sub (hf z (h3.trans hρ1))).hasFDerivWithinAt
  have g2 : ∀ z ∈ Metric.closedBall (0 : E) ρ, ‖f' (z + u) - f' z‖ ≤ c * ‖u‖ := by
    intro z hz
    have h3 := mem_closedBall_zero_iff.mp hz
    have h5 := hl (z + u) z ((u3 z h3).trans hρ) (h3.trans hρ1)
    rwa [add_sub_cancel_left] at h5
  have h1 := (convex_closedBall (0 : E) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le g1 g2
    (mem_closedBall_zero_iff.mpr (hx 0)) (mem_closedBall_zero_iff.mpr (hx 2))
  have h2 : ‖f (x 3) - f (x 2 + u)‖ ≤ c * (3 * ρ) * ‖x 3 - (x 2 + u)‖ :=
    norm_sub_le_of_lip hf hl h0 hc hρ ((hx 3).trans (by linarith only [hρ0])) (u3 _ (hx 2))
  have e1 : x 3 - (x 2 + u) = cross x := by
    rw [hu]
    unfold cross
    abel
  have e2 : (cross fun i ↦ f (x i)) =
      f (x 2 + u) - f (x 2) - (f (x 0 + u) - f (x 0)) + (f (x 3) - f (x 2 + u)) := by
    have e3 : x 0 + u = x 1 := by
      rw [hu]
      abel
    rw [e3]
    unfold cross
    abel
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add (h1.trans ?_) ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul u2 (le_max_left _ _) (norm_nonneg _)
      (firstOf_nonneg x)) hc
  · rw [e1] at h2
    refine h2.trans (le_of_eq ?_)
    ring

/-- **THE SIZE OF THE FOUR VALUES** of such a function is at most `2 c` times the square of the size
    of the four points. -/
theorem fourSize_comp_le (hf : ∀ x, ‖x‖ ≤ R → HasFDerivAt f (f' x) x)
    (hl : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f' x - f' y‖ ≤ c * ‖x - y‖) (h00 : f 0 = 0) (h0 : f' 0 = 0)
    (hc : 0 ≤ c) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x : Fin 4 → E} (hx : 3 * topOf x ≤ R) :
    fourSize a b (fun i ↦ f (x i)) ≤ 2 * c * fourSize a b x ^ 2 := by
  have t0 := topOf_nonneg x
  have f0 := firstOf_nonneg x
  have s0 := secondOf_nonneg x
  have w0 := norm_nonneg (cross x)
  have hx0 : topOf x ≤ R := by linarith only [t0, hx]
  have ct := mul_nonneg hc t0
  have d : ∀ i j, ‖f (x i) - f (x j)‖ ≤ c * topOf x * ‖x i - x j‖ := fun i j ↦
    norm_sub_le_of_lip hf hl h0 hc hx0 (norm_le_topOf x i) (norm_le_topOf x j)
  have h1 : ∀ i, ‖f (x i)‖ ≤ c * topOf x * topOf x := by
    intro i
    have h := norm_sub_le_of_lip hf hl h0 hc hx0 (norm_le_topOf x i) (y := 0)
      (by rw [norm_zero]; exact t0)
    rw [h00, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_le_topOf x i) ct)
  have h2 : fourSize a b (fun i ↦ f (x i)) ≤ c * topOf x * topOf x +
      a * (c * topOf x * firstOf x) + b * (c * topOf x * secondOf x) +
        a * b * (c * (firstOf x * secondOf x) + 3 * c * topOf x * ‖cross x‖) := fourSize_le ha hb h1
    ((d 1 0).trans (mul_le_mul_of_nonneg_left (le_max_left _ _ : ‖x 1 - x 0‖ ≤ firstOf x) ct))
    ((d 3 2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _ : ‖x 3 - x 2‖ ≤ firstOf x) ct))
    ((d 2 0).trans (mul_le_mul_of_nonneg_left (le_max_left _ _ : ‖x 2 - x 0‖ ≤ secondOf x) ct))
    ((d 3 1).trans (mul_le_mul_of_nonneg_left (le_max_right _ _ : ‖x 3 - x 1‖ ≤ secondOf x) ct))
    (norm_cross_comp_le hf hl h0 hc hx (norm_le_topOf x))
  refine h2.trans ?_
  unfold fourSize
  obtain ⟨t, ht⟩ : ∃ t, t = topOf x := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = firstOf x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = secondOf x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ‖cross x‖ := ⟨_, rfl⟩
  rw [← ht] at t0
  rw [← hp] at f0
  rw [← hq] at s0
  rw [← hv] at w0
  rw [← ht, ← hp, ← hq, ← hv]
  have k : 0 ≤ c * (t ^ 2 + 3 * (t * (a * p)) + 3 * (t * (b * q)) + t * (a * b * v) +
      3 * (a * p * (b * q)) + 2 * (a * p) ^ 2 + 2 * (b * q) ^ 2 + 2 * (a * b * v) ^ 2 +
        4 * (a * p * (a * b * v)) + 4 * (b * q * (a * b * v))) := by positivity
  linarith only [k]

/-- The derivative of a function with two continuous derivatives changes by at most a multiple of
    the distance over a ball. -/
theorem exists_lipschitz_fderiv [ProperSpace E] (hf : ContDiff ℝ 2 f) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ c * ‖x - y‖ := by
  have h5 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right one_add_one_eq_two.le
  have h6 : Continuous fun x ↦ ‖fderiv ℝ (fderiv ℝ f) x‖ := (h5.continuous_fderiv one_ne_zero).norm
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR⟩ h6.continuousOn
  have h7 : 0 ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ := norm_nonneg (fderiv ℝ (fderiv ℝ f) z)
  exact ⟨‖fderiv ℝ (fderiv ℝ f) z‖, h7, fun x y hx hy ↦
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ ↦ h5.differentiable one_ne_zero w) (fun w hw ↦ hz hw)
        (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)⟩

end Calculus

/-! ## Section 2. Four points of the exponential chart against their values -/

section Chart

/-- **THE CHART LESS ITS LINEAR PART** has the derivative zero at zero, and its derivative changes
    by at most a multiple of the distance over the ball with the radius one half. -/
theorem exists_chart_remainder : ∃ (c : ℝ) (r' : Tangent2 → Tangent2 →L[ℝ] ℍ), 0 ≤ c ∧ r' 0 = 0 ∧
    (∀ x, ‖x‖ ≤ 1 / 2 → HasFDerivAt (fun x ↦ dev (chartE x) - chartLin x) (r' x) x) ∧
      ∀ x y, ‖x‖ ≤ 1 / 2 → ‖y‖ ≤ 1 / 2 → ‖r' x - r' y‖ ≤ c * ‖x - y‖ := by
  obtain ⟨r, hr⟩ : ∃ r : Tangent2 → ℍ, r = fun x ↦ dev (chartE x) - chartLin x := ⟨_, rfl⟩
  have h1 : ContDiff ℝ 2 r := by
    have h2 : ContDiff ℝ 2 fun x : Tangent2 ↦ quat (chartE x) :=
      contDiff_quat_chartE.of_le two_le_infinity
    have h3 : ContDiff ℝ 2 fun x : Tangent2 ↦ LinearMap.toContinuousLinearMap chartLin x :=
      (LinearMap.toContinuousLinearMap chartLin).contDiff
    have h4 := (h2.sub (contDiff_const (c := (1 : ℍ)))).sub h3
    rw [hr]
    exact h4
  obtain ⟨c, hc, h5⟩ := exists_lipschitz_fderiv h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← hr]
  refine ⟨c, fderiv ℝ r, hc, ?_, fun x _ ↦ (h1.differentiable two_ne_zero x).hasFDerivAt, h5⟩
  · have h7 : r =O[𝓝 0] fun x ↦ ‖x - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : Tangent2) (by norm_num : (0 : ℝ) < 1 / 2)]
        with x hx
      rw [sub_zero, Real.norm_of_nonneg (sq_nonneg ‖x‖), hr]
      exact norm_dev_chartE_sub_le (mem_closedBall_zero_iff.mp hx)
    exact (h7.hasFDerivAt (𝕜 := ℝ) one_lt_two).fderiv

/-- The linear part of the chart loses at most the factor two thirds. -/
theorem norm_le_chartLin (y : Tangent2) : ‖y‖ ≤ 3 / 2 * ‖chartLin y‖ := by
  have h := two_mul_sq_chartLin y
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith only [h, sq_nonneg ‖chartLin y‖]

/-- **THE TWO NUMBERS OF THE CHART FOR FOUR POINTS**: for all weights the size of four points of the
    chart within `ρ₀` of zero is at most `C` times the size `s ≤ 1` of their values beside one, and
    the four values are the linear parts of the points up to `C s ^ 2`. -/
def FourCoordinates (C ρ₀ : ℝ) : Prop :=
  ∀ (x : Fin 4 → Tangent2) (a b s : ℝ), 0 ≤ a → 0 ≤ b → s ≤ 1 → (∀ i, ‖x i‖ ≤ ρ₀) →
    fourSize a b (fun i ↦ dev (chartE (x i))) ≤ s →
      fourSize a b x ≤ C * s ∧
        fourSize a b (fun i ↦ dev (chartE (x i)) - chartLin (x i)) ≤ C * s ^ 2

/-- **FOUR POINTS OF THE CHART AGAINST THEIR FOUR VALUES**: such numbers exist. The first
    differences are bounded first, and the second difference with them. -/
theorem exists_four_coordinates : ∃ C ρ₀ : ℝ, 1 ≤ C ∧ 0 < ρ₀ ∧ FourCoordinates C ρ₀ := by
  obtain ⟨c, r', hc, h0, hr, hl⟩ := exists_chart_remainder
  obtain ⟨r, hr0⟩ : ∃ r : Tangent2 → ℍ, r = fun x ↦ dev (chartE x) - chartLin x := ⟨_, rfl⟩
  rw [← hr0] at hr
  have h00 : r 0 = 0 := by
    rw [hr0]
    change dev (chartE 0) - chartLin 0 = 0
    rw [chartE_zero, dev_one, map_zero, sub_zero]
  obtain ⟨K, hK⟩ : ∃ K, K = 3 + 12 * c := ⟨_, rfl⟩
  have hK3 : 3 ≤ K := by linarith only [hK, hc]
  have hρ0 : (0 : ℝ) < 1 / (15 * c + 6) := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 / (15 * c + 6) := ⟨_, rfl⟩
  have hρ1 : (15 * c + 6) * ρ = 1 := by
    rw [hρ]
    exact mul_one_div_cancel (by positivity)
  rw [← hρ] at hρ0
  have hcρ : 0 ≤ c * ρ := mul_nonneg hc hρ0.le
  have hcρ1 : c * ρ ≤ 1 / 15 := by linarith only [hρ1, hρ0]
  have hρ2 : 3 * ρ ≤ 1 / 2 := by linarith only [hρ1, hcρ]
  refine ⟨K + 2 * c * K ^ 2, ρ, ?_, hρ0, fun x a b s ha hb hs1 hx hs ↦ ?_⟩
  · have h1 : 0 ≤ 2 * c * K ^ 2 := by positivity
    linarith only [hK3, h1]
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → ℍ, y = fun i ↦ dev (chartE (x i)) := ⟨_, rfl⟩
  rw [← hy] at hs
  have er : ∀ i, chartLin (x i) = y i - r (x i) := fun i ↦ by
    rw [hy, hr0]
    exact (sub_sub_cancel _ _).symm
  -- the values and the differences
  have d : ∀ i j, ‖x i - x j‖ ≤ 2 * ‖y i - y j‖ := by
    intro i j
    have h1 := norm_le_chartLin (x i - x j)
    have h2 : chartLin (x i - x j) = y i - y j - (r (x i) - r (x j)) := by
      rw [map_sub, er, er]
      abel
    have h3 := norm_sub_le (y i - y j) (r (x i) - r (x j))
    have h4 := norm_sub_le_of_lip hr hl h0 hc (by linarith only [hρ2, hρ0] : ρ ≤ 1 / 2) (hx i)
      (hx j)
    have h5 := mul_le_mul_of_nonneg_right hcρ1 (norm_nonneg (x i - x j))
    rw [h2] at h1
    linarith only [h1, h3, h4, h5, norm_nonneg (y i - y j)]
  have t : ∀ i, ‖x i‖ ≤ 2 * ‖y i‖ := by
    intro i
    have h1 := norm_le_chartLin (x i)
    have h3 := norm_sub_le (y i) (r (x i))
    have h4 := norm_sub_le_of_lip hr hl h0 hc (by linarith only [hρ2, hρ0] : ρ ≤ 1 / 2) (hx i)
      (y := 0) (by rw [norm_zero]; exact hρ0.le)
    rw [h00, sub_zero, sub_zero] at h4
    have h5 := mul_le_mul_of_nonneg_right hcρ1 (norm_nonneg (x i))
    rw [er i] at h1
    linarith only [h1, h3, h4, h5, norm_nonneg (y i)]
  have F1 : firstOf x ≤ 2 * firstOf y :=
    max_le ((d 1 0).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      ((d 3 2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  have S1 : secondOf x ≤ 2 * secondOf y :=
    max_le ((d 2 0).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      ((d 3 1).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  have T1 : topOf x ≤ 2 * topOf y :=
    topOf_le fun i ↦ (t i).trans (mul_le_mul_of_nonneg_left (norm_le_topOf y i) (by norm_num))
  -- the second difference
  have W1 : ‖cross x‖ ≤ 3 * (‖cross y‖ + c * (firstOf x * secondOf x)) := by
    have h1 := norm_le_chartLin (cross x)
    have h2 : chartLin (cross x) = cross y - cross fun i ↦ r (x i) := by
      have h3 : chartLin (cross x) =
          chartLin (x 0) - chartLin (x 1) - chartLin (x 2) + chartLin (x 3) := by
        unfold cross
        rw [map_add, map_sub, map_sub]
      rw [h3, er, er, er, er]
      unfold cross
      abel
    have h3 := norm_sub_le (cross y) (cross fun i ↦ r (x i))
    have h4 := norm_cross_comp_le hr hl h0 hc hρ2 hx
    have h5 := mul_le_mul_of_nonneg_right hcρ1 (norm_nonneg (cross x))
    have h6 : 0 ≤ c * (firstOf x * secondOf x) :=
      mul_nonneg hc (mul_nonneg (firstOf_nonneg x) (secondOf_nonneg x))
    rw [h2] at h1
    linarith only [h1, h3, h4, h5, h6, norm_nonneg (cross y)]
  have hS0 := fourSize_nonneg ha hb y
  have hs0 : 0 ≤ s := hS0.trans hs
  have main : fourSize a b x ≤ K * s := by
    have h1 := mul_le_mul_of_nonneg_left F1 ha
    have h2 := mul_le_mul_of_nonneg_left S1 hb
    have h3 := mul_le_mul_of_nonneg_left W1 (mul_nonneg ha hb)
    have h4 : a * firstOf x * (b * secondOf x) ≤ 2 * s * (2 * s) := by
      have p1 := first_le_fourSize ha hb y
      have p2 := second_le_fourSize ha hb y
      refine mul_le_mul (h1.trans ?_) (h2.trans ?_) (mul_nonneg hb (secondOf_nonneg x))
        (by linarith only [hs0])
      · linarith only [p1, hs]
      · linarith only [p2, hs]
    have h5 := mul_le_mul_of_nonneg_left h4 hc
    have h6 : s * s ≤ s := mul_le_of_le_one_left hs0 hs1
    have h7 := mul_le_mul_of_nonneg_left h6 hc
    have h8 := topOf_nonneg y
    have h9 := mul_nonneg ha (firstOf_nonneg y)
    have h10 := mul_nonneg hb (secondOf_nonneg y)
    have h11 : fourSize a b y ≤ s := hs
    unfold fourSize at h11 ⊢
    rw [hK]
    linarith only [h1, h2, h3, h5, h7, h8, h9, h10, h11, T1]
  constructor
  · refine main.trans (mul_le_mul_of_nonneg_right ?_ hs0)
    have h1 : 0 ≤ 2 * c * K ^ 2 := by positivity
    linarith only [h1]
  · have h1 : fourSize a b (fun i ↦ r (x i)) ≤ 2 * c * fourSize a b x ^ 2 :=
      fourSize_comp_le hr hl h00 h0 hc ha hb
        ((mul_le_mul_of_nonneg_left (topOf_le hx) (by norm_num)).trans hρ2)
    have h2 : fourSize a b x ^ 2 ≤ (K * s) ^ 2 := pow_le_pow_left₀ (fourSize_nonneg ha hb x) main 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * c)
    have h4 : 0 ≤ K * s ^ 2 := by positivity
    rw [hr0] at h1
    refine h1.trans ?_
    linarith only [h3, h4]

end Chart

/-! ## Section 3. Laws of words along the paths of a comb -/

section Words

/-- **A LAW OF WORDS**: a property of a number of letters, of their product and of the sum of their
    linear parts. It holds for the empty word and goes over to products, to inverses with the
    negative sum and to larger numbers. -/
structure WordLaw {G M : Type*} [Group G] [AddGroup M] (P : ℕ → G → M → Prop) : Prop where
  one : P 0 1 0
  mul : ∀ {m m' : ℕ} {g g' : G} {v v' : M}, P m g v → P m' g' v' → P (m + m') (g * g') (v + v')
  inv : ∀ {m : ℕ} {g : G} {v : M}, P m g v → P m g⁻¹ (-v)
  mono : ∀ {m m' : ℕ} {g : G} {v : M}, m ≤ m' → P m g v → P m' g v

variable {N : Fin 4 → ℕ} {G M : Type*} [Group G] [AddCommGroup M] {P : ℕ → G → M → Prop}
  {V : Link4D N → G} {A : Link4D N → M}

theorem word_line (h : WordLaw P) (hV : ∀ e, P 1 (V e) (A e)) (x : Site4D N) (μ : Fin 4) (n : ℕ) :
    P n (axisHol V x μ n) (axisHol (sumField A) x μ n).toAdd := by
  induction n with
  | zero => exact h.one
  | succ n ih =>
    have h1 := h.mul ih (hV (along x μ n, μ))
    rw [axisHol_succ, axisHol_succ]
    exact h1

theorem word_seg (h : WordLaw P) (hV : ∀ e, P 1 (V e) (A e)) (x₀ : Site4D N) (a : Fin 4 → ℕ)
    (k : Fin 4) (p q : ℕ) :
    P (p + q) (seg V x₀ a k p q) (seg (sumField A) x₀ a k p q).toAdd :=
  h.mul (h.inv (word_line h hV _ k p)) (word_line h hV _ k q)

theorem word_comb (h : WordLaw P) (hV : ∀ e, P 1 (V e) (A e)) (x₀ : Site4D N) {n : ℕ}
    {w z : Fin 4 → ℕ} (hw : ∀ μ, w μ ≤ n) (hz : ∀ μ, z μ ≤ n) (k : ℕ) :
    P (2 * n * k) (comb V x₀ w z k) (comb (sumField A) x₀ w z k).toAdd := by
  induction k with
  | zero => exact h.one
  | succ k ih =>
    by_cases hk : k < 4
    · have h1 := h.mul ih (h.mono (m' := 2 * n) (by
        have h2 := hw ⟨k, hk⟩
        have h3 := hz ⟨k, hk⟩
        omega) (word_seg h hV x₀ (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩)))
      have e1 : comb V x₀ w z (k + 1) =
          comb V x₀ w z k * seg V x₀ (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩) :=
        comb_succ V x₀ w z ⟨k, hk⟩
      have e2 : comb (sumField A) x₀ w z (k + 1) = comb (sumField A) x₀ w z k *
          seg (sumField A) x₀ (mix k z w) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩) :=
        comb_succ (sumField A) x₀ w z ⟨k, hk⟩
      rw [e1, e2]
      exact h1
    · have e1 : comb V x₀ w z (k + 1) = comb V x₀ w z k := by
        simp only [comb, hk, ↓reduceDIte, mul_one]
      have e2 : comb (sumField A) x₀ w z (k + 1) = comb (sumField A) x₀ w z k := by
        simp only [comb, hk, ↓reduceDIte, mul_one]
      rw [e1, e2]
      exact h.mono (Nat.mul_le_mul_left _ (Nat.le_succ k)) ih

/-- **A LINK IN THE GAUGE OF A COMB UNDER A LAW OF WORDS.** -/
theorem word_combLink (h : WordLaw P) (hV : ∀ e, P 1 (V e) (A e)) (x₀ : Site4D N) {n : ℕ}
    {w z : Fin 4 → ℕ} (hw : ∀ μ, w μ ≤ n) (hz : ∀ μ, z μ ≤ n) {i : Fin 4} (hi : z i + 1 ≤ n) :
    P (17 * n) (combLink V x₀ w z i) (combSum A x₀ w z i) := by
  have hz' : ∀ μ, Function.update z i (z i + 1) μ ≤ n := by
    intro μ
    by_cases h : μ = i
    · rw [h, Function.update_self]
      exact hi
    · rw [Function.update_of_ne h]
      exact hz μ
  have h1 := h.mul (h.mul (word_comb h hV x₀ hw hz 4) (hV (pt x₀ z, i)))
    (h.inv (word_comb h hV x₀ hw hz' 4))
  exact h.mono (by omega) h1

/-- **THE PULL-BACK BY A MOVE UNDER A LAW OF WORDS.** -/
theorem word_pullBack (h : WordLaw P) (hV : ∀ e, P 1 (V e) (A e))
    (p : (Fin 4 → Bool) × Site4D N) (e : Link4D N) :
    P 1 (pullBack (isoMap p.1 p.2) V e) (moveField p A e) := by
  obtain ⟨x, μ⟩ := e
  change P 1
    (moveVal V (if p.1 μ then Move.up else Move.down) (onSites (isoMap p.1 p.2) x)
      (onSites (isoMap p.1 p.2) (shiftSite4D x μ)) μ)
    (moveVal (sumField A) (if p.1 μ then Move.up else Move.down) (onSites (isoMap p.1 p.2) x)
      (onSites (isoMap p.1 p.2) (shiftSite4D x μ)) μ).toAdd
  rcases Bool.eq_false_or_eq_true (p.1 μ) with hσ | hσ
  · simp only [hσ, ↓reduceIte]
    exact hV _
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte]
    exact h.inv (hV _)

/-- **A LINK OF THE BOX AT THE ORIGIN AFTER A MOVE**, in the gauge of a comb. -/
theorem word_place (h : WordLaw P) (hV : ∀ e, P 1 (V e) (A e)) (p : (Fin 4 → Bool) × Site4D N)
    {n : ℕ} (w : Fin 4 → Fin n) (q : Place n) :
    P (17 * n) (combLink (pullBack (isoMap p.1 p.2) V) 0 (num w) (num q.1) q.2)
      (combSum (moveField p A) 0 (num w) (num q.1) q.2) :=
  word_combLink h (word_pullBack h hV p) 0 (fun μ ↦ (num_lt w μ).le) (fun μ ↦ (num_lt q.1 μ).le)
    (num_lt q.1 q.2)

end Words

section Laws

variable {G R : Type*} [Group G] [Ring R] {S : R → ℝ} {s t : ℝ}

/-- The majorant of the second order grows with the number of the letters. -/
theorem majorant_mono (hs : 0 ≤ s) {m m' : ℕ} (hm : m ≤ m') :
    (1 + s + s ^ 2) ^ m - 1 - m * s ≤ (1 + s + s ^ 2) ^ m' - 1 - m' * s := by
  have h1 : 1 ≤ 1 + s + s ^ 2 := by linarith only [hs, sq_nonneg s]
  induction m', hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have h2 : 1 ≤ (1 + s + s ^ 2) ^ k := one_le_pow₀ h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s + s ^ 2)
    have e1 : (1 + s + s ^ 2) ^ (k + 1) = (1 + s + s ^ 2) ^ k * (1 + s + s ^ 2) := pow_succ _ k
    refine ih.trans ?_
    rw [e1, Nat.cast_add_one]
    linarith only [h3, sq_nonneg s]

theorem order2_mono (hs : 0 ≤ s) {m m' : ℕ} (hm : m ≤ m') {g g' v : R}
    (h : Order2 S s m g g' v) : Order2 S s m' g g' v := by
  have h1 : 1 ≤ 1 + s + s ^ 2 := by linarith only [hs, sq_nonneg s]
  have h2 := sub_le_sub_right (pow_le_pow_right₀ h1 hm) 1
  have h3 := majorant_mono hs hm
  exact ⟨h.near.trans h2, h.near'.trans h2, h.out.trans h3, h.back.trans h3⟩

/-- **WORDS TO THE SECOND ORDER** in a ring with a size are a law of words. -/
theorem wordLaw_order2 (hS : RingSize S) (hs : 0 ≤ s) (ρ : G →* R) :
    WordLaw fun m (g : G) (v : R) ↦ Order2 S s m (ρ g) (ρ g⁻¹) v where
  one := by
    have h : Order2 S s 0 (ρ 1) (ρ 1⁻¹) 0 := by
      rw [inv_one, map_one]
      exact order2_one hS s
    exact h
  mul := fun {m m' g g' v v'} h h' ↦ by
    have h1 : Order2 S s (m + m') (ρ (g * g')) (ρ (g * g')⁻¹) (v + v') := by
      rw [mul_inv_rev, map_mul, map_mul]
      exact order2_mul hS h h'
    exact h1
  inv := fun {m g v} h ↦ by
    have h1 : Order2 S s m (ρ g⁻¹) (ρ g⁻¹⁻¹) (-v) := by
      rw [inv_inv]
      exact order2_inv h
    exact h1
  mono := fun hm h ↦ order2_mono hs hm h

/-- **THE SIZE OF THE SUM OF THE LETTERS** is a law of words. -/
theorem wordLaw_size (hS : RingSize S) (ht : 0 ≤ t) :
    WordLaw fun m (_ : G) (v : R) ↦ S v ≤ m * t where
  one := le_of_eq (by rw [hS.zero, Nat.cast_zero, zero_mul])
  mul := fun {m m' _ _ v v'} h h' ↦ by
    have h1 : S (v + v') ≤ ((m + m' : ℕ) : ℝ) * t := by
      refine (hS.add v v').trans ((add_le_add h h').trans (le_of_eq ?_))
      rw [Nat.cast_add, add_mul]
    exact h1
  inv := fun {m _ v} h ↦ by
    have h1 : S (-v) ≤ m * t := by
      rw [hS.neg]
      exact h
    exact h1
  mono := fun hm h ↦ h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) ht)

end Laws

/-! ## Section 4. The rows of a box to the second order in a ring with a size -/

section Rows

variable {N : Fin 4 → ℕ} {n : ℕ} {α : Type*} {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}
  {G R : Type*} [Group G] [Ring R] [Module ℝ R] {S : R → ℝ} {s t : ℝ}

/-- The linear part of a row of a difference. -/
theorem rowForm_sub {M : Type*} [AddCommGroup M] [Module ℝ M] (w : α → Fin 4 → Fin n)
    (c : α → Place n → ℝ) (p : (Fin 4 → Bool) × Site4D N) (A A' : Link4D N → M) (a : α) :
    rowForm w c p (fun e ↦ A e - A' e) a = rowForm w c p A a - rowForm w c p A' a := by
  have h1 := rowForm_map w c (LinearMap.fst ℝ M M) p (fun e ↦ (A e, A' e)) a
  have h2 := rowForm_map w c (LinearMap.snd ℝ M M) p (fun e ↦ (A e, A' e)) a
  have h3 := rowForm_map w c (LinearMap.fst ℝ M M - LinearMap.snd ℝ M M) p
    (fun e ↦ (A e, A' e)) a
  exact h3.trans (congrArg₂ (· - ·) h1.symm h2.symm)

/-- The size of a weighted sum. -/
theorem size_row_le (hS : RingSize S) (hsm : ∀ (r : ℝ) x, S (r • x) ≤ |r| * S x) {a : α} {B : ℝ}
    {X : Place n → R} (hX : ∀ q, S (X q) ≤ B) :
    S (∑ q, c a q • X q) ≤ (∑ q, |c a q|) * B := by
  rw [sum_mul]
  exact (size_sum_le hS _ _).trans (sum_le_sum fun q _ ↦
    (hsm _ _).trans (mul_le_mul_of_nonneg_left (hX q) (abs_nonneg _)))

/-- **THE LINEAR PART OF A ROW** has at most the size of the letters, times their number. -/
theorem size_rowForm_le (hS : RingSize S) (hsm : ∀ (r : ℝ) x, S (r • x) ≤ |r| * S x) (ht : 0 ≤ t)
    {A : Link4D N → R} (hA : ∀ e, S (A e) ≤ t) (p : (Fin 4 → Bool) × Site4D N) (a : α) :
    S (rowForm w c p A a) ≤ (∑ q, |c a q|) * (((17 * n : ℕ) : ℝ) * t) := by
  have h1 : ∀ e, S (A e) ≤ ((1 : ℕ) : ℝ) * t := fun e ↦ by
    rw [Nat.cast_one, one_mul]
    exact hA e
  exact size_row_le hS hsm fun q ↦
    word_place (wordLaw_size hS ht) (V := sumField A) (A := A) h1 p (w a) q

/-- **A ROW OF THE LINKS OF A BOX TO THE SECOND ORDER** in a ring with a size: the links of the
    group are read through a homomorphism `ρ` into the ring, and the row is its linear part up to
    the square of the size of the letters times their number. -/
theorem size_row_sub_le (hS : RingSize S) (hsm : ∀ (r : ℝ) x, S (r • x) ≤ |r| * S x) (hs : 0 ≤ s)
    (hn : ((17 * n : ℕ) : ℝ) * s ≤ 1 / 2) (ρ : G →* R) {V : Link4D N → G}
    (hV : ∀ e, S (ρ (V e) - 1) ≤ s) (hV' : ∀ e, S (ρ (V e)⁻¹ - 1) ≤ s)
    (p : (Fin 4 → Bool) × Site4D N) (a : α) :
    S (∑ q, c a q •
        (ρ (combLink (pullBack (isoMap p.1 p.2) V) 0 (num (w a)) (num q.1) q.2) - 1) -
      rowForm w c p (fun e ↦ ρ (V e) - 1) a) ≤
        (∑ q, |c a q|) * (5 * (((17 * n : ℕ) : ℝ) * s) ^ 2) := by
  have h1 : ∑ q, c a q •
        (ρ (combLink (pullBack (isoMap p.1 p.2) V) 0 (num (w a)) (num q.1) q.2) - 1) -
      rowForm w c p (fun e ↦ ρ (V e) - 1) a =
        ∑ q, c a q • (ρ (combLink (pullBack (isoMap p.1 p.2) V) 0 (num (w a)) (num q.1) q.2) - 1 -
          combSum (moveField p fun e ↦ ρ (V e) - 1) 0 (num (w a)) (num q.1) q.2) := by
    unfold rowForm
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun q _ ↦ (smul_sub _ _ _).symm
  rw [h1]
  refine size_row_le hS hsm fun q ↦ ?_
  have h2 : ∀ e, Order2 S s 1 (ρ (V e)) (ρ (V e)⁻¹) (ρ (V e) - 1) := fun e ↦
    order2_letter hS (by rw [← map_mul, mul_inv_cancel, map_one]) (hV e) (hV' e)
  have h3 := word_place (wordLaw_order2 hS hs ρ) (V := V) (A := fun e ↦ ρ (V e) - 1) h2 p (w a) q
  exact h3.out.trans (majorant_le hs hn).2

end Rows

end

end Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D
