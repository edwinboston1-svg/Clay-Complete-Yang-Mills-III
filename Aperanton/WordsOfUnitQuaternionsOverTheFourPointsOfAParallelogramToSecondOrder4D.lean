/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
import Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D
import Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D
/-!
# Words of unit quaternions over the four points of a parallelogram to second order

Namespace `Aperanton.WordsOfUnitQuaternionsOverTheFourPointsOfAParallelogramToSecondOrder4D`.

## What it binds

A letter is a unit quaternion near one with an imaginary exponent `x` (`Letter`): it is
`1 + x + x ^ 2 / 2` up to `c` times the third power of the length of `x`. The points of the
exponential chart of SU(2) are letters, and so is every unit quaternion with a positive real part,
with its imaginary part as the exponent. A word is a product of letters. A framed link of a block
step is a word of three letters: the frame at its first site, the link, and the frame at its second
site, carried back along the link. The four points of a parallelogram are two configurations and the
two that come from them by an exchange of parts: the exponents are added and the sums agree.

## What it proves

1. `letter_chartE`, `letter_arcOf`, `arcOf_im`: THE CHART GIVES LETTERS with `c = 4`, and a unit
   quaternion is the letter of its imaginary part.
2. `word_near`: A WORD TO THE THIRD ORDER, with `c + 2` times the powers of the sum of the lengths.
3. `cross_bilinear`: THE POLAR IDENTITY WITH A FREE SCALE. Over a parallelogram the alternating sum
   of a quadratic form is half the difference of its values at two combinations of the sides, the
   wide one `a / l + l b` and the thin one `a / l - l b`, for every scale `l`.
4. `norm_cross_word_le`: the same for a word, up to the third order.
5. `abs_cross_framed_link_le`: THE SQUARE OF A FRAMED LINK OVER A PARALLELOGRAM is half the squared
   difference of the wide combination less that of the thin one, up to the distance of the framed
   link from one at the reference, times products in which one factor is the difference or the
   factors are a link and a frame.

## The proof

The chart along a line is a group of one parameter, so its remainder has a derivative that is the
remainder of the order before. The order of a word is raised letter by letter. The second order of a
framed link is half the square of the sum `D` of its exponents and half of three commutators; with
`D` in the place of one exponent two of the commutators hold `D`, and the third one is that of the
link and a frame.

## The row

An exchange of parts with a slowly varying part `e` changes a quadratic potential by its form at
`e a` and `(1 - e) a`. With the scale `l ^ 2 = e / (1 - e)` at the place of a term the thin
combination is of the order of the slope of `e`, and the wide one is `2` times the root of
`e (1 - e)` times `a`. So a lower bound of the form at one vector and an upper bound at a small one
are enough, and the weights drop out.

## The constants at the values the hypotheses force

The remainder is `8 (c + 2) (3 B) ^ 3` for exponents of at most `B`. At a coupling `κ` the exponents
are `κ ^ (- 1 / 2)` times a power of the side, and the potential has the factor `κ`: the sum of all
remainders is `κ ^ (- 1 / 2)` times a power of the side.

## The controls

Four equal points give zero on both sides. The forged claim leaves out that the four points are a
parallelogram: for the square on the real line and the points one, zero, zero, zero the left side is
one and the right side is two.

## The field it works towards

The exchange of outsides at every level (roots 2982, 3002), which stands in the second hypothesis of
the end theorem of SU(2) (root 2935).

## The names it supplies

`Letter`; `star_mul_unit`; `mul_star_unit`; `mul_self_of_re`; `letter_star`; `letter_turn`;
`norm_letter_sub_one`; `norm_letter_sub_lin`; `arcOf`; `abs_sqrt_one_sub_le`; `sq_norm_coe_add`;
`letter_arcOf`; `arcOf_im`; `norm_im_le_dev`; `mat_injective`; `chartE_add_smul`;
`hasDerivAt_chart_zero`; `hasDerivAt_chart`; `chartLin_re`; `letter_chartE`; `wordOf`; `wordForm`;
`wordForm_succ`; `norm_wordForm_le`; `word_numbers`; `word_near`; `wide`; `thin`; `wide_apply`;
`thin_apply`; `wide_neg`; `thin_neg`; `wide_map`; `thin_map`; `cross_bilinear`; `wordBil`;
`wordBil_apply`; `norm_cross_le_four`; `norm_cross_word_le`; `triple`; `cross_triple`;
`wide_triple`; `thin_triple`; `wordForm_triple`; `wordOf_triple`; `linkErr`; `linkErr_nonneg`;
`abs_re_le_norm`; `sq_dev_eq`; `re_commutator`; `norm_commutator_le`; `wordForm_framed`;
`abs_re_wordForm_framed_le`; `abs_cross_framed_link_le`.

## The domain of the statements

Unit quaternions with exponents of a length of at most one, words of any number of letters, real
vector spaces and bilinear maps, every scale different from zero.
-/

set_option autoImplicit false

namespace Aperanton.WordsOfUnitQuaternionsOverTheFourPointsOfAParallelogramToSecondOrder4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.LieExpHaarJacobian4D (expEucl_neg chartToLie)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (quat_inv_star)
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D (Tangent2 chartE
  mat mat_mul mat_chartE_add chartE_zero)
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev)
open Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D (chartLin
  two_mul_sq_chartLin norm_dev_chartE_sub_le)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D (cross)

/-! ## Section 1. A unit quaternion near one as a letter with an exponent -/

section Letters

variable {c : ℝ} {x u q : ℍ}

/-- **A LETTER WITH THE EXPONENT `x`**: a unit quaternion that is `1 + x + x ^ 2 / 2` up to `c`
    times the third power of the length of `x`, for an imaginary `x` that is at most one long. -/
structure Letter (c : ℝ) (x u : ℍ) : Prop where
  /-- The exponent is imaginary. -/
  re : x.re = 0
  /-- The exponent is at most one long. -/
  short : ‖x‖ ≤ 1
  /-- The letter has the length one. -/
  unit : ‖u‖ = 1
  /-- The letter is the exponential of its exponent up to the third order. -/
  near : ‖u - (1 + x + (1 / 2 : ℝ) • (x * x))‖ ≤ c * ‖x‖ ^ 3

theorem star_mul_unit (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, mul_one,
    Quaternion.coe_one]

theorem mul_star_unit (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, mul_one,
    Quaternion.coe_one]

/-- The square of an imaginary quaternion is minus the square of its length. -/
theorem mul_self_of_re (h : x.re = 0) : x * x = ((-‖x‖ ^ 2 : ℝ) : ℍ) := by
  have h1 : star x = -x := Quaternion.star_eq_neg.mpr h
  have h2 : x * star x = ((‖x‖ ^ 2 : ℝ) : ℍ) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  rw [h1, mul_neg] at h2
  rw [Quaternion.coe_neg, ← h2, neg_neg]

/-- The conjugate of a letter is a letter with the opposite exponent. -/
theorem letter_star (h : Letter c x u) : Letter c (-x) (star u) where
  re := by rw [Quaternion.re_neg, h.re, neg_zero]
  short := by
    rw [norm_neg]
    exact h.short
  unit := by
    rw [Quaternion.norm_star]
    exact h.unit
  near := by
    have h1 : star x = -x := Quaternion.star_eq_neg.mpr h.re
    have h2 : star u - (1 + -x + (1 / 2 : ℝ) • (-x * -x)) =
        star (u - (1 + x + (1 / 2 : ℝ) • (x * x))) := by
      rw [star_sub, star_add, star_add, star_one, Quaternion.star_smul, star_mul, h1]
    rw [h2, Quaternion.norm_star, norm_neg]
    exact h.near

/-- A letter that is turned by a unit quaternion has the turned exponent. -/
theorem letter_turn (hq : ‖q‖ = 1) (h : Letter c x u) :
    Letter c (q * x * star q) (q * u * star q) where
  re := by
    have h1 : star x = -x := Quaternion.star_eq_neg.mpr h.re
    refine Quaternion.star_eq_neg.mp ?_
    rw [star_mul, star_mul, star_star, h1, neg_mul, mul_neg, mul_assoc]
  short := by
    rw [norm_mul, norm_mul, Quaternion.norm_star, hq, one_mul, mul_one]
    exact h.short
  unit := by
    rw [norm_mul, norm_mul, Quaternion.norm_star, hq, one_mul, mul_one]
    exact h.unit
  near := by
    have h1 : q * x * star q * (q * x * star q) = q * (x * x) * star q := by
      calc q * x * star q * (q * x * star q) = q * x * (star q * q) * x * star q := by
            noncomm_ring
        _ = q * (x * x) * star q := by
            rw [star_mul_unit hq]
            noncomm_ring
    have h2 : q * u * star q - (1 + q * x * star q + (1 / 2 : ℝ) • (q * (x * x) * star q)) =
        q * (u - (1 + x + (1 / 2 : ℝ) • (x * x))) * star q := by
      rw [mul_sub, mul_add, mul_add, mul_one, sub_mul, add_mul, add_mul, mul_star_unit hq,
        mul_smul_comm, smul_mul_assoc]
    have h3 : ‖q * x * star q‖ = ‖x‖ := by
      rw [norm_mul, norm_mul, Quaternion.norm_star, hq, one_mul, mul_one]
    rw [h1, h2, h3, norm_mul, norm_mul, Quaternion.norm_star, hq, one_mul, mul_one]
    exact h.near

/-- A letter is as near to one as its exponent to zero, up to a factor. -/
theorem norm_letter_sub_one (hc : 0 ≤ c) (h : Letter c x u) : ‖u - 1‖ ≤ (c + 2) * ‖x‖ := by
  have h1 : u - 1 = (u - (1 + x + (1 / 2 : ℝ) • (x * x))) + (x + (1 / 2 : ℝ) • (x * x)) := by abel
  have h2 : ‖(1 / 2 : ℝ) • (x * x)‖ = 1 / 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_mul, sq]
  have h3 := norm_add_le (u - (1 + x + (1 / 2 : ℝ) • (x * x))) (x + (1 / 2 : ℝ) • (x * x))
  have h4 := norm_add_le x ((1 / 2 : ℝ) • (x * x))
  have x0 := norm_nonneg x
  have h5 : ‖x‖ ^ 2 ≤ ‖x‖ := pow_le_of_le_one x0 h.short two_ne_zero
  have h6 : ‖x‖ ^ 3 ≤ ‖x‖ := pow_le_of_le_one x0 h.short three_ne_zero
  have h7 := mul_le_mul_of_nonneg_left h6 hc
  have h8 := h.near
  rw [← h1] at h3
  rw [h2] at h4
  linarith only [h3, h4, h5, h7, h8, x0]

/-- A letter less one is its exponent up to the second order. -/
theorem norm_letter_sub_lin (hc : 0 ≤ c) (h : Letter c x u) :
    ‖u - 1 - x‖ ≤ (c + 1) * ‖x‖ ^ 2 := by
  have h1 : u - 1 - x = (u - (1 + x + (1 / 2 : ℝ) • (x * x))) + (1 / 2 : ℝ) • (x * x) := by abel
  have h2 : ‖(1 / 2 : ℝ) • (x * x)‖ = 1 / 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_mul, sq]
  have h3 := norm_add_le (u - (1 + x + (1 / 2 : ℝ) • (x * x))) ((1 / 2 : ℝ) • (x * x))
  have x0 := norm_nonneg x
  have h6 : ‖x‖ ^ 3 ≤ ‖x‖ ^ 2 := pow_le_pow_of_le_one x0 h.short (by norm_num)
  have h7 := mul_le_mul_of_nonneg_left h6 hc
  have h8 := h.near
  rw [← h1, h2] at h3
  linarith only [h3, h7, h8, sq_nonneg ‖x‖]

/-- The unit quaternion with the imaginary part `x` and a positive real part. -/
def arcOf (x : ℍ) : ℍ := ((√(1 - ‖x‖ ^ 2) : ℝ) : ℍ) + x

theorem abs_sqrt_one_sub_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |√(1 - s) - 1 + s / 2| ≤ s ^ 2 := by
  have h2 : √(1 - s) ≤ 1 - s / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith only [h1], ?_⟩
    linarith only [sq_nonneg s]
  have h3 : 1 - s / 2 - s ^ 2 / 2 ≤ √(1 - s) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h4 : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
    have h5 : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
    linarith only [h4, h5]
  have h6 := sq_nonneg s
  rw [abs_le]
  exact ⟨by linarith only [h3, h6], by linarith only [h2, h6]⟩

/-- A real number and an imaginary quaternion are orthogonal. -/
theorem sq_norm_coe_add (t : ℝ) (h : x.re = 0) : ‖(t : ℍ) + x‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, sq ‖x‖, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Quaternion.normSq_def']
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, h]
  ring

/-- **EVERY IMAGINARY QUATERNION OF A LENGTH OF AT MOST ONE** is the exponent of a letter. -/
theorem letter_arcOf (h : x.re = 0) (h1 : ‖x‖ ≤ 1) : Letter 1 x (arcOf x) where
  re := h
  short := h1
  unit := by
    have x0 := norm_nonneg x
    have h2 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ x0 h1
    have h3 : ‖arcOf x‖ ^ 2 = 1 := by
      unfold arcOf
      rw [sq_norm_coe_add _ h, Real.sq_sqrt (by linarith only [h2])]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3
  near := by
    have x0 := norm_nonneg x
    have h2 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ x0 h1
    have h3 : arcOf x - (1 + x + (1 / 2 : ℝ) • (x * x)) =
        ((√(1 - ‖x‖ ^ 2) - 1 + ‖x‖ ^ 2 / 2 : ℝ) : ℍ) := by
      rw [mul_self_of_re h]
      unfold arcOf
      apply Quaternion.ext <;>
        simp only [Quaternion.re_sub, Quaternion.re_add, Quaternion.imI_sub, Quaternion.imI_add,
          Quaternion.imJ_sub, Quaternion.imJ_add, Quaternion.imK_sub, Quaternion.imK_add,
          Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
          Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
          Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
          smul_eq_mul] <;> ring
    rw [h3, Quaternion.norm_coe, Real.norm_eq_abs, one_mul]
    refine (abs_sqrt_one_sub_le (sq_nonneg _) h2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one x0 h1 (by norm_num)

/-- A unit quaternion with a real part that is not negative is the letter of its imaginary part. -/
theorem arcOf_im (hu : ‖u‖ = 1) (h0 : 0 ≤ u.re) : arcOf u.im = u := by
  have h1 : ‖u‖ ^ 2 = u.re ^ 2 + ‖u.im‖ ^ 2 := by
    have h2 := sq_norm_coe_add u.re (x := u.im) (Quaternion.re_im u)
    rwa [Quaternion.re_add_im] at h2
  have h3 : √(1 - ‖u.im‖ ^ 2) = u.re := by
    have h4 : 1 - ‖u.im‖ ^ 2 = u.re ^ 2 := by
      rw [hu] at h1
      linarith only [h1]
    rw [h4]
    exact Real.sqrt_sq h0
  unfold arcOf
  rw [h3]
  exact Quaternion.re_add_im u

theorem norm_im_le_dev (u : ℍ) : ‖u.im‖ ≤ ‖u - 1‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 := sq_norm_coe_add (u.re - 1) (x := u.im) (Quaternion.re_im u)
  have h2 : ((u.re - 1 : ℝ) : ℍ) + u.im = u - 1 := by
    rw [Quaternion.coe_sub, Quaternion.coe_one, sub_add_eq_add_sub, Quaternion.re_add_im]
  rw [h2] at h1
  linarith only [h1, sq_nonneg (u.re - 1)]

end Letters

/-! ## Section 2. The exponential chart gives letters -/

section Chart

variable {v : Tangent2}

theorem mat_injective {g h : SU2Group} (e : mat g = mat h) : g = h := Subtype.ext (Subtype.ext e)

/-- The exponential chart along a line through zero is a group of one parameter. -/
theorem chartE_add_smul (s t : ℝ) (v : Tangent2) :
    chartE ((s + t) • v) = chartE (s • v) * chartE (t • v) := by
  refine mat_injective ?_
  have h0 : ∀ r : ℝ, mat (chartE (r • v)) =
      NormedSpace.exp (r • (chartToLie su2Subgroup isClosed_su2Subgroup v).1) := by
    intro r
    have e : (chartToLie su2Subgroup isClosed_su2Subgroup (r • v)).1 =
        r • (chartToLie su2Subgroup isClosed_su2Subgroup v).1 := by
      rw [map_smul]
      rfl
    change NormedSpace.exp (chartToLie su2Subgroup isClosed_su2Subgroup (r • v)).1 = _
    rw [e]
  rw [mat_mul, h0, h0, h0, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)

/-- The derivative of the chart along a line, at zero. -/
theorem hasDerivAt_chart_zero (v : Tangent2) :
    HasDerivAt (fun t : ℝ ↦ quat (chartE (t • v))) (chartLin v) 0 := by
  refine hasDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have h1 : (fun h : ℝ ↦ quat (chartE ((0 + h) • v)) - quat (chartE ((0 : ℝ) • v)) -
      h • chartLin v) =O[nhds 0] fun h : ℝ ↦ h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (2 * ‖v‖ ^ 2) ?_
    have d0 : (0 : ℝ) < 1 / (2 * (‖v‖ + 1)) := by positivity
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) d0] with h hh
    have h2 : |h| ≤ 1 / (2 * (‖v‖ + 1)) := by
      have h3 := mem_closedBall_zero_iff.mp hh
      rwa [Real.norm_eq_abs] at h3
    have h4 : ‖h • v‖ = |h| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h5 : ‖h • v‖ ≤ 1 / 2 := by
      rw [h4]
      have h6 := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
      refine h6.trans ?_
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
      linarith only [norm_nonneg v]
    have h7 := norm_dev_chartE_sub_le h5
    have h8 : quat (chartE ((0 + h) • v)) - quat (chartE ((0 : ℝ) • v)) - h • chartLin v =
        dev (chartE (h • v)) - chartLin (h • v) := by
      rw [zero_add, zero_smul, chartE_zero, quat_one, map_smul]
      rfl
    rw [h8]
    refine h7.trans (le_of_eq ?_)
    rw [h4, mul_pow, sq_abs, Real.norm_of_nonneg (sq_nonneg h)]
    ring
  exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)

/-- The derivative of the chart along a line. -/
theorem hasDerivAt_chart (v : Tangent2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ quat (chartE (s • v))) (quat (chartE (t • v)) * chartLin v) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ quat (chartE ((s - t) • v))) (chartLin v) t := by
    refine HasDerivAt.comp_sub_const (f := fun s : ℝ ↦ quat (chartE (s • v))) t t ?_
    rw [sub_self]
    exact hasDerivAt_chart_zero v
  have h2 := h1.const_mul (quat (chartE (t • v)))
  have h3 : (fun s : ℝ ↦ quat (chartE (s • v))) =
      fun s ↦ quat (chartE (t • v)) * quat (chartE ((s - t) • v)) := by
    funext s
    rw [← quat_mul, ← chartE_add_smul, add_sub_cancel]
  rw [h3]
  exact h2

/-- **THE LINEAR PART OF THE CHART IS IMAGINARY**: the real part of a unit quaternion is largest at
    one. -/
theorem chartLin_re (v : Tangent2) : (chartLin v).re = 0 := by
  have h1 := (innerSL ℝ (1 : ℍ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_chart_zero v)
  have h2 : IsLocalMax (⇑(innerSL ℝ (1 : ℍ)) ∘ fun t : ℝ ↦ quat (chartE (t • v))) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change inner ℝ (1 : ℍ) (quat (chartE (t • v))) ≤ inner ℝ (1 : ℍ) (quat (chartE ((0 : ℝ) • v)))
    rw [zero_smul, chartE_zero, quat_one, real_inner_self_eq_norm_sq, norm_one, one_pow]
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_one, norm_quat, one_mul]
  have h4 : inner ℝ (1 : ℍ) (chartLin v) = 0 := h2.hasDerivAt_eq_zero h1
  rw [Quaternion.inner_def, one_mul, Quaternion.re_star] at h4
  exact h4

/-- **A POINT OF THE CHART IS A LETTER** with its linear part as the exponent. -/
theorem letter_chartE (hv : ‖v‖ ≤ 1 / 2) : Letter 4 (chartLin v) (quat (chartE v)) where
  re := chartLin_re v
  short := by
    have h1 := two_mul_sq_chartLin v
    refine le_of_sq_le_sq ?_ zero_le_one
    have h2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
    linarith only [h1, h2]
  unit := norm_quat _
  near := by
    have h0 := two_mul_sq_chartLin v
    obtain ⟨x, hx⟩ : ∃ x, x = chartLin v := ⟨_, rfl⟩
    rw [← hx] at h0 ⊢
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℍ, ∀ s, F s =
        quat (chartE (s • v)) - (1 + s • x + (s ^ 2 / 2) • (x * x)) := ⟨_, fun _ ↦ rfl⟩
    have h1 : ∀ t : ℝ, HasDerivAt F (quat (chartE (t • v)) * x - (x + t • (x * x))) t := by
      intro t
      have a1 := hasDerivAt_chart v t
      rw [← hx] at a1
      have b1 : HasDerivAt (fun s : ℝ ↦ s • x) ((1 : ℝ) • x) t := (hasDerivAt_id t).smul_const x
      have b3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        have b4 := (hasDerivAt_pow 2 t).div_const 2
        have b5 : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by
          rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
          ring
        rwa [b5] at b4
      have b2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • (x * x)) (t • (x * x)) t :=
        b3.smul_const (x * x)
      have b6 := (b1.const_add (1 : ℍ)).add b2
      rw [one_smul] at b6
      have b7 := a1.sub b6
      have b8 : F = fun s ↦ quat (chartE (s • v)) - (1 + s • x + (s ^ 2 / 2) • (x * x)) :=
        funext hF
      rw [b8]
      exact b7
    have h3 : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖quat (chartE (t • v)) * x - (x + t • (x * x))‖ ≤ 2 * ‖v‖ ^ 2 * ‖x‖ := by
      intro t ht
      have a1 : quat (chartE (t • v)) * x - (x + t • (x * x)) =
          (dev (chartE (t • v)) - chartLin (t • v)) * x := by
        rw [map_smul, ← hx]
        change _ = (quat (chartE (t • v)) - 1 - t • x) * x
        rw [sub_mul, sub_mul, one_mul, smul_mul_assoc, sub_sub]
      have a2 : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg v) ht.2.le
      have a3 := norm_dev_chartE_sub_le (a2.trans hv)
      rw [a1, norm_mul]
      refine mul_le_mul_of_nonneg_right (a3.trans ?_) (norm_nonneg x)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a2 2) (by norm_num)
    have h4 : ‖F 1 - F 0‖ ≤ 2 * ‖v‖ ^ 2 * ‖x‖ :=
      norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ ↦ (h1 t).hasDerivWithinAt) h3
    have h5 : F 0 = 0 := by
      rw [hF, zero_smul, chartE_zero, quat_one, zero_smul, zero_pow two_ne_zero, zero_div,
        zero_smul, add_zero, add_zero, sub_self]
    have h6 : F 1 = quat (chartE v) - (1 + x + (1 / 2 : ℝ) • (x * x)) := by
      rw [hF, one_smul, one_smul, one_pow]
    rw [h5, sub_zero, h6] at h4
    refine h4.trans (le_of_eq ?_)
    rw [← h0]
    ring

end Chart

/-! ## Section 3. A word of letters to the third order -/

section Word

variable {c S : ℝ} {x y u : ℕ → ℍ} {n : ℕ}

/-- The product of the first `n` letters. -/
def wordOf (u : ℕ → ℍ) : ℕ → ℍ
  | 0 => 1
  | n + 1 => wordOf u n * u n

/-- **THE SECOND ORDER OF A WORD** in the exponents of its letters, as a form in two families. -/
def wordForm (n : ℕ) (x y : ℕ → ℍ) : ℍ :=
  ∑ i ∈ range n, ((1 / 2 : ℝ) • (x i * y i) + (∑ j ∈ range i, x j) * y i)

theorem wordForm_succ (n : ℕ) (x y : ℕ → ℍ) : wordForm (n + 1) x y =
    wordForm n x y + ((1 / 2 : ℝ) • (x n * y n) + (∑ j ∈ range n, x j) * y n) :=
  sum_range_succ _ _

theorem norm_wordForm_le (n : ℕ) (x y : ℕ → ℍ) :
    ‖wordForm n x y‖ ≤ (∑ i ∈ range n, ‖x i‖) * ∑ i ∈ range n, ‖y i‖ := by
  unfold wordForm
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  have h1 : ‖(1 / 2 : ℝ) • (x i * y i)‖ = 1 / 2 * (‖x i‖ * ‖y i‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_mul]
  have h2 : ‖(∑ j ∈ range i, x j) * y i‖ ≤ (∑ j ∈ range i, ‖x j‖) * ‖y i‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
  have h3 : ∑ j ∈ range (i + 1), ‖x j‖ ≤ ∑ j ∈ range n, ‖x j‖ :=
    sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hi)) fun _ _ _ ↦ norm_nonneg _
  rw [sum_range_succ] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (y i))
  have h5 := norm_add_le ((1 / 2 : ℝ) • (x i * y i)) ((∑ j ∈ range i, x j) * y i)
  have h6 := mul_nonneg (norm_nonneg (x i)) (norm_nonneg (y i))
  linarith only [h1, h2, h4, h5, h6]

/-- The numbers of one more letter. -/
theorem word_numbers (hc : 0 ≤ c) {s : ℝ} (S0 : 0 ≤ S) (s0 : 0 ≤ s) :
    (c + 2) * S ^ 2 + (c + 1) * s ^ 2 + S * ((c + 2) * s) ≤ (c + 2) * (S + s) ^ 2 ∧
      (c + 2) * S ^ 3 + c * s ^ 3 + S * ((c + 1) * s ^ 2) + S * S * ((c + 2) * s) ≤
        (c + 2) * (S + s) ^ 3 := by
  have h1 : 0 ≤ S * s := mul_nonneg S0 s0
  have h2 : 0 ≤ c * (S * s) := mul_nonneg hc h1
  have h3 : 0 ≤ S * S * s := mul_nonneg (mul_nonneg S0 S0) s0
  have h4 : 0 ≤ S * s * s := mul_nonneg h1 s0
  have h5 : 0 ≤ c * (S * S * s) := mul_nonneg hc h3
  have h6 : 0 ≤ c * (S * s * s) := mul_nonneg hc h4
  have h7 : 0 ≤ s ^ 3 := pow_nonneg s0 3
  constructor
  · linarith only [h1, h2, sq_nonneg s]
  · linarith only [h3, h4, h5, h6, h7]

/-- **A WORD OF LETTERS**: less one, less the sum of the exponents and less its second order it is
    at most `c + 2` times the first, second and third power of the sum of the lengths. -/
theorem word_near (hc : 0 ≤ c) (n : ℕ) (h : ∀ i < n, Letter c (x i) (u i)) :
    ‖wordOf u n - 1‖ ≤ (c + 2) * ∑ i ∈ range n, ‖x i‖ ∧
      ‖wordOf u n - 1 - ∑ i ∈ range n, x i‖ ≤ (c + 2) * (∑ i ∈ range n, ‖x i‖) ^ 2 ∧
        ‖wordOf u n - 1 - ∑ i ∈ range n, x i - wordForm n x x‖ ≤
          (c + 2) * (∑ i ∈ range n, ‖x i‖) ^ 3 := by
  induction n with
  | zero =>
    have h1 : wordOf u 0 - 1 = 0 := sub_self 1
    have h2 : wordForm 0 x x = 0 := sum_range_zero _
    rw [h1, h2, sum_range_zero, sum_range_zero, sub_zero, sub_zero, norm_zero]
    exact ⟨le_of_eq (by ring), le_of_eq (by ring), le_of_eq (by ring)⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun i hi ↦ h i (hi.trans (Nat.lt_add_one n))
    have hl := h n (Nat.lt_add_one n)
    have hQ := norm_wordForm_le n x x
    have hX := norm_sum_le (range n) x
    have S0 : 0 ≤ ∑ i ∈ range n, ‖x i‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    have hu : wordOf u (n + 1) = wordOf u n * u n := rfl
    rw [hu, wordForm_succ, sum_range_succ, sum_range_succ]
    have a0 := norm_letter_sub_one hc hl
    have a1 := norm_letter_sub_lin hc hl
    have a2 := hl.near
    have a3 := hl.unit
    have s0 := norm_nonneg (x n)
    obtain ⟨m1, m2⟩ := word_numbers hc S0 s0
    generalize wordOf u n = P at i1 i2 i3 ⊢
    generalize wordForm n x x = Q at i3 hQ ⊢
    generalize ∑ i ∈ range n, x i = X at i2 i3 hX ⊢
    generalize ∑ i ∈ range n, ‖x i‖ = T at i1 i2 i3 hQ hX S0 m1 m2 ⊢
    generalize (1 / 2 : ℝ) • (x n * x n) = z at a2 ⊢
    generalize ‖x n‖ = s at a0 a1 a2 s0 m1 m2 ⊢
    generalize x n = w at a1 a2 ⊢
    generalize u n = q at a0 a1 a2 a3 ⊢
    have p1 : ∀ a : ℍ, ‖a * q‖ = ‖a‖ := fun a ↦ by rw [norm_mul, a3, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · have e1 : P * q - 1 = (P - 1) * q + (q - 1) := by noncomm_ring
      have b1 := norm_add_le ((P - 1) * q) (q - 1)
      rw [← e1, p1] at b1
      linarith only [b1, i1, a0]
    · have e2 : P * q - 1 - (X + w) = (P - 1 - X) * q + (q - 1 - w) + X * (q - 1) := by
        noncomm_ring
      have b1 := norm_add_le ((P - 1 - X) * q + (q - 1 - w)) (X * (q - 1))
      have b2 := norm_add_le ((P - 1 - X) * q) (q - 1 - w)
      have b3 : ‖X * (q - 1)‖ ≤ T * ((c + 2) * s) := by
        rw [norm_mul]
        exact mul_le_mul hX a0 (norm_nonneg _) S0
      rw [← e2] at b1
      rw [p1] at b2
      linarith only [b1, b2, b3, i2, a1, m1]
    · have e3 : P * q - 1 - (X + w) - (Q + (z + X * w)) =
          (P - 1 - X - Q) * q + (q - (1 + w + z)) + X * (q - 1 - w) + Q * (q - 1) := by
        noncomm_ring
      have b1 := norm_add_le ((P - 1 - X - Q) * q + (q - (1 + w + z)) + X * (q - 1 - w))
        (Q * (q - 1))
      have b2 := norm_add_le ((P - 1 - X - Q) * q + (q - (1 + w + z))) (X * (q - 1 - w))
      have b3 := norm_add_le ((P - 1 - X - Q) * q) (q - (1 + w + z))
      have b4 : ‖X * (q - 1 - w)‖ ≤ T * ((c + 1) * s ^ 2) := by
        rw [norm_mul]
        exact mul_le_mul hX a1 (norm_nonneg _) S0
      have b5 : ‖Q * (q - 1)‖ ≤ T * T * ((c + 2) * s) := by
        rw [norm_mul]
        exact mul_le_mul hQ a0 (norm_nonneg _) (mul_nonneg S0 S0)
      rw [← e3] at b1
      rw [p1] at b3
      linarith only [b1, b2, b3, b4, b5, i3, a2, m2]

end Word

/-! ## Section 4. A quadratic form over the four points of a parallelogram -/

section Polar

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- **THE WIDE COMBINATION** of the two sides of four points, with a free scale `l`. -/
def wide (l : ℝ) (p : Fin 4 → E) : E := l⁻¹ • (p 0 - p 1) + l • (p 0 - p 2)

/-- **THE THIN COMBINATION** of the two sides of four points, with a free scale `l`. -/
def thin (l : ℝ) (p : Fin 4 → E) : E := l⁻¹ • (p 0 - p 1) - l • (p 0 - p 2)

theorem wide_apply {ι : Type*} (l : ℝ) (x : Fin 4 → ι → E) (i : ι) :
    wide l x i = wide l fun k ↦ x k i := rfl

theorem thin_apply {ι : Type*} (l : ℝ) (x : Fin 4 → ι → E) (i : ι) :
    thin l x i = thin l fun k ↦ x k i := rfl

theorem wide_neg (l : ℝ) (p : Fin 4 → E) : (wide l fun k ↦ -p k) = -wide l p := by
  unfold wide
  module

theorem thin_neg (l : ℝ) (p : Fin 4 → E) : (thin l fun k ↦ -p k) = -thin l p := by
  unfold thin
  module

theorem wide_map (f : E →ₗ[ℝ] F) (l : ℝ) (p : Fin 4 → E) :
    (wide l fun k ↦ f (p k)) = f (wide l p) := by
  unfold wide
  rw [map_add, map_smul, map_smul, map_sub, map_sub]

theorem thin_map (f : E →ₗ[ℝ] F) (l : ℝ) (p : Fin 4 → E) :
    (thin l fun k ↦ f (p k)) = f (thin l p) := by
  unfold thin
  rw [map_sub, map_smul, map_smul, map_sub, map_sub]

/-- **THE POLAR IDENTITY WITH A FREE SCALE.** Over the four points of a parallelogram the
    alternating sum of a quadratic form is half the difference of its values at the wide and at the
    thin combination of the two sides, for every scale. -/
theorem cross_bilinear (B : E →ₗ[ℝ] E →ₗ[ℝ] F) {p : Fin 4 → E} (hp : cross p = 0) {l : ℝ}
    (hl : l ≠ 0) : (cross fun k ↦ B (p k) (p k)) =
      (1 / 2 : ℝ) • (B (wide l p) (wide l p) - B (thin l p) (thin l p)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = p 0 - p 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = p 0 - p 2 := ⟨_, rfl⟩
  have h1 : p 1 = p 0 - a := by rw [ha, sub_sub_cancel]
  have h2 : p 2 = p 0 - b := by rw [hb, sub_sub_cancel]
  have h3 : p 3 = p 0 - a - b := by
    have h4 : p 0 - p 1 - p 2 + p 3 = 0 := hp
    have h5 : p 3 = p 0 - p 1 - p 2 + p 3 - (p 0 - p 1) + p 2 := by abel
    rw [h4] at h5
    rw [h5, ha, hb]
    abel
  have h6 : (cross fun k ↦ B (p k) (p k)) = B a b + B b a := by
    change B (p 0) (p 0) - B (p 1) (p 1) - B (p 2) (p 2) + B (p 3) (p 3) = _
    rw [h1, h2, h3]
    simp only [map_sub, LinearMap.sub_apply]
    abel
  have h7 : B (l⁻¹ • a) (l • b) = B a b := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hl, one_smul]
  have h8 : B (l • b) (l⁻¹ • a) = B b a := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hl, one_smul]
  rw [h6, ← h7, ← h8]
  unfold wide thin
  rw [← ha, ← hb]
  generalize l⁻¹ • a = A
  generalize l • b = C
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  module

end Polar

/-! ## Section 5. A word over the four points of a parallelogram -/

section CrossWord

variable {c S l : ℝ} {n : ℕ}

/-- The second order of a word as a bilinear map. -/
def wordBil (n : ℕ) : (ℕ → ℍ) →ₗ[ℝ] (ℕ → ℍ) →ₗ[ℝ] ℍ :=
  LinearMap.mk₂ ℝ (wordForm n)
    (fun x x' y ↦ by
      unfold wordForm
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, sum_add_distrib, add_mul, smul_add]
      abel)
    (fun t x y ↦ by
      unfold wordForm
      rw [smul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply]
      rw [← smul_sum, smul_mul_assoc, smul_mul_assoc, smul_add, smul_comm])
    (fun x y y' ↦ by
      unfold wordForm
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, mul_add, smul_add]
      abel)
    fun t x y ↦ by
      unfold wordForm
      rw [smul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply]
      rw [mul_smul_comm, mul_smul_comm, smul_add, smul_comm]

theorem wordBil_apply (n : ℕ) (x y : ℕ → ℍ) : wordBil n x y = wordForm n x y := rfl

theorem norm_cross_le_four {q : Fin 4 → ℍ} (h : ∀ k, ‖q k‖ ≤ S) : ‖cross q‖ ≤ 4 * S := by
  have h1 : cross q = q 0 - q 1 - q 2 + q 3 := rfl
  have h2 := norm_add_le (q 0 - q 1 - q 2) (q 3)
  have h3 := norm_sub_le (q 0 - q 1) (q 2)
  have h4 := norm_sub_le (q 0) (q 1)
  rw [h1]
  linarith only [h2, h3, h4, h 0, h 1, h 2, h 3]

/-- **A WORD OVER THE FOUR POINTS OF A PARALLELOGRAM** of its exponents: the alternating sum is half
    the difference of the second order at the wide and at the thin combination of the sides, up to
    the third power of the sum of the lengths. -/
theorem norm_cross_word_le (hc : 0 ≤ c) (hl : l ≠ 0) {x u : Fin 4 → ℕ → ℍ}
    (h : ∀ k, ∀ i < n, Letter c (x k i) (u k i)) (hx : cross x = 0)
    (hS : ∀ k, ∑ i ∈ range n, ‖x k i‖ ≤ S) :
    ‖(cross fun k ↦ wordOf (u k) n) - (1 / 2 : ℝ) • (wordForm n (wide l x) (wide l x) -
      wordForm n (thin l x) (thin l x))‖ ≤ 4 * ((c + 2) * S ^ 3) := by
  have h1 := cross_bilinear (wordBil n) hx hl
  simp only [wordBil_apply] at h1
  have h2 : (cross fun k ↦ ∑ i ∈ range n, x k i) = 0 := by
    have h3 : (cross fun k ↦ ∑ i ∈ range n, x k i) = ∑ i ∈ range n, cross x i := by
      change ∑ i ∈ range n, x 0 i - ∑ i ∈ range n, x 1 i - ∑ i ∈ range n, x 2 i +
        ∑ i ∈ range n, x 3 i = ∑ i ∈ range n, (x 0 i - x 1 i - x 2 i + x 3 i)
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
    rw [h3, hx]
    exact sum_eq_zero fun i _ ↦ rfl
  have h4 : (cross fun k ↦ wordOf (u k) n) - (cross fun k ↦ wordForm n (x k) (x k)) =
      cross fun k ↦ wordOf (u k) n - 1 - ∑ i ∈ range n, x k i - wordForm n (x k) (x k) := by
    have h5 : (cross fun k ↦ wordOf (u k) n - 1 - ∑ i ∈ range n, x k i -
        wordForm n (x k) (x k)) = (cross fun k ↦ wordOf (u k) n) -
          (cross fun k ↦ ∑ i ∈ range n, x k i) - cross fun k ↦ wordForm n (x k) (x k) := by
      unfold cross
      beta_reduce
      abel
    rw [h5, h2, sub_zero]
  rw [← h1, h4]
  refine norm_cross_le_four fun k ↦ ((word_near hc n (h k)).2.2).trans ?_
  have h6 : 0 ≤ ∑ i ∈ range n, ‖x k i‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h6 (hS k) 3) (by linarith only [hc])

end CrossWord

/-! ## Section 6. The square of a framed link over the four points of a parallelogram -/

section FramedLink

variable {c l B : ℝ} {z w y g : ℍ}

/-- Three letters, and the last one again for all later places. -/
def triple (a b c : ℍ) : ℕ → ℍ
  | 0 => a
  | 1 => b
  | _ + 2 => c

theorem cross_triple {a b c : Fin 4 → ℍ} (ha : cross a = 0) (hb : cross b = 0)
    (hc : cross c = 0) : (cross fun k ↦ triple (a k) (b k) (c k)) = 0 := by
  funext i
  rcases i with _ | _ | i
  · exact ha
  · exact hb
  · exact hc

theorem wide_triple (l : ℝ) (a b c : Fin 4 → ℍ) : (wide l fun k ↦ triple (a k) (b k) (c k)) =
    triple (wide l a) (wide l b) (wide l c) := by
  funext i
  rcases i with _ | _ | i <;> rfl

theorem thin_triple (l : ℝ) (a b c : Fin 4 → ℍ) : (thin l fun k ↦ triple (a k) (b k) (c k)) =
    triple (thin l a) (thin l b) (thin l c) := by
  funext i
  rcases i with _ | _ | i <;> rfl

theorem wordForm_triple (a b c : ℍ) : wordForm 3 (triple a b c) (triple a b c) =
    (1 / 2 : ℝ) • (a * a) + (1 / 2 : ℝ) • (b * b) + (1 / 2 : ℝ) • (c * c) + a * b +
      (a + b) * c := by
  rw [wordForm_succ, wordForm_succ, wordForm_succ]
  have h1 : wordForm 0 (triple a b c) (triple a b c) = 0 := sum_range_zero _
  rw [h1, sum_range_zero, sum_range_one, sum_range_succ, sum_range_one]
  change 0 + ((1 / 2 : ℝ) • (a * a) + 0 * a) + ((1 / 2 : ℝ) • (b * b) + a * b) +
    ((1 / 2 : ℝ) • (c * c) + (a + b) * c) = _
  rw [zero_mul]
  abel

theorem wordOf_triple (a b c : ℍ) : wordOf (triple a b c) 3 = a * b * c := by
  change 1 * a * b * c = _
  rw [one_mul]

/-- **THE ERROR OF ONE FRAMED LINK** in its difference `w + y - z`, its link part and its frame. -/
def linkErr (z w y : ℍ) : ℝ :=
  ‖w + y - z‖ ^ 2 + ‖w + y - z‖ * (‖z‖ + ‖w‖) + ‖w‖ * ‖z‖

theorem linkErr_nonneg (z w y : ℍ) : 0 ≤ linkErr z w y := by
  unfold linkErr
  positivity

theorem abs_re_le_norm (q : ℍ) : |q.re| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg q)
  have h1 := sq_norm_coe_add q.re (x := q.im) (Quaternion.re_im q)
  rw [Quaternion.re_add_im] at h1
  linarith only [h1, sq_nonneg ‖q.im‖]

/-- The square of the distance of a unit quaternion from one. -/
theorem sq_dev_eq (hg : ‖g‖ = 1) : ‖g - 1‖ ^ 2 = 2 - 2 * g.re := by
  have h1 := sq_norm_coe_add g.re (x := g.im) (Quaternion.re_im g)
  have h2 := sq_norm_coe_add (g.re - 1) (x := g.im) (Quaternion.re_im g)
  have h3 : ((g.re - 1 : ℝ) : ℍ) + g.im = g - 1 := by
    rw [Quaternion.coe_sub, Quaternion.coe_one, sub_add_eq_add_sub, Quaternion.re_add_im]
  rw [Quaternion.re_add_im, hg] at h1
  rw [h3] at h2
  linarith only [h1, h2]

theorem re_commutator (a b : ℍ) : (a * b - b * a).re = 0 := by
  rw [Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]
  ring

theorem norm_commutator_le (a b : ℍ) : ‖a * b - b * a‖ ≤ 2 * (‖a‖ * ‖b‖) := by
  have h1 := norm_sub_le (a * b) (b * a)
  rw [norm_mul, norm_mul] at h1
  linarith only [h1]

/-- The second order of a framed link: half the square of its difference and half of three
    commutators, two of which hold the difference. -/
theorem wordForm_framed (z w y : ℍ) : wordForm 3 (triple (-z) w y) (triple (-z) w y) =
    (1 / 2 : ℝ) • ((w + y - z) * (w + y - z)) + (1 / 2 : ℝ) •
      ((w * (w + y - z) - (w + y - z) * w) - (z * (w + y - z) - (w + y - z) * z) +
        (w * z - z * w)) := by
  rw [wordForm_triple]
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, neg_neg]
  module

/-- **THE REAL PART OF THE SECOND ORDER OF A FRAMED LINK** beside its value `g` at the reference:
    minus half the square of its difference, up to the distance of `g` from one times the error. -/
theorem abs_re_wordForm_framed_le (hz : z.re = 0) (hw : w.re = 0) (hy : y.re = 0) :
    |(wordForm 3 (triple (-z) w y) (triple (-z) w y) * g).re + 1 / 2 * ‖w + y - z‖ ^ 2| ≤
      ‖g - 1‖ * linkErr z w y := by
  rw [wordForm_framed]
  obtain ⟨D, hD⟩ : ∃ D, D = w + y - z := ⟨_, rfl⟩
  have hDr : D.re = 0 := by
    rw [hD, Quaternion.re_sub, Quaternion.re_add, hz, hw, hy, add_zero, sub_zero]
  unfold linkErr
  rw [← hD]
  obtain ⟨C, hC⟩ : ∃ C, C = (w * D - D * w) - (z * D - D * z) + (w * z - z * w) := ⟨_, rfl⟩
  rw [← hC]
  have hCr : C.re = 0 := by
    rw [hC, Quaternion.re_add, Quaternion.re_sub, re_commutator, re_commutator, re_commutator,
      sub_zero, add_zero]
  have hCn : ‖C‖ ≤ 2 * (‖w‖ * ‖D‖) + 2 * (‖z‖ * ‖D‖) + 2 * (‖w‖ * ‖z‖) := by
    have h1 := norm_add_le ((w * D - D * w) - (z * D - D * z)) (w * z - z * w)
    have h2 := norm_sub_le (w * D - D * w) (z * D - D * z)
    rw [← hC] at h1
    linarith only [h1, h2, norm_commutator_le w D, norm_commutator_le z D,
      norm_commutator_le w z]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 / 2 : ℝ) • (D * D) + (1 / 2 : ℝ) • C := ⟨_, rfl⟩
  rw [← hQ]
  have hQr : Q.re = -(1 / 2 * ‖D‖ ^ 2) := by
    rw [hQ, mul_self_of_re hDr, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, hCr,
      Quaternion.re_coe, smul_eq_mul, smul_eq_mul]
    ring
  have hQn : ‖Q‖ ≤ ‖D‖ ^ 2 + ‖D‖ * (‖z‖ + ‖w‖) + ‖w‖ * ‖z‖ := by
    have h1 := norm_add_le ((1 / 2 : ℝ) • (D * D)) ((1 / 2 : ℝ) • C)
    rw [← hQ, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      norm_mul] at h1
    linarith only [h1, hCn, mul_self_nonneg ‖D‖]
  have h1 : (Q * g).re + 1 / 2 * ‖D‖ ^ 2 = (Q * (g - 1)).re := by
    rw [mul_sub, mul_one, Quaternion.re_sub, hQr]
    ring
  rw [h1]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hQn (norm_nonneg _)

/-- **THE SQUARE OF A FRAMED LINK OVER THE FOUR POINTS OF A PARALLELOGRAM.** The exponents of the
    frame at its first site, of the link and of the frame at its second site run over the four
    points of parallelograms. Then the alternating sum of the squared distances of the framed link
    from one is half the squared difference of the wide combination less that of the thin one, up to
    the distance of its value at the reference from one, times the errors, and to the third power
    of the largest exponent. -/
theorem abs_cross_framed_link_le (hc : 0 ≤ c) (hl : l ≠ 0) (hg : ‖g‖ = 1)
    {z w y Z W Y : Fin 4 → ℍ} (hz : ∀ k, Letter c (z k) (Z k)) (hw : ∀ k, Letter c (w k) (W k))
    (hy : ∀ k, Letter c (y k) (Y k)) (pz : cross z = 0) (pw : cross w = 0) (py : cross y = 0)
    (bz : ∀ k, ‖z k‖ ≤ B) (bw : ∀ k, ‖w k‖ ≤ B) (by' : ∀ k, ‖y k‖ ≤ B) :
    |(cross fun k ↦ ‖star (Z k) * W k * Y k * g - 1‖ ^ 2) -
        1 / 2 * (‖wide l w + wide l y - wide l z‖ ^ 2 - ‖thin l w + thin l y - thin l z‖ ^ 2)| ≤
      ‖g - 1‖ * (linkErr (wide l z) (wide l w) (wide l y) +
        linkErr (thin l z) (thin l w) (thin l y)) + 8 * ((c + 2) * (3 * B) ^ 3) := by
  have hre : ∀ {p : Fin 4 → ℍ}, (∀ k, (p k).re = 0) →
      (wide l p).re = 0 ∧ (thin l p).re = 0 := by
    intro p hp
    unfold wide thin
    constructor
    · rw [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, Quaternion.re_sub,
        Quaternion.re_sub, hp, hp, hp, sub_zero, smul_zero, smul_zero, add_zero]
    · rw [Quaternion.re_sub, Quaternion.re_smul, Quaternion.re_smul, Quaternion.re_sub,
        Quaternion.re_sub, hp, hp, hp, sub_zero, smul_zero, smul_zero, sub_zero]
  have rz := hre fun k ↦ (hz k).re
  have rw' := hre fun k ↦ (hw k).re
  have ry := hre fun k ↦ (hy k).re
  have nz : cross (fun k ↦ -z k) = 0 := by
    have h1 : (cross fun k ↦ -z k) = -cross z := by
      unfold cross
      beta_reduce
      abel
    rw [h1, pz, neg_zero]
  have h1 := norm_cross_word_le (n := 3) (S := 3 * B) hc hl
    (x := fun k ↦ triple (-z k) (w k) (y k)) (u := fun k ↦ triple (star (Z k)) (W k) (Y k))
    (fun k i hi ↦ by
      rcases i with _ | _ | i
      · exact letter_star (hz k)
      · exact hw k
      · exact hy k)
    (cross_triple nz pw py)
    (fun k ↦ by
      rw [sum_range_succ, sum_range_succ, sum_range_one]
      change ‖-z k‖ + ‖w k‖ + ‖y k‖ ≤ 3 * B
      rw [norm_neg]
      linarith only [bz k, bw k, by' k])
  rw [wide_triple, thin_triple, wide_neg, thin_neg] at h1
  simp only [wordOf_triple] at h1
  have a1 := abs_re_wordForm_framed_le (g := g) rz.1 rw'.1 ry.1
  have a2 := abs_re_wordForm_framed_le (g := g) rz.2 rw'.2 ry.2
  generalize wordForm 3 (triple (-wide l z) (wide l w) (wide l y))
    (triple (-wide l z) (wide l w) (wide l y)) = Q₁ at h1 a1
  generalize wordForm 3 (triple (-thin l z) (thin l w) (thin l y))
    (triple (-thin l z) (thin l w) (thin l y)) = Q₂ at h1 a2
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → ℍ, ∀ k, P k = star (Z k) * W k * Y k := ⟨_, fun _ ↦ rfl⟩
  have hP1 : ∀ k, ‖P k * g‖ = 1 := fun k ↦ by
    rw [hP, norm_mul, norm_mul, norm_mul, Quaternion.norm_star, (hz k).unit, (hw k).unit,
      (hy k).unit, hg, one_mul, one_mul, one_mul]
  have hP2 : (fun k ↦ star (Z k) * W k * Y k) = P := (funext hP).symm
  rw [hP2] at h1
  have h2 : (cross fun k ↦ ‖star (Z k) * W k * Y k * g - 1‖ ^ 2) = -2 * (cross P * g).re := by
    have h3 : ∀ k, ‖star (Z k) * W k * Y k * g - 1‖ ^ 2 = 2 - 2 * (P k * g).re := fun k ↦ by
      rw [← hP, sq_dev_eq (hP1 k)]
    have h4 : (cross P * g).re = (P 0 * g).re - (P 1 * g).re - (P 2 * g).re + (P 3 * g).re := by
      unfold cross
      rw [add_mul, sub_mul, sub_mul, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_sub]
    unfold cross at h4 ⊢
    beta_reduce
    rw [h3, h3, h3, h3, h4]
    ring
  obtain ⟨R, hR⟩ : ∃ R, R = cross P - (1 / 2 : ℝ) • (Q₁ - Q₂) := ⟨_, rfl⟩
  rw [← hR] at h1
  have h5 : (cross P * g).re = (R * g).re + 1 / 2 * ((Q₁ * g).re - (Q₂ * g).re) := by
    have h6 : cross P = R + (1 / 2 : ℝ) • (Q₁ - Q₂) := by rw [hR, sub_add_cancel]
    rw [h6, add_mul, smul_mul_assoc, sub_mul, Quaternion.re_add, Quaternion.re_smul,
      Quaternion.re_sub, smul_eq_mul]
  have h7 : |(R * g).re| ≤ 4 * ((c + 2) * (3 * B) ^ 3) := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, hg, mul_one]
    exact h1
  rw [h2, h5]
  rw [abs_le] at a1 a2 h7 ⊢
  constructor
  · linarith only [a1.1, a1.2, a2.1, a2.2, h7.1, h7.2]
  · linarith only [a1.1, a1.2, a2.1, a2.2, h7.1, h7.2]

end FramedLink

end

end Aperanton.WordsOfUnitQuaternionsOverTheFourPointsOfAParallelogramToSecondOrder4D
