/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheCertificateAndTheSizeOfALeastFrameOnABox4D
/-!
# Two fields on one box, and the largest difference of the transitions between two boxes

Namespace `Aperanton.TwoFieldsOnOneBoxAndTheLargestDifferenceOfTheTransitionsBetweenTwoBoxes4D`.

## What it binds

Fields of unit quaternions `u`, `v` on the links of a box of four dimensions with the sides `k`
(roots 2960, 2961). `size k u` is the sum over the four directions of the root of the sum of
`‖u - 1‖ ^ 4`; `diffSize k u v` is the same sum with `u - v` in the place of `u - 1`.
`gapDiff k u v` is the sum over the plaquettes of the squared difference of the gaps of `u` and `v`,
`hub` the sum of the links that meet in a site. A transition `ω` is a function on the sites that
carries one field into another one: `ω (y + μ) = u(y)⁻¹ ω(y) u'(y)`. This is the relation of two
frames of one fine field that belong to two coarse sites, read on the sites that their cubes share.

## What it proves

1. `diffSize_le`: TWO FIELDS OF SMALL SIZE. Their difference in the fourth powers is at most 320
   times the squared differences of the gaps and of the imaginary parts of the hubs, on a box whose
   sides are between `n` and `2 n`; the number is the same for all boxes. `size_le_hub` is the case
   of one field.
2. `norm_sub_avg_le`, `exists_const_norm_sub_le`: THE CLIMB THROUGH THE SCALES. A function on a box
   whose sides are one, two or three times `2 ^ J`, with increments of the size `Λ` in the fourth
   powers, stays within `8 (J + 1) Λ` of one constant at every site.
3. `norm_transition_le`: THE LARGEST DIFFERENCE OF THE TRANSITIONS of two pairs of fields. At every
   site it is at most twice the mean difference over any set of sites and `96 (J + 1)` times the
   roots of the differences of the fields in the two boxes.

## The proof

For 1 the certificate of the box (root 2960) is applied to the difference of the two imaginary
parts; its curl is the difference of the gaps up to products, which the small size absorbs. For 2 a
cube of the side `2 m` is cut into sixteen cubes of the side `m`, and two means over neighbouring
cubes differ by the mean of the increments along the lines between them, by the inequality of Holder
at most a number times `Λ`, free of `m`. For 3 the increment of the difference of two transitions
holds the differences of the fields and the difference itself times the distance of the fields from
one; the smallness of `(J + 1)` times the root of the size takes the last part to the left side.

## The row

Roots 2960 and 2961 bound one field on a box by its curl and its divergence. Here two fields are
compared, and the largest value of a function whose increments are known in the fourth powers only
is bound with the number of the scales as a factor.

## The constants at the values the hypotheses force

The condition of 3 is `192 (J + 1) S ≤ 1` with `S` the root of the size. AGAINST THE QUANTITY IT
STANDS BESIDE: the root of the size of a least frame is of the order of the root of the energy of
the cube, so the energy must be small against `(J + 1) ^ (-2)`, the logarithm of the side squared.

## The controls

All fields one: a transition is a constant, and 3 says that the difference is at most twice its
mean. The forged claim leaves the mean out: the transitions one and minus one with all fields one
refute it.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`diffSize`; `gapDiff`; `imDiff`; `diffSize_nonneg`; `gapDiff_nonneg`; `imDiff_livesOn`;
`sq_norm_sub_le_im`; `diffSize_le_imDiff`; `sq_curl_imDiff_le`; `sum_plaqs_mul_le`;
`half_curl_imDiff_le`; `sum_divPart_imDiff`; `diffSize_le`; `unitLinks_one`; `size_le_hub`; `Flat`;
`cube`; `mem_cube`; `card_cube`; `fwd`; `fwd_zero`; `fwd_self`; `fwd_of_ne`; `fwd_succ`; `fwd_add`;
`sum_line_four_le`; `sum_line_le`; `sum_line_sq_le`; `sum_shift_le`; `avg`; `norm_avg_fwd_sub_le`;
`mixed`; `mixed_succ`; `norm_avg_sub_le`; `at_`; `sum_double`; `norm_avg_double_sub_le`;
`norm_sub_avg_le`; `exists_const_norm_sub_le`; `sum_pow_four_le`; `norm_step_transition_le`;
`sum_links_pow_le`; `sum_links_sub_one_pow_le`; `sum_four_pow_le`; `flat_transition`;
`norm_transition_le`.

## The domain of the statements

Every box of four dimensions with the stated sides; the sides `2 ^ J` times one, two or three in 2
and 3; functions with values in a normed space in 2.
-/

set_option autoImplicit false

namespace Aperanton.TwoFieldsOnOneBoxAndTheLargestDifferenceOfTheTransitionsBetweenTwoBoxes4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LinkFieldsOnABox4D
open Aperanton.LeastFramesOnABox4D

/-! ## Section 1. Two fields on one box -/

section Difference

variable {k : Pt} {n : ℝ} {u v : LinkField}

/-- **(1) `diffSize`.** The size of the difference of two fields on the links of a box, in the
    fourth powers. -/
def diffSize (k : Pt) (u v : LinkField) : ℝ := ∑ μ, √(∑ y ∈ links k μ, ‖u μ y - v μ y‖ ^ 4)

/-- **(1) `gapDiff`.** The sum of the squared differences of the gaps of the plaquettes. -/
def gapDiff (k : Pt) (u v : LinkField) : ℝ :=
  ∑ a, ∑ b, ∑ y ∈ plaqs k a b, ‖gap u a b y - gap v a b y‖ ^ 2

/-- **(1) `imDiff`.** The difference of the imaginary parts, zero across the walls. -/
def imDiff (k : Pt) (u v : LinkField) : LinkField := fun μ y ↦ imPart k u μ y - imPart k v μ y

theorem diffSize_nonneg (k : Pt) (u v : LinkField) : 0 ≤ diffSize k u v :=
  sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem gapDiff_nonneg (k : Pt) (u v : LinkField) : 0 ≤ gapDiff k u v :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem imDiff_livesOn (k : Pt) (u v : LinkField) (a : Fin 4) : LivesOn k a (imDiff k u v a) :=
  fun y hy ↦ by
    unfold imDiff
    rw [imPart_livesOn k u a y hy, imPart_livesOn k v a y hy, sub_zero]

/-- Near the unit two unit quaternions are as far as their imaginary parts, up to a factor. -/
theorem sq_norm_sub_le_im {a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ra : 3 / 4 ≤ a.re)
    (rb : 3 / 4 ≤ b.re) : ‖a - b‖ ^ 2 ≤ 2 * ‖(a - b).im‖ ^ 2 := by
  have a2 := sq_norm_eq a
  have b2 := sq_norm_eq b
  rw [ha, one_pow] at a2
  rw [hb, one_pow] at b2
  have d1 := sq_norm_eq (a - b)
  have d2 := sq_norm_im_eq (a - b)
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
    at d1 d2
  obtain ⟨s, hs⟩ : ∃ s, s = (a.imI - b.imI) ^ 2 + (a.imJ - b.imJ) ^ 2 + (a.imK - b.imK) ^ 2 :=
    ⟨_, rfl⟩
  have s0 : 0 ≤ s := by
    rw [hs]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨t, ht⟩ : ∃ t, t = (a.imI + b.imI) ^ 2 + (a.imJ + b.imJ) ^ 2 + (a.imK + b.imK) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (a.imI - b.imI) * (a.imI + b.imI) +
      (a.imJ - b.imJ) * (a.imJ + b.imJ) + (a.imK - b.imK) * (a.imK + b.imK) := ⟨_, rfl⟩
  have h1 : (a.re - b.re) * (a.re + b.re) = -c := by
    rw [hc]
    linear_combination b2 - a2
  have h2 : c ^ 2 ≤ s * t := by
    rw [hc, hs, ht]
    have e1 := sq_nonneg ((a.imI - b.imI) * (a.imJ + b.imJ) - (a.imJ - b.imJ) * (a.imI + b.imI))
    have e2 := sq_nonneg ((a.imI - b.imI) * (a.imK + b.imK) - (a.imK - b.imK) * (a.imI + b.imI))
    have e3 := sq_nonneg ((a.imJ - b.imJ) * (a.imK + b.imK) - (a.imK - b.imK) * (a.imJ + b.imJ))
    linarith only [e1, e2, e3]
  have ra2 : 9 / 16 ≤ a.re ^ 2 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) ra 2)
  have rb2 : 9 / 16 ≤ b.re ^ 2 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) rb 2)
  have h3 : t ≤ 7 / 4 := by
    rw [ht]
    have e1 := sq_nonneg (a.imI - b.imI)
    have e2 := sq_nonneg (a.imJ - b.imJ)
    have e3 := sq_nonneg (a.imK - b.imK)
    linarith only [e1, e2, e3, a2, b2, ra2, rb2]
  have h4 : 9 / 4 ≤ (a.re + b.re) ^ 2 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) (by linarith only [ra, rb]) 2)
  have h5 : ((a.re - b.re) * (a.re + b.re)) ^ 2 ≤ s * (7 / 4) := by
    rw [h1, neg_sq]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 s0)
  have h6 : (a.re - b.re) ^ 2 * (9 / 4) ≤ ((a.re - b.re) * (a.re + b.re)) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  rw [d1, d2]
  linarith only [h5, h6, hs, s0]

/-- The difference of two fields by the difference of their imaginary parts. -/
theorem diffSize_le_imDiff (hu : UnitLinks u) (hv : UnitLinks v)
    (ru : ∀ μ, ∀ y ∈ links k μ, 3 / 4 ≤ (u μ y).re)
    (rv : ∀ μ, ∀ y ∈ links k μ, 3 / 4 ≤ (v μ y).re) :
    diffSize k u v ≤ 2 * ∑ μ, √(∑ y ∈ sites k, ‖imDiff k u v μ y‖ ^ 4) := by
  unfold diffSize
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  have h1 : ∑ y ∈ links k μ, ‖u μ y - v μ y‖ ^ 4 ≤
      2 ^ 2 * ∑ y ∈ sites k, ‖imDiff k u v μ y‖ ^ 4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_links_le k μ (h := fun y ↦
      ‖imDiff k u v μ y‖ ^ 4) fun y ↦ pow_nonneg (norm_nonneg _) 4) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun y hy ↦ ?_
    have h2 := pow_le_pow_left₀ (sq_nonneg _)
      (sq_norm_sub_le_im (hu μ y) (hv μ y) (ru μ y hy) (rv μ y hy)) 2
    have e : imDiff k u v μ y = (u μ y - v μ y).im := by
      unfold imDiff
      rw [imPart_of_mem hy, imPart_of_mem hy, Quaternion.im_sub]
    rw [e]
    calc ‖u μ y - v μ y‖ ^ 4 = (‖u μ y - v μ y‖ ^ 2) ^ 2 := by ring
      _ ≤ (2 * ‖(u μ y - v μ y).im‖ ^ 2) ^ 2 := h2
      _ = 2 ^ 2 * ‖(u μ y - v μ y).im‖ ^ 4 := by ring
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **(1) `sq_curl_imDiff_le`.** The curl of the difference of the imaginary parts at one plaquette:
    the difference of the gaps and products of a difference with a link less one. -/
theorem sq_curl_imDiff_le {a b : Fin 4} {y : Pt} (h1 : y ∈ links k a) (h2 : up y a ∈ links k b)
    (h3 : y ∈ links k b) (h4 : up y b ∈ links k a) :
    ‖inc (imDiff k u v) a b y - inc (imDiff k u v) b a y‖ ^ 2 ≤
      2 * ‖gap u a b y - gap v a b y‖ ^ 2 +
        8 * (‖u a y - v a y‖ ^ 2 * ‖u b (up y a) - 1‖ ^ 2 +
          ‖v a y - 1‖ ^ 2 * ‖u b (up y a) - v b (up y a)‖ ^ 2 +
            ‖u b y - v b y‖ ^ 2 * ‖u a (up y b) - 1‖ ^ 2 +
              ‖v b y - 1‖ ^ 2 * ‖u a (up y b) - v a (up y b)‖ ^ 2) := by
  have e0 : inc (imDiff k u v) a b y - inc (imDiff k u v) b a y =
      (inc (imPart k u) a b y - inc (imPart k u) b a y) -
        (inc (imPart k v) a b y - inc (imPart k v) b a y) := by
    unfold inc imDiff
    abel
  have e : inc (imDiff k u v) a b y - inc (imDiff k u v) b a y =
      ((u a y - v a y) * (u b (up y a) - 1) + (v a y - 1) * (u b (up y a) - v b (up y a)) -
        (u b y - v b y) * (u a (up y b) - 1) - (v b y - 1) * (u a (up y b) - v a (up y b)) -
          (gap u a b y - gap v a b y)).im := by
    rw [e0, curl_eq h1 h2 h3 h4, curl_eq h1 h2 h3 h4, ← Quaternion.im_sub]
    refine congrArg (fun x : ℍ ↦ x.im) ?_
    noncomm_ring
  obtain ⟨p₁, hp₁⟩ : ∃ p, p = ‖u a y - v a y‖ * ‖u b (up y a) - 1‖ := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p, p = ‖v a y - 1‖ * ‖u b (up y a) - v b (up y a)‖ := ⟨_, rfl⟩
  obtain ⟨p₃, hp₃⟩ : ∃ p, p = ‖u b y - v b y‖ * ‖u a (up y b) - 1‖ := ⟨_, rfl⟩
  obtain ⟨p₄, hp₄⟩ : ∃ p, p = ‖v b y - 1‖ * ‖u a (up y b) - v a (up y b)‖ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ‖gap u a b y - gap v a b y‖ := ⟨_, rfl⟩
  have h5 : ‖inc (imDiff k u v) a b y - inc (imDiff k u v) b a y‖ ≤ p₁ + p₂ + p₃ + p₄ + g := by
    rw [e, hp₁, hp₂, hp₃, hp₄, hg, ← norm_mul, ← norm_mul, ← norm_mul, ← norm_mul]
    refine (norm_im_le _).trans ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl))
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← hp₁, ← hp₂, ← hp₃, ← hp₄, ← hg]
  refine h6.trans ?_
  nlinarith [sq_nonneg (p₁ + p₂ + p₃ + p₄ - g), sq_nonneg (p₁ - p₂), sq_nonneg (p₁ - p₃),
    sq_nonneg (p₁ - p₄), sq_nonneg (p₂ - p₃), sq_nonneg (p₂ - p₄), sq_nonneg (p₃ - p₄)]

/-- Products over the plaquettes by the fourth powers over the links. -/
theorem sum_plaqs_mul_le {a b : Fin 4} (hab : a ≠ b) (k : Pt) (f g : Pt → ℝ) :
    ∑ y ∈ plaqs k a b, f y ^ 2 * g (up y a) ^ 2 ≤
      √(∑ y ∈ links k a, f y ^ 4) * √(∑ y ∈ links k b, g y ^ 4) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt (plaqs k a b) (fun y ↦ f y ^ 2)
    fun y ↦ g (up y a) ^ 2
  have e1 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x ↦ by ring
  simp only [e1] at h1
  have p4 : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x ↦ by
    rw [← e1]
    exact sq_nonneg _
  refine h1.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))
  · exact sum_plaqs_le k (f := fun y ↦ f y ^ 4) fun y ↦ p4 _
  · exact sum_plaqs_up_le hab k (f := fun y ↦ g y ^ 4) fun y ↦ p4 _

/-- **(1) `half_curl_imDiff_le`.** Half of the squared curl of the difference of the imaginary
    parts, over the box. -/
theorem half_curl_imDiff_le (k : Pt) (u v : LinkField) :
    1 / 2 * ∑ a, ∑ b, ∑ y ∈ plaqs k a b,
        ‖inc (imDiff k u v) a b y - inc (imDiff k u v) b a y‖ ^ 2 ≤
      gapDiff k u v + 8 * (diffSize k u v * (size k u + size k v)) := by
  obtain ⟨B, hB⟩ : ∃ B : Fin 4 → ℝ, ∀ a, B a = √(∑ y ∈ links k a, ‖u a y - v a y‖ ^ 4) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → ℝ, ∀ a, S a = √(∑ y ∈ links k a, ‖u a y - 1‖ ^ 4) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin 4 → ℝ, ∀ a, Z a = √(∑ y ∈ links k a, ‖v a y - 1‖ ^ 4) :=
    ⟨_, fun _ ↦ rfl⟩
  have B0 : ∀ a, 0 ≤ B a := fun a ↦ by rw [hB]; exact Real.sqrt_nonneg _
  have S0 : ∀ a, 0 ≤ S a := fun a ↦ by rw [hS]; exact Real.sqrt_nonneg _
  have Z0 : ∀ a, 0 ≤ Z a := fun a ↦ by rw [hZ]; exact Real.sqrt_nonneg _
  have h1 : ∀ a b, ∑ y ∈ plaqs k a b,
      ‖inc (imDiff k u v) a b y - inc (imDiff k u v) b a y‖ ^ 2 ≤
        2 * ∑ y ∈ plaqs k a b, ‖gap u a b y - gap v a b y‖ ^ 2 +
          8 * (B a * S b + Z a * B b + B b * S a + Z b * B a) := by
    intro a b
    by_cases hab : a = b
    · have h2 : ∑ y ∈ plaqs k a b,
          ‖inc (imDiff k u v) a b y - inc (imDiff k u v) b a y‖ ^ 2 = 0 := by
        refine sum_eq_zero fun y _ ↦ ?_
        rw [hab, sub_self, norm_zero]
        exact zero_pow two_ne_zero
      rw [h2]
      have h3 : 0 ≤ ∑ y ∈ plaqs k a b, ‖gap u a b y - gap v a b y‖ ^ 2 :=
        sum_nonneg fun _ _ ↦ sq_nonneg _
      have h4 := mul_nonneg (B0 a) (S0 b)
      have h5 := mul_nonneg (Z0 a) (B0 b)
      have h6 := mul_nonneg (B0 b) (S0 a)
      have h7 := mul_nonneg (Z0 b) (B0 a)
      linarith
    · have h2 := sum_le_sum fun y (hy : y ∈ plaqs k a b) ↦ sq_curl_imDiff_le (u := u) (v := v)
        (links_of_plaq hab hy).1 (links_of_plaq hab hy).2.1 (links_of_plaq hab hy).2.2.1
        (links_of_plaq hab hy).2.2.2
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib,
        sum_add_distrib] at h2
      have t1 := sum_plaqs_mul_le hab k (fun y ↦ ‖u a y - v a y‖) fun y ↦ ‖u b y - 1‖
      have t2 := sum_plaqs_mul_le hab k (fun y ↦ ‖v a y - 1‖) fun y ↦ ‖u b y - v b y‖
      have t3 := sum_plaqs_mul_le (Ne.symm hab) k (fun y ↦ ‖u b y - v b y‖) fun y ↦ ‖u a y - 1‖
      have t4 := sum_plaqs_mul_le (Ne.symm hab) k (fun y ↦ ‖v b y - 1‖) fun y ↦ ‖u a y - v a y‖
      rw [plaqs_comm] at t3 t4
      rw [← hB, ← hS] at t1 t3
      rw [← hB, ← hZ] at t2 t4
      linarith
  have h2 : ∑ a, ∑ b, ∑ y ∈ plaqs k a b,
      ‖inc (imDiff k u v) a b y - inc (imDiff k u v) b a y‖ ^ 2 ≤
        ∑ a, ∑ b, (2 * ∑ y ∈ plaqs k a b, ‖gap u a b y - gap v a b y‖ ^ 2 +
          8 * (B a * S b + Z a * B b + B b * S a + Z b * B a)) :=
    sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ h1 a b
  have h3 : ∑ a, ∑ b, (2 * ∑ y ∈ plaqs k a b, ‖gap u a b y - gap v a b y‖ ^ 2 +
      8 * (B a * S b + Z a * B b + B b * S a + Z b * B a)) =
        2 * gapDiff k u v + 16 * ((∑ a, B a) * (∑ a, S a + ∑ a, Z a)) := by
    unfold gapDiff
    simp only [Fin.sum_univ_four]
    ring
  have e1 : ∑ a, B a = diffSize k u v := sum_congr rfl fun a _ ↦ hB a
  have e2 : ∑ a, S a = size k u := sum_congr rfl fun a _ ↦ hS a
  have e3 : ∑ a, Z a = size k v := sum_congr rfl fun a _ ↦ hZ a
  rw [h3, e1, e2, e3] at h2
  linarith

/-- The divergence of the difference of the imaginary parts. -/
theorem sum_divPart_imDiff {z : Pt} (hz : z ∈ sites k) (u v : LinkField) :
    ∑ μ, divPart (imDiff k u v μ) μ z = (hub k u z).im - (hub k v z).im := by
  rw [← sum_divPart_eq hz, ← sum_divPart_eq hz, ← sum_sub_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  unfold divPart imDiff
  by_cases h : 0 < z μ
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    abel
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero, sub_zero, sub_zero]

/-- **(1) `diffSize_le`.** TWO FIELDS OF SMALL SIZE ON ONE BOX: their difference in the fourth
    powers by the differences of their gaps and of the imaginary parts of their hubs. The constant
    is the same for all boxes. -/
theorem diffSize_le (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    (hu : UnitLinks u) (hv : UnitLinks v) (hs : size k u + size k v ≤ 1 / 2560) :
    diffSize k u v ≤ 320 * (gapDiff k u v +
      ∑ y ∈ sites k, ‖(hub k u y).im - (hub k v y).im‖ ^ 2) := by
  have su := size_nonneg k u
  have sv := size_nonneg k v
  have h1 := diffSize_le_imDiff (k := k) hu hv
    (fun μ y hy ↦ re_ge_of_size hu (by linarith) hy)
    fun μ y hy ↦ re_ge_of_size hv (by linarith) hy
  have h2 := sum_sqrt_pow_four_le hn hk hk' (imDiff_livesOn k u v)
  have h3 := half_curl_imDiff_le k u v
  have h4 : ∑ y ∈ sites k, ‖∑ a, divPart (imDiff k u v a) a y‖ ^ 2 =
      ∑ y ∈ sites k, ‖(hub k u y).im - (hub k v y).im‖ ^ 2 :=
    sum_congr rfl fun y hy ↦ by rw [sum_divPart_imDiff hy]
  rw [h4] at h2
  have h5 := mul_le_mul_of_nonneg_left hs (diffSize_nonneg k u v)
  linarith

/-- The field with all links one. -/
theorem unitLinks_one : UnitLinks fun _ _ ↦ (1 : ℍ) := fun _ _ ↦ norm_one

/-- **(1) `size_le_hub`.** The size of one field by its energy and the imaginary parts of its hubs:
    the case of the field one in the place of the second field. -/
theorem size_le_hub (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    (hu : UnitLinks u) (hs : size k u ≤ 1 / 2560) :
    size k u ≤ 320 * (energy k u + ∑ y ∈ sites k, ‖(hub k u y).im‖ ^ 2) := by
  have e1 : size k (fun _ _ ↦ (1 : ℍ)) = 0 := by
    refine sum_eq_zero fun μ _ ↦ ?_
    have h : ∑ y ∈ links k μ, ‖(1 : ℍ) - 1‖ ^ 4 = 0 := sum_eq_zero fun y _ ↦ by
      rw [sub_self, norm_zero, zero_pow four_ne_zero]
    exact (congrArg Real.sqrt h).trans Real.sqrt_zero
  have e2 : gapDiff k u (fun _ _ ↦ (1 : ℍ)) = energy k u := by
    unfold gapDiff energy
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun y _ ↦ ?_
    have h : gap (fun _ _ ↦ (1 : ℍ)) a b y = 0 := by
      unfold gap
      exact sub_self _
    rw [h, sub_zero]
  have e3 : ∀ y ∈ sites k, (hub k (fun _ _ ↦ (1 : ℍ)) y).im = 0 := fun y hy ↦ by
    rw [← sum_divPart_eq hy]
    have h : ∀ μ z, imPart k (fun _ _ ↦ (1 : ℍ)) μ z = 0 := fun μ z ↦ by
      unfold imPart
      split_ifs
      · exact Quaternion.im_one
      · rfl
    refine sum_eq_zero fun μ _ ↦ ?_
    unfold divPart
    rw [h, h, ite_self, sub_zero]
  have h1 := diffSize_le (v := fun _ _ ↦ (1 : ℍ)) hn hk hk' hu unitLinks_one
    (by rw [e1, add_zero]; exact hs)
  have e4 : diffSize k u (fun _ _ ↦ (1 : ℍ)) = size k u := rfl
  have e5 : ∑ y ∈ sites k, ‖(hub k u y).im - (hub k (fun _ _ ↦ (1 : ℍ)) y).im‖ ^ 2 =
      ∑ y ∈ sites k, ‖(hub k u y).im‖ ^ 2 := sum_congr rfl fun y hy ↦ by
    rw [e3 y hy, sub_zero]
  rw [e2, e4, e5] at h1
  exact h1

end Difference

/-! ## Section 2. The largest value of a function by the fourth powers of its increments -/

section Largest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k p q : Pt} {F : Pt → E} {Λ : ℝ}

/-- **(2) `Flat`.** The fourth powers of the increments of `F` along the links of the box have a sum
    at most `Λ ^ 4`, in each direction. -/
def Flat (k : Pt) (Λ : ℝ) (F : Pt → E) : Prop :=
  0 ≤ Λ ∧ ∀ μ, ∑ y ∈ links k μ, ‖F (up y μ) - F y‖ ^ 4 ≤ Λ ^ 4

/-- The sites of a cube of side `m`, counted from its first corner. -/
def cube (m : ℕ) : Finset Pt := sites fun _ ↦ m

theorem mem_cube {m : ℕ} {s : Pt} : s ∈ cube m ↔ ∀ i, s i < m := mem_sites

theorem card_cube (m : ℕ) : #(cube m) = m ^ 4 := by
  unfold cube sites
  rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]

/-- **(2) `fwd`.** The site `a` steps ahead in the direction `μ`. -/
def fwd (y : Pt) (μ : Fin 4) (a : ℕ) : Pt := Function.update y μ (y μ + a)

theorem fwd_zero (y : Pt) (μ : Fin 4) : fwd y μ 0 = y := by
  unfold fwd
  rw [Nat.add_zero, Function.update_eq_self]

theorem fwd_self (y : Pt) (μ : Fin 4) (a : ℕ) : fwd y μ a μ = y μ + a := by
  unfold fwd
  rw [Function.update_self]

theorem fwd_of_ne {i μ : Fin 4} (h : i ≠ μ) (y : Pt) (a : ℕ) : fwd y μ a i = y i := by
  unfold fwd
  rw [Function.update_of_ne h]

theorem fwd_succ (y : Pt) (μ : Fin 4) (a : ℕ) : fwd y μ (a + 1) = up (fwd y μ a) μ := by
  funext i
  by_cases h : i = μ
  · rw [h, up_self, fwd_self, fwd_self, Nat.add_assoc]
  · rw [up_of_ne _ h, fwd_of_ne h, fwd_of_ne h]

theorem fwd_add (y s : Pt) (μ : Fin 4) (a : ℕ) : fwd y μ a + s = fwd (y + s) μ a := by
  funext i
  by_cases h : i = μ
  · rw [h, Pi.add_apply, fwd_self, fwd_self, Pi.add_apply]
    omega
  · rw [Pi.add_apply, fwd_of_ne h, fwd_of_ne h, Pi.add_apply]

/-- **(2) `sum_line_four_le`.** LINES OF `a` LINKS FROM THE SITES OF A CUBE: the fourth powers of
    their sums. Every link is used at most `a` times. -/
theorem sum_line_four_le {g : Pt → ℝ} (g0 : ∀ y, 0 ≤ g y) {m a : ℕ} {μ : Fin 4}
    (hΛ : ∑ y ∈ links k μ, g y ^ 4 ≤ Λ ^ 4) (hp : ∀ i, p i + m ≤ k i) (hμ : p μ + a + m ≤ k μ) :
    ∑ s ∈ cube m, (∑ i ∈ range a, g (fwd (p + s) μ i)) ^ 4 ≤ (a * Λ) ^ 4 := by
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h1 : ∀ s ∈ cube m, (∑ i ∈ range a, g (fwd (p + s) μ i)) ^ 4 ≤
      (a : ℝ) ^ 3 * ∑ i ∈ range a, g (fwd (p + s) μ i) ^ 4 := fun s _ ↦ by
    have h2 : (∑ i ∈ range a, g (fwd (p + s) μ i)) ^ (3 + 1) ≤
        (#(range a) : ℝ) ^ 3 * ∑ i ∈ range a, g (fwd (p + s) μ i) ^ (3 + 1) :=
      pow_sum_le_card_mul_sum_pow (fun i _ ↦ g0 _) 3
    rw [card_range] at h2
    exact h2
  have h6 : ∀ i ∈ range a, ∑ s ∈ cube m, g (fwd (p + s) μ i) ^ 4 ≤ Λ ^ 4 := fun i hi ↦ by
    have h7 : ∑ s ∈ cube m, g (fwd (p + s) μ i) ^ 4 =
        ∑ y ∈ (cube m).image fun s ↦ fwd (p + s) μ i, g y ^ 4 := by
      have h9 : Set.InjOn (fun s : Pt ↦ fwd (p + s) μ i) (cube m : Set Pt) := by
        intro s _ s' _ h
        funext j
        have h8 : fwd (p + s) μ i j = fwd (p + s') μ i j := congrFun h j
        by_cases hj : j = μ
        · rw [hj] at h8 ⊢
          rw [fwd_self, fwd_self, Pi.add_apply, Pi.add_apply] at h8
          omega
        · rw [fwd_of_ne hj, fwd_of_ne hj, Pi.add_apply, Pi.add_apply] at h8
          omega
      exact (sum_image (f := fun y ↦ g y ^ 4) h9).symm
    rw [h7]
    refine le_trans ?_ hΛ
    refine sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun y _ _ ↦ pow_nonneg (g0 y) 4
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
    have hs' := mem_cube.1 hs
    have hi' := mem_range.1 hi
    refine mem_links.2 ⟨mem_sites.2 fun j ↦ ?_, ?_⟩
    · by_cases hj : j = μ
      · rw [hj, fwd_self, Pi.add_apply]
        have h10 := hs' μ
        omega
      · rw [fwd_of_ne hj, Pi.add_apply]
        have h10 := hs' j
        have h11 := hp j
        omega
    · rw [fwd_self, Pi.add_apply]
      have h10 := hs' μ
      omega
  have h12 : ∑ s ∈ cube m, ∑ i ∈ range a, g (fwd (p + s) μ i) ^ 4 ≤ a * Λ ^ 4 := by
    rw [sum_comm]
    refine (sum_le_sum h6).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have h13 := (sum_le_sum h1).trans (le_of_eq (mul_sum _ _ _).symm)
  refine (h13.trans (mul_le_mul_of_nonneg_left h12 (pow_nonneg a0 3))).trans (le_of_eq ?_)
  ring

/-- **(2) `sum_line_le`.** The sum of the lines of `a` links from the sites of a cube. -/
theorem sum_line_le {g : Pt → ℝ} (g0 : ∀ y, 0 ≤ g y) (Λ0 : 0 ≤ Λ) {m a : ℕ} {μ : Fin 4}
    (hΛ : ∑ y ∈ links k μ, g y ^ 4 ≤ Λ ^ 4) (hp : ∀ i, p i + m ≤ k i) (hμ : p μ + a + m ≤ k μ) :
    ∑ s ∈ cube m, ∑ i ∈ range a, g (fwd (p + s) μ i) ≤ (m : ℝ) ^ 3 * (a * Λ) := by
  have h1 := sum_line_four_le g0 hΛ hp hμ
  have G0 : ∀ s ∈ cube m, 0 ≤ ∑ i ∈ range a, g (fwd (p + s) μ i) := fun s _ ↦
    sum_nonneg fun i _ ↦ g0 _
  have h2 : (∑ s ∈ cube m, ∑ i ∈ range a, g (fwd (p + s) μ i)) ^ (3 + 1) ≤
      (#(cube m) : ℝ) ^ 3 * ∑ s ∈ cube m, (∑ i ∈ range a, g (fwd (p + s) μ i)) ^ (3 + 1) :=
    pow_sum_le_card_mul_sum_pow G0 3
  rw [card_cube, Nat.cast_pow] at h2
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg (pow_nonneg m0 4) 3))
  have h4 : ((m : ℝ) ^ 4) ^ 3 * (a * Λ) ^ 4 = ((m : ℝ) ^ 3 * (a * Λ)) ^ (3 + 1) := by ring
  rw [h4] at h3
  exact (pow_le_pow_iff_left₀ (sum_nonneg G0)
    (mul_nonneg (pow_nonneg m0 3) (mul_nonneg a0 Λ0)) (by norm_num)).1 h3

/-- **(2) `sum_line_sq_le`.** The squares of the lines of `a` links from the sites of a cube. -/
theorem sum_line_sq_le {g : Pt → ℝ} (g0 : ∀ y, 0 ≤ g y) {m a : ℕ} {μ : Fin 4}
    (hΛ : ∑ y ∈ links k μ, g y ^ 4 ≤ Λ ^ 4) (hp : ∀ i, p i + m ≤ k i) (hμ : p μ + a + m ≤ k μ) :
    ∑ s ∈ cube m, (∑ i ∈ range a, g (fwd (p + s) μ i)) ^ 2 ≤ (m : ℝ) ^ 2 * (a * Λ) ^ 2 := by
  have h1 := sum_line_four_le g0 hΛ hp hμ
  have h2 : (∑ s ∈ cube m, (∑ i ∈ range a, g (fwd (p + s) μ i)) ^ 2) ^ 2 ≤
      #(cube m) * ∑ s ∈ cube m, ((∑ i ∈ range a, g (fwd (p + s) μ i)) ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have e : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x ↦ by ring
  simp only [e] at h2
  rw [card_cube, Nat.cast_pow] at h2
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg m0 4))
  have h4 : (m : ℝ) ^ 4 * (a * Λ) ^ 4 = ((m : ℝ) ^ 2 * (a * Λ) ^ 2) ^ 2 := by ring
  rw [h4] at h3
  exact le_of_sq_le_sq h3 (mul_nonneg (pow_nonneg m0 2) (sq_nonneg _))

omit [NormedSpace ℝ E] in
/-- **(2) `sum_shift_le`.** A cube against its translate along one axis. -/
theorem sum_shift_le (hF : Flat k Λ F) {m a : ℕ} {μ : Fin 4} (hp : ∀ i, p i + m ≤ k i)
    (hμ : p μ + a + m ≤ k μ) :
    ‖∑ s ∈ cube m, (F (fwd (p + s) μ a) - F (p + s))‖ ≤ (m : ℝ) ^ 3 * (a * Λ) := by
  obtain ⟨g, hg⟩ : ∃ g : Pt → ℝ, ∀ y, g y = ‖F (up y μ) - F y‖ := ⟨_, fun _ ↦ rfl⟩
  have g0 : ∀ y, 0 ≤ g y := fun y ↦ by rw [hg]; exact norm_nonneg _
  have hΛ : ∑ y ∈ links k μ, g y ^ 4 ≤ Λ ^ 4 := by
    simp only [hg]
    exact hF.2 μ
  have h1 : ∀ s ∈ cube m, ‖F (fwd (p + s) μ a) - F (p + s)‖ ≤
      ∑ i ∈ range a, g (fwd (p + s) μ i) := fun s _ ↦ by
    have h2 : ∑ i ∈ range a, (F (fwd (p + s) μ (i + 1)) - F (fwd (p + s) μ i)) =
        F (fwd (p + s) μ a) - F (fwd (p + s) μ 0) :=
      sum_range_sub (fun i ↦ F (fwd (p + s) μ i)) a
    rw [fwd_zero] at h2
    rw [← h2]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
    rw [hg, fwd_succ]
  exact ((norm_sum_le _ _).trans (sum_le_sum h1)).trans (sum_line_le g0 hF.1 hΛ hp hμ)

/-- **(2) `avg`.** The mean of `F` over the cube of side `m` with the first corner `p`. -/
def avg (m : ℕ) (F : Pt → E) (p : Pt) : E := ((m : ℝ) ^ 4)⁻¹ • ∑ s ∈ cube m, F (p + s)

/-- The mean over a cube moves little when the cube is moved along one axis by at most its side. -/
theorem norm_avg_fwd_sub_le (hF : Flat k Λ F) {m a : ℕ} (hm : 0 < m) (ha : a ≤ m) {μ : Fin 4}
    (hp : ∀ i, p i + m ≤ k i) (hμ : p μ + a + m ≤ k μ) :
    ‖avg m F (fwd p μ a) - avg m F p‖ ≤ Λ := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : avg m F (fwd p μ a) - avg m F p =
      ((m : ℝ) ^ 4)⁻¹ • ∑ s ∈ cube m, (F (fwd (p + s) μ a) - F (p + s)) := by
    unfold avg
    rw [sum_sub_distrib, smul_sub]
    simp only [fwd_add]
  have h2 : (m : ℝ) ^ 3 * (a * Λ) ≤ (m : ℝ) ^ 4 * Λ := by
    have h3 : (a : ℝ) ≤ m := Nat.cast_le.2 ha
    calc (m : ℝ) ^ 3 * (a * Λ) ≤ (m : ℝ) ^ 3 * (m * Λ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hF.1) (pow_nonneg m0.le 3)
      _ = (m : ℝ) ^ 4 * Λ := by ring
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg (pow_nonneg m0.le 4),
    inv_mul_le_iff₀ (pow_pos m0 4)]
  exact (sum_shift_le hF hp hμ).trans h2

/-- The site with the first `j` coordinates of `q` and the others of `p`. -/
def mixed (p q : Pt) (j : ℕ) : Pt := fun i ↦ if (i : ℕ) < j then q i else p i

theorem mixed_succ (p q : Pt) (hpq : ∀ i, p i ≤ q i) (μ : Fin 4) :
    mixed p q (μ + 1) = fwd (mixed p q μ) μ (q μ - p μ) := by
  funext i
  by_cases h : i = μ
  · rw [h, fwd_self]
    unfold mixed
    have h1 := hpq μ
    simp only [lt_add_iff_pos_right, zero_lt_one, lt_self_iff_false, ↓reduceIte]
    omega
  · rw [fwd_of_ne h]
    unfold mixed
    have h1 : (i : ℕ) ≠ μ := fun e ↦ h (Fin.ext e)
    by_cases h2 : (i : ℕ) < μ
    · have h3 : (i : ℕ) < μ + 1 := by omega
      simp only [h2, h3, ↓reduceIte]
    · have h3 : ¬ (i : ℕ) < μ + 1 := by omega
      simp only [h2, h3, ↓reduceIte]

/-- **(2) `norm_avg_sub_le`.** Two cubes of one side, the second one ahead by at most the side along
    every axis. -/
theorem norm_avg_sub_le (hF : Flat k Λ F) {m : ℕ} (hm : 0 < m) (hpq : ∀ i, p i ≤ q i)
    (hq : ∀ i, q i ≤ p i + m) (hk : ∀ i, q i + m ≤ k i) :
    ‖avg m F q - avg m F p‖ ≤ 4 * Λ := by
  have h1 : ∀ μ : Fin 4, ‖avg m F (mixed p q (μ + 1)) - avg m F (mixed p q μ)‖ ≤ Λ := fun μ ↦ by
    rw [mixed_succ p q hpq μ]
    have b : ∀ i, mixed p q μ i ≤ q i := fun i ↦ by
      unfold mixed
      split_ifs
      · exact le_rfl
      · exact hpq i
    refine norm_avg_fwd_sub_le hF hm ?_ (fun i ↦ ?_) ?_
    · have h2 := hq μ
      omega
    · have h2 := b i
      have h3 := hk i
      omega
    · have h2 : mixed p q μ μ = p μ := by
        unfold mixed
        simp only [lt_self_iff_false, ↓reduceIte]
      have h3 := hpq μ
      have h4 := hk μ
      omega
  have e0 : mixed p q 0 = p := by
    funext i
    unfold mixed
    simp only [not_lt_zero, ↓reduceIte]
  have e4 : mixed p q 4 = q := by
    funext i
    unfold mixed
    simp only [i.isLt, ↓reduceIte]
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have a3 := h1 3
  have h5 : avg m F q - avg m F p =
      (avg m F (mixed p q 1) - avg m F (mixed p q 0)) +
        (avg m F (mixed p q 2) - avg m F (mixed p q 1)) +
          (avg m F (mixed p q 3) - avg m F (mixed p q 2)) +
            (avg m F (mixed p q 4) - avg m F (mixed p q 3)) := by
    rw [e0, e4]
    abel
  rw [h5]
  refine (norm_add_le _ _).trans ?_
  have b1 := norm_add_le ((avg m F (mixed p q 1) - avg m F (mixed p q 0)) +
    (avg m F (mixed p q 2) - avg m F (mixed p q 1)))
    (avg m F (mixed p q 3) - avg m F (mixed p q 2))
  have b2 := norm_add_le (avg m F (mixed p q 1) - avg m F (mixed p q 0))
    (avg m F (mixed p q 2) - avg m F (mixed p q 1))
  have c0 : ‖avg m F (mixed p q 1) - avg m F (mixed p q 0)‖ ≤ Λ := a0
  have c1 : ‖avg m F (mixed p q 2) - avg m F (mixed p q 1)‖ ≤ Λ := a1
  have c2 : ‖avg m F (mixed p q 3) - avg m F (mixed p q 2)‖ ≤ Λ := a2
  have c3 : ‖avg m F (mixed p q 4) - avg m F (mixed p q 3)‖ ≤ Λ := a3
  linarith

/-- The site at the place `s` of the cube `t` of side `m`. -/
def at_ (m : ℕ) (t s : Pt) : Pt := fun i ↦ m * t i + s i

omit [NormedSpace ℝ E] in
/-- A cube of side `2 m` as sixteen cubes of side `m`. -/
theorem sum_double {m : ℕ} (hm : 0 < m) (G : Pt → E) :
    ∑ s ∈ cube (2 * m), G s = ∑ t ∈ cube 2, ∑ s ∈ cube m, G (at_ m t s) := by
  rw [← sum_product (cube 2) (cube m) fun r ↦ G (at_ m r.1 r.2)]
  refine sum_nbij' (fun s ↦ (fun i ↦ s i / m, fun i ↦ s i % m)) (fun r ↦ at_ m r.1 r.2)
    (fun s hs ↦ ?_) (fun r hr ↦ ?_) (fun s _ ↦ ?_) (fun r hr ↦ ?_) fun s _ ↦ ?_
  · refine mem_product.2 ⟨mem_cube.2 fun i ↦ ?_, mem_cube.2 fun i ↦ Nat.mod_lt _ hm⟩
    exact (Nat.div_lt_iff_lt_mul hm).2 (mem_cube.1 hs i)
  · refine mem_cube.2 fun i ↦ ?_
    have h1 := mem_cube.1 (mem_product.1 hr).1 i
    have h2 := mem_cube.1 (mem_product.1 hr).2 i
    have h3 := Nat.mul_le_mul_left m (Nat.le_of_lt_succ h1)
    change m * r.1 i + r.2 i < 2 * m
    omega
  · funext i
    exact Nat.div_add_mod _ _
  · have h2 := mem_cube.1 (mem_product.1 hr).2
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · change (m * r.1 i + r.2 i) / m = r.1 i
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (h2 i), Nat.add_zero]
    · change (m * r.1 i + r.2 i) % m = r.2 i
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (h2 i)]
  · refine congrArg G (funext fun i ↦ ?_)
    exact (Nat.div_add_mod _ _).symm

/-- **(2) `norm_avg_double_sub_le`.** The mean over a cube of side `2 m` against the mean over one
    of its sixteen cubes. -/
theorem norm_avg_double_sub_le (hF : Flat k Λ F) {m : ℕ} (hm : 0 < m)
    (hk : ∀ i, p i + 2 * m ≤ k i) {t : Pt} (ht : t ∈ cube 2) :
    ‖avg (2 * m) F p - avg m F (p + at_ m t 0)‖ ≤ 8 * Λ := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have e1 : avg (2 * m) F p = (16 : ℝ)⁻¹ • ∑ r ∈ cube 2, avg m F (p + at_ m r 0) := by
    unfold avg
    rw [sum_double hm, ← smul_sum, smul_smul]
    have h1 : (((2 * m : ℕ) : ℝ) ^ 4)⁻¹ = (16 : ℝ)⁻¹ * ((m : ℝ) ^ 4)⁻¹ := by
      rw [← mul_inv]
      congr 1
      push_cast
      ring
    rw [h1]
    refine congrArg (fun x : E ↦ ((16 : ℝ)⁻¹ * ((m : ℝ) ^ 4)⁻¹) • x) (sum_congr rfl fun r _ ↦
      sum_congr rfl fun s _ ↦ congrArg F (funext fun i ↦ ?_))
    change p i + (m * r i + s i) = p i + (m * r i + 0) + s i
    omega
  have hb : ∀ r ∈ cube 2, ‖avg m F (p + at_ m r 0) - avg m F p‖ ≤ 4 * Λ := fun r hr ↦ by
    have h1 : ∀ i, m * r i ≤ m := fun i ↦ by
      have h2 := Nat.mul_le_mul_left m (Nat.le_of_lt_succ (mem_cube.1 hr i))
      omega
    refine norm_avg_sub_le hF hm (fun i ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_
    · exact Nat.le_add_right _ _
    · change p i + (m * r i + 0) ≤ p i + m
      have h2 := h1 i
      omega
    · change p i + (m * r i + 0) + m ≤ k i
      have h2 := h1 i
      have h3 := hk i
      omega
  have h2 : avg (2 * m) F p - avg m F (p + at_ m t 0) = (16 : ℝ)⁻¹ • ∑ r ∈ cube 2,
      (avg m F (p + at_ m r 0) - avg m F (p + at_ m t 0)) := by
    rw [sum_sub_distrib, sum_const, card_cube, smul_sub, e1]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),
    inv_mul_le_iff₀ (by norm_num)]
  have h3 : ∀ r ∈ cube 2, ‖avg m F (p + at_ m r 0) - avg m F (p + at_ m t 0)‖ ≤ 8 * Λ :=
    fun r hr ↦ by
      have h4 := norm_sub_le_norm_sub_add_norm_sub (avg m F (p + at_ m r 0)) (avg m F p)
        (avg m F (p + at_ m t 0))
      have h5 := hb r hr
      have h6 := hb t ht
      rw [norm_sub_rev] at h6
      linarith
  refine (norm_sum_le _ _).trans ((sum_le_sum h3).trans (le_of_eq ?_))
  rw [sum_const, card_cube, nsmul_eq_mul]
  norm_num

/-- **(2) `norm_sub_avg_le`.** THE CLIMB THROUGH THE SCALES: the value at a site of a cube of side
    `2 ^ j` against the mean over the cube. Every doubling of the side costs `8 Λ`. -/
theorem norm_sub_avg_le (hF : Flat k Λ F) (j : ℕ) :
    ∀ p : Pt, (∀ i, p i + 2 ^ j ≤ k i) → ∀ s ∈ cube (2 ^ j),
      ‖F (p + s) - avg (2 ^ j) F p‖ ≤ 8 * j * Λ := by
  induction j with
  | zero =>
    intro p _ s hs
    have h1 : cube (2 ^ 0) = {0} := by
      ext t
      rw [mem_cube, mem_singleton, pow_zero]
      constructor
      · intro h
        funext i
        exact Nat.lt_one_iff.1 (h i)
      · intro h i
        rw [h]
        exact Nat.lt_one_iff.2 rfl
    have h2 : s = 0 := by
      rw [h1] at hs
      exact mem_singleton.1 hs
    have h3 : avg (2 ^ 0) F p = F p := by
      unfold avg
      rw [h1, sum_singleton, add_zero, pow_zero, Nat.cast_one, one_pow, inv_one, one_smul]
    rw [h2, h3, add_zero, sub_self, norm_zero, Nat.cast_zero, mul_zero, zero_mul]
  | succ j ih =>
    intro p hp s hs
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ j := ⟨_, rfl⟩
    have m0 : 0 < m := by
      rw [hm]
      exact pow_pos two_pos j
    have e : 2 ^ (j + 1) = 2 * m := by rw [hm, pow_succ, Nat.mul_comm]
    rw [e] at hp hs ⊢
    rw [← hm] at ih
    obtain ⟨t, ht⟩ : ∃ t : Pt, t = fun i ↦ s i / m := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : Pt, r = fun i ↦ s i % m := ⟨_, rfl⟩
    have ht2 : t ∈ cube 2 := by
      rw [ht]
      exact mem_cube.2 fun i ↦ (Nat.div_lt_iff_lt_mul m0).2 (mem_cube.1 hs i)
    have hr2 : r ∈ cube m := by
      rw [hr]
      exact mem_cube.2 fun i ↦ Nat.mod_lt _ m0
    have h1 : p + s = p + at_ m t 0 + r := by
      funext i
      rw [ht, hr]
      change p i + s i = p i + (m * (s i / m) + 0) + s i % m
      have h2 := Nat.div_add_mod (s i) m
      omega
    have h2 := ih (p + at_ m t 0) (fun i ↦ by
      change p i + (m * t i + 0) + m ≤ k i
      have h3 := Nat.mul_le_mul_left m (Nat.le_of_lt_succ (mem_cube.1 ht2 i))
      have h4 := hp i
      omega) r hr2
    have h3 := norm_avg_double_sub_le hF m0 hp ht2
    rw [norm_sub_rev] at h3
    rw [h1]
    have h4 := norm_sub_le_norm_sub_add_norm_sub (F (p + at_ m t 0 + r)) (avg m F (p + at_ m t 0))
      (avg (2 * m) F p)
    push_cast
    linarith

/-- **(2) `exists_const_norm_sub_le`.** A FUNCTION ON A BOX WHOSE SIDES ARE ONE, TWO OR THREE TIMES
    `2 ^ J` differs from one constant by at most `8 (J + 1) Λ`. -/
theorem exists_const_norm_sub_le (hF : Flat k Λ F) (J : ℕ) (hc : ∀ i, 2 ^ J ∣ k i)
    (h3 : ∀ i, k i ≤ 3 * 2 ^ J) :
    ∃ c : E, ∀ z ∈ sites k, ‖F z - c‖ ≤ 8 * (J + 1) * Λ := by
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ J := ⟨_, rfl⟩
  have m0 : 0 < m := by
    rw [hm]
    exact pow_pos two_pos J
  refine ⟨avg m F 0, fun z hz ↦ ?_⟩
  have hz' := mem_sites.1 hz
  obtain ⟨q, hq⟩ : ∃ q : Pt, ∀ i, q i = m * (z i / m) := ⟨fun i ↦ m * (z i / m), fun _ ↦ rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : Pt, ∀ i, o i = min (q i) m := ⟨fun i ↦ min (q i) m, fun _ ↦ rfl⟩
  have hqk : ∀ i, q i + m ≤ k i := fun i ↦ by
    obtain ⟨c, hc'⟩ := hc i
    rw [← hm] at hc'
    have h4 : z i / m < c := (Nat.div_lt_iff_lt_mul m0).2 (by
      rw [Nat.mul_comm, ← hc']
      exact hz' i)
    have h5 := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h4)
    rw [hq, hc']
    rw [Nat.mul_succ] at h5
    exact h5
  have hq2 : ∀ i, q i ≤ 2 * m := fun i ↦ by
    have h4 := hqk i
    have h5 := h3 i
    rw [← hm] at h5
    omega
  have a1 : ‖avg m F o - avg m F 0‖ ≤ 4 * Λ :=
    norm_avg_sub_le hF m0 (fun i ↦ Nat.zero_le _) (fun i ↦ by
      rw [ho]
      change min (q i) m ≤ 0 + m
      omega) fun i ↦ by
        rw [ho]
        have h4 := hqk i
        omega
  have a2 : ‖avg m F q - avg m F o‖ ≤ 4 * Λ :=
    norm_avg_sub_le hF m0 (fun i ↦ by
      rw [ho]
      omega) (fun i ↦ by
      rw [ho]
      have h4 := hq2 i
      omega) hqk
  have a3 := norm_sub_avg_le hF J q (fun i ↦ by
    rw [← hm]
    exact hqk i) (fun i ↦ z i % m) (mem_cube.2 fun i ↦ by
    rw [← hm]
    exact Nat.mod_lt _ m0)
  have e : (q + fun i ↦ z i % m) = z := by
    funext i
    change q i + z i % m = z i
    rw [hq]
    exact Nat.div_add_mod _ _
  rw [e, ← hm] at a3
  have b1 := norm_sub_le_norm_sub_add_norm_sub (F z) (avg m F q) (avg m F 0)
  have b2 := norm_sub_le_norm_sub_add_norm_sub (avg m F q) (avg m F o) (avg m F 0)
  linarith

end Largest

/-! ## Section 3. The transitions between two cubes -/

section Transition

variable {k : Pt} {u v u' v' : LinkField} {ω ω' : Pt → ℍ}

/-- Four numbers and their fourth powers. -/
theorem sum_pow_four_le {a b c d : ℝ} :
    (a + b + c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  have h1 : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  have h2 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 ≤ 4 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 - c ^ 2), sq_nonneg (a ^ 2 - d ^ 2),
      sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (b ^ 2 - d ^ 2), sq_nonneg (c ^ 2 - d ^ 2)]
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  calc (a + b + c + d) ^ 4 = ((a + b + c + d) ^ 2) ^ 2 := by ring
    _ ≤ (4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) ^ 2 := h3
    _ = 16 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by ring
    _ ≤ 16 * (4 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by ring

/-- **(3) `norm_step_transition_le`.** The difference of two transitions along one link. -/
theorem norm_step_transition_le {a b a' b' w w' : ℍ} (hb : ‖b‖ = 1) (ha' : ‖a'‖ = 1)
    (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) :
    ‖star a * w * a' - star b * w' * b' - (w - w')‖ ≤
      ‖a - b‖ + ‖a' - b'‖ + ‖w - w'‖ * ‖b - 1‖ + ‖w - w'‖ * ‖a' - 1‖ := by
  have h1 : star a * w * a' - star b * w' * b' - (w - w') =
      star (a - b) * w * a' + star b * w' * (a' - b') + star (b - 1) * (w - w') * a' +
        (w - w') * (a' - 1) := by
    simp only [star_sub, star_one]
    noncomm_ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)))
      (le_of_eq ?_))) (le_of_eq ?_))
  · rw [norm_mul, norm_mul, norm_star, hw, ha', mul_one, mul_one]
  · rw [norm_mul, norm_mul, norm_star, hb, hw', one_mul, one_mul]
  · rw [norm_mul, norm_mul, norm_star, ha', mul_one, mul_comm]
  · rw [norm_mul]

/-- The fourth powers of the difference of two fields in one direction. -/
theorem sum_links_pow_le (k : Pt) (u v : LinkField) (μ : Fin 4) :
    ∑ y ∈ links k μ, ‖u μ y - v μ y‖ ^ 4 ≤ √(diffSize k u v) ^ 4 := by
  have h0 : 0 ≤ ∑ y ∈ links k μ, ‖u μ y - v μ y‖ ^ 4 :=
    sum_nonneg fun y _ ↦ pow_nonneg (norm_nonneg _) 4
  have h1 : √(∑ y ∈ links k μ, ‖u μ y - v μ y‖ ^ 4) ≤ diffSize k u v :=
    single_le_sum (f := fun μ ↦ √(∑ y ∈ links k μ, ‖u μ y - v μ y‖ ^ 4))
      (fun _ _ ↦ Real.sqrt_nonneg _) (mem_univ μ)
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt h0] at h2
  have e : √(diffSize k u v) ^ 4 = diffSize k u v ^ 2 := by
    calc √(diffSize k u v) ^ 4 = (√(diffSize k u v) ^ 2) ^ 2 := by ring
      _ = diffSize k u v ^ 2 := by rw [Real.sq_sqrt (diffSize_nonneg k u v)]
  rw [e]
  exact h2

/-- The fourth powers of one field less one in one direction. -/
theorem sum_links_sub_one_pow_le (k : Pt) (u : LinkField) (μ : Fin 4) :
    ∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 4 ≤ √(size k u) ^ 4 :=
  sum_links_pow_le k u (fun _ _ ↦ (1 : ℍ)) μ

/-- Four numbers that are not negative: the fourth powers add up to at most that of the sum. -/
theorem sum_four_pow_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) ≤ (3 * (a + b + c + d)) ^ 4 := by
  have h1 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ (a + b + c + d) ^ 2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd, mul_nonneg hb hc,
      mul_nonneg hb hd, mul_nonneg hc hd]
  have a2 := sq_nonneg a
  have b2 := sq_nonneg b
  have c2 := sq_nonneg c
  have d2 := sq_nonneg d
  have h2 : a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 ≤ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
    nlinarith [mul_nonneg a2 b2, mul_nonneg a2 c2, mul_nonneg a2 d2, mul_nonneg b2 c2,
      mul_nonneg b2 d2, mul_nonneg c2 d2]
  have h3 := h2.trans (pow_le_pow_left₀ (by linarith) h1 2)
  have h4 : 0 ≤ ((a + b + c + d) ^ 2) ^ 2 := sq_nonneg _
  calc 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) ≤ 81 * ((a + b + c + d) ^ 2) ^ 2 := by linarith
    _ = (3 * (a + b + c + d)) ^ 4 := by ring

/-- **(3) `flat_transition`.** The increments of the difference of two transitions, in the fourth
    powers. `M` is a bound of the difference itself. -/
theorem flat_transition (hv : UnitLinks v) (hu' : UnitLinks u') (hω : UnitFrame ω)
    (hω' : UnitFrame ω')
    (e : ∀ μ, ∀ y ∈ links k μ, ω (up y μ) = star (u μ y) * ω y * u' μ y)
    (e' : ∀ μ, ∀ y ∈ links k μ, ω' (up y μ) = star (v μ y) * ω' y * v' μ y) {M : ℝ} (M0 : 0 ≤ M)
    (hM : ∀ y ∈ sites k, ‖ω y - ω' y‖ ≤ M) :
    Flat k (3 * (√(diffSize k u v) + √(diffSize k u' v') + M * √(size k v) + M * √(size k u')))
      fun y ↦ ω y - ω' y := by
  obtain ⟨b₁, h₁⟩ : ∃ b, b = √(diffSize k u v) := ⟨_, rfl⟩
  obtain ⟨b₂, h₂⟩ : ∃ b, b = √(diffSize k u' v') := ⟨_, rfl⟩
  obtain ⟨b₃, h₃⟩ : ∃ b, b = √(size k v) := ⟨_, rfl⟩
  obtain ⟨b₄, h₄⟩ : ∃ b, b = √(size k u') := ⟨_, rfl⟩
  have p₁ : 0 ≤ b₁ := by rw [h₁]; exact Real.sqrt_nonneg _
  have p₂ : 0 ≤ b₂ := by rw [h₂]; exact Real.sqrt_nonneg _
  have p₃ : 0 ≤ b₃ := by rw [h₃]; exact Real.sqrt_nonneg _
  have p₄ : 0 ≤ b₄ := by rw [h₄]; exact Real.sqrt_nonneg _
  rw [← h₁, ← h₂, ← h₃, ← h₄]
  have q₃ := mul_nonneg M0 p₃
  have q₄ := mul_nonneg M0 p₄
  refine ⟨mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg p₁ p₂) q₃) q₄),
    fun μ ↦ ?_⟩
  have h : ∀ y ∈ links k μ, ‖ω (up y μ) - ω' (up y μ) - (ω y - ω' y)‖ ^ 4 ≤
      64 * (‖u μ y - v μ y‖ ^ 4 + ‖u' μ y - v' μ y‖ ^ 4 + M ^ 4 * ‖v μ y - 1‖ ^ 4 +
        M ^ 4 * ‖u' μ y - 1‖ ^ 4) := fun y hy ↦ by
    rw [e μ y hy, e' μ y hy, ← mul_pow, ← mul_pow]
    have hy' := hM y (mem_links.1 hy).1
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_step_transition_le (hv μ y) (hu' μ y) (hω y)
      (hω' y)).trans ?_) 4).trans sum_pow_four_le
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy' (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hy' (norm_nonneg _))
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  refine le_trans ?_ (sum_four_pow_le p₁ p₂ q₃ q₄)
  have s₁ := sum_links_pow_le k u v μ
  have s₂ := sum_links_pow_le k u' v' μ
  have s₃ := mul_le_mul_of_nonneg_left (sum_links_sub_one_pow_le k v μ) (pow_nonneg M0 4)
  have s₄ := mul_le_mul_of_nonneg_left (sum_links_sub_one_pow_le k u' μ) (pow_nonneg M0 4)
  rw [← h₁] at s₁
  rw [← h₂] at s₂
  rw [← h₃, ← mul_pow] at s₃
  rw [← h₄, ← mul_pow] at s₄
  linarith

/-- **(3) `norm_transition_le`.** THE LARGEST DIFFERENCE OF THE TRANSITIONS of two pairs between two
    cubes, by their mean difference over any set of sites and by the differences of the fields in
    the two cubes. The factor `J + 1` is the number of the scales. -/
theorem norm_transition_le (J : ℕ) (hc : ∀ i, 2 ^ J ∣ k i) (h3 : ∀ i, k i ≤ 3 * 2 ^ J)
    (hv : UnitLinks v) (hu' : UnitLinks u') (hω : UnitFrame ω)
    (hω' : UnitFrame ω') (e : ∀ μ, ∀ y ∈ links k μ, ω (up y μ) = star (u μ y) * ω y * u' μ y)
    (e' : ∀ μ, ∀ y ∈ links k μ, ω' (up y μ) = star (v μ y) * ω' y * v' μ y) {S : ℝ}
    (S₁ : √(size k v) ≤ S) (S₂ : √(size k u') ≤ S) (hS : 192 * (J + 1) * S ≤ 1) {A : Finset Pt}
    (hA : A.Nonempty) (hAk : A ⊆ sites k) {z : Pt} (hz : z ∈ sites k) :
    ‖ω z - ω' z‖ ≤ 2 * ‖(#A : ℝ)⁻¹ • ∑ y ∈ A, (ω y - ω' y)‖ +
      96 * (J + 1) * (√(diffSize k u v) + √(diffSize k u' v')) := by
  obtain ⟨z₀, hz₀, hmax⟩ := exists_max_image (sites k) (fun y ↦ ‖ω y - ω' y‖) ⟨z, hz⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ‖ω z₀ - ω' z₀‖ := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact norm_nonneg _
  have hF := flat_transition hv hu' hω hω' e e' M0 fun y hy ↦ by
    rw [hM]
    exact hmax y hy
  obtain ⟨c, hc'⟩ := exists_const_norm_sub_le hF J hc h3
  obtain ⟨b, hb⟩ : ∃ b, b = √(diffSize k u v) + √(diffSize k u' v') := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 3 * (√(diffSize k u v) + √(diffSize k u' v') + M * √(size k v) +
      M * √(size k u')) := ⟨_, rfl⟩
  rw [← hΛ] at hc'
  have J0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hΛ2 : Λ ≤ 3 * b + 6 * (M * S) := by
    have t1 := mul_le_mul_of_nonneg_left S₁ M0
    have t2 := mul_le_mul_of_nonneg_left S₂ M0
    rw [hΛ, hb]
    linarith
  have n0 : (0 : ℝ) < #A := Nat.cast_pos.2 (card_pos.2 hA)
  have hmean : ‖(#A : ℝ)⁻¹ • ∑ y ∈ A, (ω y - ω' y) - c‖ ≤ 8 * (J + 1) * Λ := by
    have h4 : (#A : ℝ)⁻¹ • ∑ y ∈ A, (ω y - ω' y) - c =
        (#A : ℝ)⁻¹ • ∑ y ∈ A, (ω y - ω' y - c) := by
      rw [sum_sub_distrib (fun y ↦ ω y - ω' y) fun _ ↦ c, sum_const, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ n0.ne', one_smul]
    rw [h4, norm_smul, norm_inv, Real.norm_of_nonneg n0.le, inv_mul_le_iff₀ n0]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun y hy ↦ hc' y (hAk hy)).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul]
  have h5 : ‖ω z₀ - ω' z₀ - c‖ ≤ 8 * (J + 1) * Λ := hc' z₀ hz₀
  have h6 : M ≤ ‖(#A : ℝ)⁻¹ • ∑ y ∈ A, (ω y - ω' y)‖ + 16 * (J + 1) * Λ := by
    have h7 := norm_sub_le_norm_sub_add_norm_sub (ω z₀ - ω' z₀) c
      ((#A : ℝ)⁻¹ • ∑ y ∈ A, (ω y - ω' y))
    have h8 := norm_sub_norm_le (ω z₀ - ω' z₀) ((#A : ℝ)⁻¹ • ∑ y ∈ A, (ω y - ω' y))
    rw [norm_sub_rev c] at h7
    rw [hM]
    linarith
  have h9 := mul_le_mul_of_nonneg_left hΛ2 (by linarith : (0 : ℝ) ≤ 16 * (J + 1))
  have h10 := mul_le_mul_of_nonneg_right hS M0
  have h11 : ‖ω z - ω' z‖ ≤ M := by
    rw [hM]
    exact hmax z hz
  rw [← hb]
  refine h11.trans ?_
  have h12 : 16 * ((J : ℝ) + 1) * (3 * b + 6 * (M * S)) =
      48 * (J + 1) * b + 1 / 2 * (192 * (J + 1) * S * M) := by ring
  rw [h12] at h9
  linarith

end Transition

end

end Aperanton.TwoFieldsOnOneBoxAndTheLargestDifferenceOfTheTransitionsBetweenTwoBoxes4D
