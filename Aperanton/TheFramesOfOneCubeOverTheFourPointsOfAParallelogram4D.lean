/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WordsOfUnitQuaternionsOverTheFourPointsOfAParallelogramToSecondOrder4D
import Aperanton.TheLeastFramesOfACubeAndTheirNormaliserChangeByAPowerOfTheSide4D
/-!
# The frames of one cube over the four points of a parallelogram

Namespace `Aperanton.TheFramesOfOneCubeOverTheFourPointsOfAParallelogram4D`.

## What it binds

The cube of one coarse site of a framed block step, read as a box in four dimensions with sides
between a number and twice this number. A link field `u` on the box has an energy in every frame
`χ`: the sum of the squares of the distances of the framed links `star (χ y) u χ (y + μ)` from one.
The excess of a frame is its energy less the least one. Four pairs of a field and a frame are given
round a reference `p`, `φ`: their links are `W j p` and their frames `Z j φ`, with letters `W j` and
`Z j` whose exponents run over the four points of parallelograms, `x 0 - x 1 - x 2 + x 3 = 0`. The
points `0` and `3` are two configurations, `1` and `2` those with exchanged parts.

## What it proves

1. `abs_cross_energy_le`: THE ENERGY OVER THE FOUR POINTS. The alternating sum of the energies is
   half the squared differences of the wide combination of the exponents less those of the thin one,
   for every scale `l`, up to `4 S` times their sizes and the third power of the exponents. Here
   `S ^ 2` is the size of the reference in its frame, by the fourth powers.
2. `siteFour_le_of_sum_zero`: a function on the box with the sum zero is below its increments in the
   fourth powers.
3. `exists_least_letters`: A LEAST FRAME NEAR A LEAST FRAME is that frame times the letters of
   imaginary quaternions with the sum zero over the box, of the size `768 K ^ 4 d`.
4. `cross_least_le`: THE LEAST ENERGIES OVER THE FOUR POINTS are at most half the squares of the
   flat difference of the wide links with any function that costs at most those links, up to
   `260000 S` times the squares of the wide links and those of the thin ones.
5. `one_cube`: THE EXCESS OF THE FRAMES OVER THE FOUR POINTS is at least half the squares of the
   flat difference of the wide combination less those with any other imaginary function in the place
   of the frames, up to a multiple of `S` times the size of the wide combination, twice the size of
   the thin one and the third power of the exponents.

## The proof

A framed link is a word of three letters (set 1222uy), and its second order holds half the square of
its difference and three commutators, of which two hold the difference; beside a value near one they
cost the fourth powers of the reference times those of the frames. The least energies are compared
by trial frames: at the middle points the least ones, at the other two those that make the wide
combination of the four a function of our choice. The thin combination of the four is then a part of
this function less a part of the difference of the two least frames. That difference has the sum
zero when it is read in the least frame of the reference, so its fourth powers are below its
increments, and the squares of its own thin differences, which stand in the bound with the good
sign, pay for them.

## The row

In the inequality between four values of the effective weight of a level the frames of every coarse
site carry the sharpness `m` times this excess. With parts of the shape `1 / (1 + exp (- 2 ψ))` and
the scale `l = exp ψ` at the site the wide combination is twice the fluctuation times the root of
the product of the two parts, and the thin one is small by the slope of `ψ`.

## The constants at the values the hypotheses force

`S` is a power of the closeness of a clean pair, below `1 / 130000` for a large coupling, and the
exponents are at most `b = κ ^ (-1/2) L ^ C`. The third powers cost `64 K ^ 4 (c + 2)` times
`(7200 K ^ 4 (c + 2) b) ^ 3`, a power of the side times `κ ^ (-3/2)`, so the sharpness times this is
`κ ^ (-1/2)` times a power of the side.

## The controls

For four equal pairs all terms but the third power vanish. The forged claim leaves out that the sum
of the function over the box is zero: a constant has no increments and its fourth powers are
positive.

## The field it works towards

The inequality between four values of the effective weight of a level, and with it the exchange of
outsides at every level (roots 2982, 3002), which stands in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`linkSq`; `siteFour`; `linkSq_nonneg`; `siteFour_nonneg`; `sqrt_first_le`; `sqrt_second_le`;
`sqrt_dev_le_size`; `dev_le_of_size`; `two_sum_three_le`; `sum_dev_sq_mul_le`; `linkSq_le_two`;
`siteFour_le_two`; `rotDiff`; `flatDiff`; `rotSize`; `flatSize`; `flatSize_nonneg`;
`norm_rotate_sub_le`; `abs_linkSq_rot_sub_le`; `cross_rotate`; `wide_rotate`; `thin_rotate`;
`rotErr`; `abs_cross_link_le`; `sum_dev_mul_rotErr_le`; `sum_links_const_le`; `abs_cross_energy_le`;
`siteFour_le_of_sum_zero`; `exists_unit_mul_eq_norm`; `sum_im`; `exists_least_letters`;
`boxSum_le_of_least`; `trial`; `cross_trial`; `wide_trial`; `thin_trial`; `thin_numbers`;
`re_trial`; `norm_trial_le`; `incSum_le_of_flat`; `siteFour_thin_le`; `letter_mono`;
`arcOf_turn_mul`; `linkSq_wide_le`; `sq_norm_le_siteFour`; `trialSize`; `trial_numbers`;
`cross_least_le`; `cross_energy_ge`; `one_cube`.

## The domain of the statements

Boxes in four dimensions with sides between `n` and `2 n`, fields of unit quaternions, a reference
with the size `S ^ 2` in the fourth powers, in its frame and in a least frame, every scale `l`,
letters with a constant `c` of at least one.
-/

set_option autoImplicit false

namespace Aperanton.TheFramesOfOneCubeOverTheFourPointsOfAParallelogram4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LinkFieldsOnABox4D
open Aperanton.LeastFramesOnABox4D (LinkField UnitLinks UnitFrame LeastFrame turn size turn_turn
  star_mul_of_unit mul_star_of_unit unitLinks_turn unitFrame_mul sq_norm_sub_one_le_size)
open Aperanton.LeastFramesOnABox4D renaming linkSum → boxSum
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
  (boxSum_congr_frame)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D (cross)
open Aperanton.WordsOfUnitQuaternionsOverTheFourPointsOfAParallelogramToSecondOrder4D
open Aperanton.TheLeastFramesOfACubeAndTheirNormaliserChangeByAPowerOfTheSide4D (incSum
  incSum_nonneg sum_links_le_sites card_sites_le exists_const_of_least_frames leastFrame_const)

/-! ## Section 1. The norms of a field and of a frame on a box -/

section Norms

variable {k : Pt} {S : ℝ}

/-- The sum of the squares of a field over the links of a box. -/
def linkSq (k : Pt) (w : LinkField) : ℝ := ∑ μ, ∑ y ∈ links k μ, ‖w μ y‖ ^ 2

/-- The root of the sum of the fourth powers of a frame over the sites of a box. -/
def siteFour (k : Pt) (z : Pt → ℍ) : ℝ := √(∑ y ∈ sites k, ‖z y‖ ^ 4)

theorem linkSq_nonneg (k : Pt) (w : LinkField) : 0 ≤ linkSq k w :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem siteFour_nonneg (k : Pt) (z : Pt → ℍ) : 0 ≤ siteFour k z := Real.sqrt_nonneg _

theorem sqrt_first_le (k : Pt) (z : Pt → ℍ) (μ : Fin 4) :
    √(∑ y ∈ links k μ, ‖z y‖ ^ 4) ≤ siteFour k z :=
  Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
    pow_nonneg (norm_nonneg _) 4)

theorem sqrt_second_le (k : Pt) (z : Pt → ℍ) (μ : Fin 4) :
    √(∑ y ∈ links k μ, ‖z (up y μ)‖ ^ 4) ≤ siteFour k z := by
  refine Real.sqrt_le_sqrt ?_
  rw [sum_up k μ fun y ↦ ‖z y‖ ^ 4]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
    pow_nonneg (norm_nonneg _) 4

/-- The fourth powers of one direction are below the size of the field. -/
theorem sqrt_dev_le_size (k : Pt) (u : LinkField) (μ : Fin 4) :
    √(∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 4) ≤ size k u :=
  single_le_sum (f := fun μ ↦ √(∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 4))
    (fun _ _ ↦ Real.sqrt_nonneg _) (mem_univ μ)

/-- A field of small size is near the unit at every link. -/
theorem dev_le_of_size (S0 : 0 ≤ S) {u : LinkField} (hS : size k u ≤ S ^ 2) {μ : Fin 4} {y : Pt}
    (hy : y ∈ links k μ) : ‖u μ y - 1‖ ≤ S :=
  le_of_sq_le_sq ((sq_norm_sub_one_le_size hy).trans hS) S0

/-- Three factors, one of them small in the fourth powers. -/
theorem two_sum_three_le (S0 : 0 ≤ S) (s : Finset Pt) {a b c : Pt → ℝ}
    (ha : √(∑ y ∈ s, a y ^ 4) ≤ S ^ 2) :
    2 * ∑ y ∈ s, a y * b y * c y ≤ S * (√(∑ y ∈ s, b y ^ 4) + ∑ y ∈ s, c y ^ 2) := by
  have h1 := sum_three_le s a b c
  obtain ⟨X, hX⟩ : ∃ X, X = √(∑ y ∈ s, b y ^ 4) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ y ∈ s, c y ^ 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by
    rw [hX]
    exact Real.sqrt_nonneg _
  have Y0 : 0 ≤ Y := by
    rw [hY]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← hX, ← hY] at h1 ⊢
  have h2 : √(√(∑ y ∈ s, a y ^ 4) * X) ≤ S * √X := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ha X0)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq S0]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg Y)
  have h4 : 2 * (√X * √Y) ≤ X + Y := by
    have h5 := sq_nonneg (√X - √Y)
    have h6 := Real.sq_sqrt X0
    have h7 := Real.sq_sqrt Y0
    linarith only [h5, h6, h7]
  have h8 := mul_le_mul_of_nonneg_left h4 S0
  linarith only [h1, h3, h8]

/-- The squares of a field near the unit against the fourth powers of a frame. -/
theorem sum_dev_sq_mul_le {u : LinkField} (hS : size k u ≤ S ^ 2) (z : Pt → ℍ) :
    ∑ μ, ∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 2 * ‖z (up y μ)‖ ^ 2 ≤ S ^ 2 * siteFour k z := by
  have h1 : ∀ μ ∈ (univ : Finset (Fin 4)), ∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 2 * ‖z (up y μ)‖ ^ 2 ≤
      √(∑ y ∈ links k μ, ‖u μ y - 1‖ ^ 4) * siteFour k z := by
    intro μ _
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt (links k μ) (fun y ↦ ‖u μ y - 1‖ ^ 2)
      fun y ↦ ‖z (up y μ)‖ ^ 2
    have e1 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x ↦ by ring
    simp only [e1] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (sqrt_second_le k z μ) (Real.sqrt_nonneg _))
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hS (siteFour_nonneg k z)

/-- A field below the sum of two others, in the squares. -/
theorem linkSq_le_two {v w w' : LinkField}
    (h : ∀ μ, ∀ y ∈ links k μ, ‖v μ y‖ ≤ ‖w μ y‖ + ‖w' μ y‖) :
    linkSq k v ≤ 2 * linkSq k w + 2 * linkSq k w' := by
  unfold linkSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y hy ↦ ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h μ y hy) 2
  linarith only [h1, sq_nonneg (‖w μ y‖ - ‖w' μ y‖)]

/-- A frame below the sum of two others, in the fourth powers. -/
theorem siteFour_le_two {v z z' : Pt → ℍ} (h : ∀ y ∈ sites k, ‖v y‖ ≤ ‖z y‖ + ‖z' y‖) :
    siteFour k v ≤ 3 * (siteFour k z + siteFour k z') := by
  have h1 : ∑ y ∈ sites k, ‖v y‖ ^ 4 ≤
      8 * (∑ y ∈ sites k, ‖z y‖ ^ 4 + ∑ y ∈ sites k, ‖z' y‖ ^ 4) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun y hy ↦ ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h y hy) 4
    have h3 : (‖z y‖ + ‖z' y‖) ^ 4 ≤ 8 * (‖z y‖ ^ 4 + ‖z' y‖ ^ 4) := by
      have h4 := sq_nonneg (‖z y‖ - ‖z' y‖)
      have h5 : (‖z y‖ + ‖z' y‖) ^ 2 ≤ 2 * (‖z y‖ ^ 2 + ‖z' y‖ ^ 2) := by linarith only [h4]
      have h6 := pow_le_pow_left₀ (sq_nonneg _) h5 2
      have h7 := sq_nonneg (‖z y‖ ^ 2 - ‖z' y‖ ^ 2)
      linarith only [h6, h7]
    exact h2.trans h3
  unfold siteFour
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ y ∈ sites k, ‖z y‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ y ∈ sites k, ‖z' y‖ ^ 4 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    rw [hA]
    exact sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  have B0 : 0 ≤ B := by
    rw [hB]
    exact sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  rw [← hA, ← hB] at h1 ⊢
  refine Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans ?_⟩
  have h8 := Real.sq_sqrt A0
  have h9 := Real.sq_sqrt B0
  have h10 := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
  linarith only [h8, h9, h10, A0, B0]

end Norms

/-! ## Section 2. The difference of a frame along a link that rotates -/

section Rotation

variable {k : Pt} {S : ℝ} {p w : LinkField}

/-- **THE DIFFERENCE OF A FRAMED LINK** in its exponents: the link and the frame at its second site,
    brought back by the link `p` of the reference, less the frame at its first site. -/
def rotDiff (p w : LinkField) (z : Pt → ℍ) : LinkField :=
  fun μ y ↦ w μ y + p μ y * z (up y μ) * star (p μ y) - z y

/-- The same difference over the unit field. -/
def flatDiff (w : LinkField) (z : Pt → ℍ) : LinkField := fun μ y ↦ w μ y + z (up y μ) - z y

/-- **THE SIZE OF A FLUCTUATION OF A CUBE**: its links in the squares, its frames in the fourth
    powers and its differences in the squares. -/
def rotSize (k : Pt) (p w : LinkField) (z : Pt → ℍ) : ℝ :=
  linkSq k w + siteFour k z + linkSq k (rotDiff p w z)

/-- The same size over the unit field. -/
def flatSize (k : Pt) (w : LinkField) (z : Pt → ℍ) : ℝ :=
  linkSq k w + siteFour k z + linkSq k (flatDiff w z)

theorem flatSize_nonneg (k : Pt) (w : LinkField) (z : Pt → ℍ) : 0 ≤ flatSize k w z :=
  add_nonneg (add_nonneg (linkSq_nonneg k w) (siteFour_nonneg k z)) (linkSq_nonneg k _)

/-- A rotation near one moves a vector little. -/
theorem norm_rotate_sub_le {q : ℍ} (hq : ‖q‖ = 1) (x : ℍ) :
    ‖q * x * star q - x‖ ≤ 2 * (‖q - 1‖ * ‖x‖) := by
  have h1 : q * x * star q - x = ((q - 1) * x - x * (q - 1)) * star q := by
    have h2 : x * q * star q = x := by rw [mul_assoc, mul_star_of_unit hq, mul_one]
    calc q * x * star q - x = q * x * star q - x * q * star q := by rw [h2]
      _ = ((q - 1) * x - x * (q - 1)) * star q := by noncomm_ring
  have h3 := norm_sub_le ((q - 1) * x) (x * (q - 1))
  rw [norm_mul, norm_mul] at h3
  rw [h1, norm_mul, Quaternion.norm_star, hq, mul_one]
  linarith only [h3]

/-- **A FRAMED LINK OVER A FIELD NEAR THE UNIT FIELD** has nearly the square of its flat
    difference: up to `S`, the root of the size of the field, times the squares and the fourth
    powers of the frame. -/
theorem abs_linkSq_rot_sub_le (S0 : 0 ≤ S) (S1 : S ≤ 1) (hp : UnitLinks p)
    (hS : size k p ≤ S ^ 2) (w : LinkField) (z : Pt → ℍ) :
    |linkSq k (rotDiff p w z) - linkSq k (flatDiff w z)| ≤
      12 * S * (linkSq k (flatDiff w z) + siteFour k z) := by
  have F0 := linkSq_nonneg k (flatDiff w z)
  have Z0 := siteFour_nonneg k z
  have h1 : ∀ μ, ∀ y ∈ links k μ, |‖rotDiff p w z μ y‖ ^ 2 - ‖flatDiff w z μ y‖ ^ 2| ≤
      2 * (2 * (‖p μ y - 1‖ * ‖z (up y μ)‖ * ‖flatDiff w z μ y‖)) +
        4 * (‖p μ y - 1‖ ^ 2 * ‖z (up y μ)‖ ^ 2) := by
    intro μ y _
    obtain ⟨e, he⟩ : ∃ e, e = p μ y * z (up y μ) * star (p μ y) - z (up y μ) := ⟨_, rfl⟩
    have h2 : rotDiff p w z μ y = flatDiff w z μ y + e := by
      rw [he]
      change w μ y + p μ y * z (up y μ) * star (p μ y) - z y =
        w μ y + z (up y μ) - z y + (p μ y * z (up y μ) * star (p μ y) - z (up y μ))
      abel
    have h3 : ‖e‖ ≤ 2 * (‖p μ y - 1‖ * ‖z (up y μ)‖) := by
      rw [he]
      exact norm_rotate_sub_le (hp μ y) _
    have h4 := norm_add_sq_real (flatDiff w z μ y) e
    have h5 := abs_le.mp (abs_real_inner_le_norm (flatDiff w z μ y) e)
    have h6 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (flatDiff w z μ y))
    have h7 := pow_le_pow_left₀ (norm_nonneg e) h3 2
    have h8 := sq_nonneg ‖e‖
    rw [h2, h4, abs_le]
    constructor
    · linarith only [h5.1, h5.2, h6, h7, h8]
    · linarith only [h5.1, h5.2, h6, h7, h8]
  have h2 : ∀ μ ∈ (univ : Finset (Fin 4)), 2 * ∑ y ∈ links k μ,
      ‖p μ y - 1‖ * ‖z (up y μ)‖ * ‖flatDiff w z μ y‖ ≤
        S * (siteFour k z + ∑ y ∈ links k μ, ‖flatDiff w z μ y‖ ^ 2) := by
    intro μ _
    have h3 := two_sum_three_le S0 (links k μ) (a := fun y ↦ ‖p μ y - 1‖)
      (b := fun y ↦ ‖z (up y μ)‖) (c := fun y ↦ ‖flatDiff w z μ y‖)
      ((sqrt_dev_le_size k p μ).trans hS)
    exact h3.trans (mul_le_mul_of_nonneg_left (add_le_add (sqrt_second_le k z μ) le_rfl) S0)
  have h3 := sum_le_sum h2
  have h4 : ∑ μ : Fin 4, S * (siteFour k z + ∑ y ∈ links k μ, ‖flatDiff w z μ y‖ ^ 2) =
      S * (4 * siteFour k z + linkSq k (flatDiff w z)) := by
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  have h5 := sum_dev_sq_mul_le hS z
  have h6 : linkSq k (rotDiff p w z) - linkSq k (flatDiff w z) =
      ∑ μ, ∑ y ∈ links k μ, (‖rotDiff p w z μ y‖ ^ 2 - ‖flatDiff w z μ y‖ ^ 2) := by
    unfold linkSq
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun μ _ ↦ (sum_sub_distrib _ _).symm
  rw [h6]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h7 : ∑ μ, |∑ y ∈ links k μ, (‖rotDiff p w z μ y‖ ^ 2 - ‖flatDiff w z μ y‖ ^ 2)| ≤
      ∑ μ, ∑ y ∈ links k μ, (2 * (2 * (‖p μ y - 1‖ * ‖z (up y μ)‖ * ‖flatDiff w z μ y‖)) +
        4 * (‖p μ y - 1‖ ^ 2 * ‖z (up y μ)‖ ^ 2)) :=
    sum_le_sum fun μ _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum (h1 μ))
  refine h7.trans ?_
  have h8 : ∑ μ, ∑ y ∈ links k μ, (2 * (2 * (‖p μ y - 1‖ * ‖z (up y μ)‖ * ‖flatDiff w z μ y‖)) +
      4 * (‖p μ y - 1‖ ^ 2 * ‖z (up y μ)‖ ^ 2)) =
      2 * ∑ μ, 2 * ∑ y ∈ links k μ, ‖p μ y - 1‖ * ‖z (up y μ)‖ * ‖flatDiff w z μ y‖ +
        4 * ∑ μ, ∑ y ∈ links k μ, ‖p μ y - 1‖ ^ 2 * ‖z (up y μ)‖ ^ 2 := by
    simp only [sum_add_distrib, ← mul_sum]
  rw [h8]
  rw [h4] at h3
  have h9 : S ^ 2 * siteFour k z ≤ S * siteFour k z :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one S0 S1 two_ne_zero) Z0
  have h10 := mul_nonneg S0 F0
  linarith only [h3, h5, h9, h10]

end Rotation

/-! ## Section 3. The energy of the links of a cube over the four points of a parallelogram -/

section Energy

variable {k : Pt} {K : ℕ} {S B c l : ℝ} {p : LinkField} {φ : Pt → ℍ}

/-- A rotation of four points with the alternating sum zero. -/
theorem cross_rotate (q : ℍ) (x : Fin 4 → ℍ) :
    (cross fun j ↦ q * x j * star q) = q * cross x * star q := by
  unfold cross
  simp only [mul_add, add_mul, mul_sub, sub_mul]

theorem wide_rotate (q : ℍ) (l : ℝ) (x : Fin 4 → ℍ) :
    (wide l fun j ↦ q * x j * star q) = q * wide l x * star q := by
  unfold wide
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

theorem thin_rotate (q : ℍ) (l : ℝ) (x : Fin 4 → ℍ) :
    (thin l fun j ↦ q * x j * star q) = q * thin l x * star q := by
  unfold thin
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

/-- The error of one framed link beside a link `p` of the reference. -/
def rotErr (p w : LinkField) (z : Pt → ℍ) (μ : Fin 4) (y : Pt) : ℝ :=
  ‖rotDiff p w z μ y‖ ^ 2 + ‖rotDiff p w z μ y‖ * (‖z y‖ + ‖w μ y‖) + ‖w μ y‖ * ‖z y‖

/-- **THE SQUARE OF ONE FRAMED LINK OF A CUBE OVER FOUR POINTS**, round a reference with the field
    `p` and the frame `φ`. -/
theorem abs_cross_link_le (hc : 0 ≤ c) (hl : l ≠ 0) (hp : UnitLinks p) (hφ : UnitFrame φ)
    {w W : Fin 4 → LinkField} {ζ Z : Fin 4 → Pt → ℍ} {μ : Fin 4} {y : Pt}
    (hW : ∀ j, Letter c (w j μ y) (W j μ y)) (hZ : ∀ j, Letter c (ζ j y) (Z j y))
    (hZ' : ∀ j, Letter c (ζ j (up y μ)) (Z j (up y μ))) (pw : (cross fun j ↦ w j μ y) = 0)
    (pz : (cross fun j ↦ ζ j y) = 0) (pz' : (cross fun j ↦ ζ j (up y μ)) = 0)
    (bw : ∀ j, ‖w j μ y‖ ≤ B) (bz : ∀ j, ‖ζ j y‖ ≤ B) (bz' : ∀ j, ‖ζ j (up y μ)‖ ≤ B) :
    |(cross fun j ↦ ‖turn (fun x ↦ Z j x * φ x) (fun ν x ↦ W j ν x * p ν x) μ y - 1‖ ^ 2) -
        1 / 2 * (‖rotDiff p (wide l w) (wide l ζ) μ y‖ ^ 2 -
          ‖rotDiff p (thin l w) (thin l ζ) μ y‖ ^ 2)| ≤
      ‖turn φ p μ y - 1‖ * (rotErr p (wide l w) (wide l ζ) μ y +
        rotErr p (thin l w) (thin l ζ) μ y) + 8 * ((c + 2) * (3 * B) ^ 3) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p μ y := ⟨_, rfl⟩
  have q1 : ‖q‖ = 1 := by
    rw [hq]
    exact hp μ y
  obtain ⟨g, hg⟩ : ∃ g, g = q * φ (up y μ) * star (φ y) := ⟨_, rfl⟩
  have g1 : ‖g‖ = 1 := by
    rw [hg, norm_mul, norm_mul, Quaternion.norm_star, q1, hφ, hφ, one_mul, one_mul]
  have f1 : star (φ y) * φ y = 1 := star_mul_of_unit (hφ y)
  have f2 : star q * q = 1 := star_mul_of_unit q1
  have hn : ∀ x : ℍ, ‖star (φ y) * x * φ y‖ = ‖x‖ := fun x ↦ by
    rw [norm_mul, norm_mul, Quaternion.norm_star, hφ, one_mul, mul_one]
  have e1 : ‖turn φ p μ y - 1‖ = ‖g - 1‖ := by
    rw [← hn (g - 1), mul_sub, sub_mul, mul_one, f1, hg, hq]
    have h1 : star (φ y) * (p μ y * φ (up y μ) * star (φ y)) * φ y =
        star (φ y) * p μ y * φ (up y μ) * (star (φ y) * φ y) := by simp only [mul_assoc]
    rw [h1, f1, mul_one]
    rfl
  have e2 : ∀ j, ‖turn (fun x ↦ Z j x * φ x) (fun ν x ↦ W j ν x * p ν x) μ y - 1‖ =
      ‖star (Z j y) * W j μ y * (q * Z j (up y μ) * star q) * g - 1‖ := fun j ↦ by
    rw [← hn (star (Z j y) * W j μ y * (q * Z j (up y μ) * star q) * g - 1), mul_sub, sub_mul,
      mul_one, f1]
    have h1 : star (φ y) * (star (Z j y) * W j μ y * (q * Z j (up y μ) * star q) * g) * φ y =
        star (φ y) * star (Z j y) * W j μ y * q * Z j (up y μ) * (star q * q) * φ (up y μ) *
          (star (φ y) * φ y) := by
      rw [hg]
      simp only [mul_assoc]
    rw [h1, f1, f2, mul_one, mul_one]
    change ‖star (Z j y * φ y) * (W j μ y * p μ y) * (Z j (up y μ) * φ (up y μ)) - 1‖ = _
    rw [star_mul, hq]
    simp only [mul_assoc]
  have main := abs_cross_framed_link_le (g := g) (B := B) hc hl g1 (z := fun j ↦ ζ j y)
    (w := fun j ↦ w j μ y) (y := fun j ↦ q * ζ j (up y μ) * star q) (Z := fun j ↦ Z j y)
    (W := fun j ↦ W j μ y) (Y := fun j ↦ q * Z j (up y μ) * star q) hZ hW
    (fun j ↦ letter_turn q1 (hZ' j)) pz pw
    (by rw [cross_rotate q fun j ↦ ζ j (up y μ), pz', mul_zero, zero_mul]) bz bw fun j ↦ by
      rw [norm_mul, norm_mul, Quaternion.norm_star, q1, one_mul, mul_one]
      exact bz' j
  rw [wide_rotate q l fun j ↦ ζ j (up y μ), thin_rotate q l fun j ↦ ζ j (up y μ)] at main
  simp only [e2]
  rw [e1]
  have n1 : ∀ x : ℍ, ‖q * x * star q‖ = ‖x‖ := fun x ↦ by
    rw [norm_mul, norm_mul, Quaternion.norm_star, q1, one_mul, mul_one]
  have r1 : rotDiff p (wide l w) (wide l ζ) μ y = (wide l fun j ↦ w j μ y) +
      q * (wide l fun j ↦ ζ j (up y μ)) * star q - wide l fun j ↦ ζ j y := by
    rw [hq]
    rfl
  have r2 : rotDiff p (thin l w) (thin l ζ) μ y = (thin l fun j ↦ w j μ y) +
      q * (thin l fun j ↦ ζ j (up y μ)) * star q - thin l fun j ↦ ζ j y := by
    rw [hq]
    rfl
  unfold rotErr
  rw [r1, r2]
  exact main

/-- The errors of the framed links of a cube, beside a field near the unit. -/
theorem sum_dev_mul_rotErr_le (S0 : 0 ≤ S) {u : LinkField} (hS : size k u ≤ S ^ 2)
    (p w : LinkField) (z : Pt → ℍ) :
    ∑ μ, ∑ y ∈ links k μ, ‖u μ y - 1‖ * rotErr p w z μ y ≤ 4 * S * rotSize k p w z := by
  have Z0 := siteFour_nonneg k z
  have h1 : ∀ μ ∈ (univ : Finset (Fin 4)), ∑ y ∈ links k μ, ‖u μ y - 1‖ * rotErr p w z μ y ≤
      2 * S * ∑ y ∈ links k μ, ‖rotDiff p w z μ y‖ ^ 2 + S * ∑ y ∈ links k μ, ‖w μ y‖ ^ 2 +
        S * siteFour k z := by
    intro μ _
    have b1 := two_sum_three_le S0 (links k μ) (a := fun y ↦ ‖u μ y - 1‖) (b := fun y ↦ ‖z y‖)
      (c := fun y ↦ ‖rotDiff p w z μ y‖) ((sqrt_dev_le_size k u μ).trans hS)
    have b2 := two_sum_three_le S0 (links k μ) (a := fun y ↦ ‖u μ y - 1‖) (b := fun y ↦ ‖z y‖)
      (c := fun y ↦ ‖w μ y‖) ((sqrt_dev_le_size k u μ).trans hS)
    have b3 := mul_le_mul_of_nonneg_left (sqrt_first_le k z μ) S0
    have h2 : ∀ y ∈ links k μ, ‖u μ y - 1‖ * rotErr p w z μ y ≤
        S * ‖rotDiff p w z μ y‖ ^ 2 + ‖u μ y - 1‖ * ‖z y‖ * ‖rotDiff p w z μ y‖ +
          S / 2 * (‖rotDiff p w z μ y‖ ^ 2 + ‖w μ y‖ ^ 2) + ‖u μ y - 1‖ * ‖z y‖ * ‖w μ y‖ := by
      intro y hy
      have d1 := dev_le_of_size S0 hS hy
      have d2 := mul_le_mul_of_nonneg_right d1 (sq_nonneg ‖rotDiff p w z μ y‖)
      have d3 := mul_le_mul_of_nonneg_right d1
        (mul_nonneg (norm_nonneg (rotDiff p w z μ y)) (norm_nonneg (w μ y)))
      have d4 := mul_le_mul_of_nonneg_left
        (two_mul_le_add_sq ‖rotDiff p w z μ y‖ ‖w μ y‖) S0
      unfold rotErr
      linarith only [d2, d3, d4]
    refine (sum_le_sum h2).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    linarith only [b1, b2, b3]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h2 := mul_nonneg S0 (linkSq_nonneg k w)
  have h3 := mul_nonneg S0 (linkSq_nonneg k (rotDiff p w z))
  unfold rotSize
  unfold linkSq at h2 h3 ⊢
  push_cast
  linarith only [h2, h3]

/-- The number of the links of a box with sides of at most `K`. -/
theorem sum_links_const_le (hK : ∀ μ, k μ ≤ K) {a : ℝ} (a0 : 0 ≤ a) :
    ∑ μ : Fin 4, ∑ _y ∈ links k μ, a ≤ 4 * (K : ℝ) ^ 4 * a := by
  have h1 := sum_links_le_sites (k := k) (f := fun _ ↦ a) fun _ ↦ a0
  refine h1.trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_right (card_sites_le hK) a0
  linarith only [h2]

/-- **THE ENERGY OF THE LINKS OF A CUBE OVER THE FOUR POINTS OF A PARALLELOGRAM.** The exponents of
    the links and of the frames round a reference run over the four points of parallelograms. Then
    the alternating sum of the energies is half the squared differences of the wide combination less
    those of the thin one, up to `4 S` times their sizes and to the third power of the largest
    exponent; `S ^ 2` is the size of the reference in its frame. -/
theorem abs_cross_energy_le (hc : 0 ≤ c) (hl : l ≠ 0) (S0 : 0 ≤ S) (B0 : 0 ≤ B)
    (hK : ∀ μ, k μ ≤ K) (hp : UnitLinks p) (hφ : UnitFrame φ) (hS : size k (turn φ p) ≤ S ^ 2)
    {w W : Fin 4 → LinkField} {ζ Z : Fin 4 → Pt → ℍ}
    (hW : ∀ j μ, ∀ y ∈ links k μ, Letter c (w j μ y) (W j μ y))
    (hZ : ∀ j, ∀ y ∈ sites k, Letter c (ζ j y) (Z j y))
    (pw : ∀ μ, ∀ y ∈ links k μ, (cross fun j ↦ w j μ y) = 0)
    (pz : ∀ y ∈ sites k, (cross fun j ↦ ζ j y) = 0)
    (bw : ∀ j μ, ∀ y ∈ links k μ, ‖w j μ y‖ ≤ B) (bz : ∀ j, ∀ y ∈ sites k, ‖ζ j y‖ ≤ B) :
    |(cross fun j ↦ boxSum k (turn (fun x ↦ Z j x * φ x) fun ν x ↦ W j ν x * p ν x)) -
        1 / 2 * (linkSq k (rotDiff p (wide l w) (wide l ζ)) -
          linkSq k (rotDiff p (thin l w) (thin l ζ)))| ≤
      4 * S * (rotSize k p (wide l w) (wide l ζ) + rotSize k p (thin l w) (thin l ζ)) +
        32 * (K : ℝ) ^ 4 * ((c + 2) * (3 * B) ^ 3) := by
  obtain ⟨F, hF⟩ : ∃ F : Fin 4 → Pt → ℝ, ∀ μ y, F μ y =
      (cross fun j ↦ ‖turn (fun x ↦ Z j x * φ x) (fun ν x ↦ W j ν x * p ν x) μ y - 1‖ ^ 2) -
        1 / 2 * (‖rotDiff p (wide l w) (wide l ζ) μ y‖ ^ 2 -
          ‖rotDiff p (thin l w) (thin l ζ) μ y‖ ^ 2) := ⟨_, fun _ _ ↦ rfl⟩
  have h1 : (cross fun j ↦ boxSum k (turn (fun x ↦ Z j x * φ x) fun ν x ↦ W j ν x * p ν x)) -
      1 / 2 * (linkSq k (rotDiff p (wide l w) (wide l ζ)) -
        linkSq k (rotDiff p (thin l w) (thin l ζ))) = ∑ μ, ∑ y ∈ links k μ, F μ y := by
    simp only [hF]
    unfold cross linkSq Aperanton.LeastFramesOnABox4D.linkSum
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [h1]
  have b0 : 0 ≤ 8 * ((c + 2) * (3 * B) ^ 3) := by positivity
  have h2 : ∀ μ, ∀ y ∈ links k μ, |F μ y| ≤ ‖turn φ p μ y - 1‖ *
      rotErr p (wide l w) (wide l ζ) μ y + ‖turn φ p μ y - 1‖ *
        rotErr p (thin l w) (thin l ζ) μ y + 8 * ((c + 2) * (3 * B) ^ 3) := fun μ y hy ↦ by
    have hy1 := (mem_links.mp hy).1
    have hy2 := up_mem_sites hy
    have h3 := abs_cross_link_le (B := B) hc hl hp hφ (fun j ↦ hW j μ y hy) (fun j ↦ hZ j y hy1)
      (fun j ↦ hZ j _ hy2) (pw μ y hy) (pz y hy1) (pz _ hy2) (fun j ↦ bw j μ y hy)
      (fun j ↦ bz j y hy1) fun j ↦ bz j _ hy2
    rw [← hF, mul_add] at h3
    exact h3
  have h4 : |∑ μ, ∑ y ∈ links k μ, F μ y| ≤ ∑ μ, ∑ y ∈ links k μ, (‖turn φ p μ y - 1‖ *
      rotErr p (wide l w) (wide l ζ) μ y + ‖turn φ p μ y - 1‖ *
        rotErr p (thin l w) (thin l ζ) μ y + 8 * ((c + 2) * (3 * B) ^ 3)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun μ _ ↦
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (h2 μ)))
  refine h4.trans ?_
  have h5 := sum_dev_mul_rotErr_le S0 hS p (wide l w) (wide l ζ)
  have h6 := sum_dev_mul_rotErr_le S0 hS p (thin l w) (thin l ζ)
  have h7 := sum_links_const_le hK b0
  simp only [sum_add_distrib] at h7 ⊢
  linarith only [h5, h6, h7]

end Energy

/-! ## Section 4. A least frame near a least frame, by letters whose exponents have the sum zero -/

section Least

variable {k : Pt} {K : ℕ} {d n : ℝ} {p u : LinkField} {h χ : Pt → ℍ}

/-- **A FUNCTION ON A BOX WITH THE SUM ZERO** is below its increments in the fourth powers. -/
theorem siteFour_le_of_sum_zero (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    {z : Pt → ℍ} (h0 : ∑ y ∈ sites k, z y = 0) : siteFour k z ≤ 416 * incSum k z := by
  obtain ⟨q, hq⟩ := exists_const_sqrt_pow_four_le hn hk hk' z
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ y ∈ sites k, ‖z y - q‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (#(sites k) : ℝ) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by
    rw [hN]
    exact Nat.cast_nonneg _
  have A0 : 0 ≤ A := by
    rw [hA]
    exact sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  have h1 : N * ‖q‖ ≤ ∑ y ∈ sites k, ‖z y - q‖ := by
    have h2 := norm_sum_le (sites k) fun y ↦ z y - q
    rw [sum_sub_distrib, h0, zero_sub, norm_neg, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg _), ← hN] at h2
    exact h2
  have h3 : (N * ‖q‖) ^ 4 ≤ N ^ 3 * A := by
    refine (pow_le_pow_left₀ (mul_nonneg N0 (norm_nonneg q)) h1 4).trans ?_
    have h4 := pow_sum_le_card_mul_sum_pow (s := sites k) (f := fun y ↦ ‖z y - q‖)
      (fun _ _ ↦ norm_nonneg _) 3
    rw [← hN] at h4
    rw [hA]
    exact h4
  have h5 : N * ‖q‖ ^ 4 ≤ A := by
    rcases eq_or_lt_of_le N0 with h6 | h6
    · rw [← h6, zero_mul]
      exact A0
    · refine le_of_mul_le_mul_left ?_ (pow_pos h6 3)
      calc N ^ 3 * (N * ‖q‖ ^ 4) = (N * ‖q‖) ^ 4 := by ring
        _ ≤ N ^ 3 * A := h3
  have h7 : ∑ y ∈ sites k, ‖z y‖ ^ 4 ≤ 16 * A := by
    have h8 : ∀ y ∈ sites k, ‖z y‖ ^ 4 ≤ 8 * ‖z y - q‖ ^ 4 + 8 * ‖q‖ ^ 4 := fun y _ ↦ by
      have a1 : ‖z y‖ ≤ ‖z y - q‖ + ‖q‖ := by
        have := norm_add_le (z y - q) q
        rwa [sub_add_cancel] at this
      have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 4
      have a3 : (‖z y - q‖ + ‖q‖) ^ 2 ≤ 2 * (‖z y - q‖ ^ 2 + ‖q‖ ^ 2) := by
        linarith only [sq_nonneg (‖z y - q‖ - ‖q‖)]
      have a4 := pow_le_pow_left₀ (sq_nonneg _) a3 2
      linarith only [a2, a4, sq_nonneg (‖z y - q‖ ^ 2 - ‖q‖ ^ 2)]
    refine (sum_le_sum h8).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← hA, sum_const, nsmul_eq_mul, ← hN]
    linarith only [h5]
  have h9 : siteFour k z ≤ 4 * √A := by
    refine (Real.sqrt_le_sqrt h7).trans (le_of_eq ?_)
    have a1 : (16 : ℝ) * A = 4 ^ 2 * A := by norm_num
    rw [a1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  rw [← hA] at hq
  have h10 : √A ≤ 104 * incSum k z := hq
  linarith only [h9, h10]

/-- Every quaternion is brought to its length by a unit quaternion on the right. -/
theorem exists_unit_mul_eq_norm (A : ℍ) : ∃ q : ℍ, ‖q‖ = 1 ∧ A * q = ((‖A‖ : ℝ) : ℍ) := by
  rcases eq_or_ne A 0 with h1 | h1
  · exact ⟨1, norm_one, by rw [h1, norm_zero, zero_mul, Quaternion.coe_zero]⟩
  · have a0 : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr h1
    refine ⟨‖A‖⁻¹ • star A, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, Quaternion.norm_star, inv_mul_cancel₀ a0]
    · rw [mul_smul_comm, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
        Quaternion.smul_coe, ← mul_assoc, inv_mul_cancel₀ a0, one_mul]

/-- The sum of imaginary parts. -/
theorem sum_im (s : Finset Pt) (f : Pt → ℍ) : ∑ y ∈ s, (f y).im = (∑ y ∈ s, f y).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, Quaternion.im_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ih, Quaternion.im_add]

/-- **A LEAST FRAME NEAR A LEAST FRAME.** Two fields differ by at most `d` at the links of a box,
    and `h`, `χ` are least frames for them. Then the energy of the second field in `χ` is that in
    the frame `h` times the letters of imaginary quaternions of the size `768 K ^ 4 d` with the sum
    zero over the box. -/
theorem exists_least_letters (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    (hK : ∀ μ, k μ ≤ K) (d0 : 0 ≤ d) (hp : UnitLinks p) (hu : UnitLinks u) (hh : UnitFrame h)
    (hχ : UnitFrame χ) (hd : ∀ μ, ∀ y ∈ links k μ, ‖u μ y - p μ y‖ ≤ d)
    (hl : LeastFrame k (turn h p)) (hl' : LeastFrame k (turn χ u))
    (hs : size k (turn h p) ≤ 1 / 6656) (hs' : size k (turn χ u) ≤ 1 / 6656)
    (small : 768 * (K : ℝ) ^ 4 * d ≤ 1) :
    ∃ ξ : Pt → ℍ, (∀ y, (ξ y).re = 0) ∧ (∀ y, ‖ξ y‖ ≤ 768 * (K : ℝ) ^ 4 * d) ∧
      ∑ y ∈ sites k, ξ y = 0 ∧
        boxSum k (turn (fun y ↦ h y * arcOf (ξ y)) u) = boxSum k (turn χ u) := by
  classical
  obtain ⟨q', hq', hn'⟩ := exists_const_of_least_frames hn hk hk' hK d0 hu hp hχ hh hd hl' hl hs' hs
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 256 * (K : ℝ) ^ 4 * d := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by
    rw [hδ]
    positivity
  have h3δ : 768 * (K : ℝ) ^ 4 * d = 3 * δ := by
    rw [hδ]
    ring
  rw [h3δ] at small ⊢
  obtain ⟨s, hs1⟩ : ∃ s : Pt → ℍ, ∀ y, s y = star (h y) * χ y := ⟨_, fun _ ↦ rfl⟩
  have us : ∀ y, ‖s y‖ = 1 := fun y ↦ by
    rw [hs1, norm_mul, Quaternion.norm_star, hh y, hχ y, one_mul]
  have ns : ∀ y ∈ sites k, ‖s y - q'‖ ≤ δ := fun y hy ↦ by
    have h1 : χ y - h y * q' = h y * (s y - q') := by
      rw [hs1, mul_sub, ← mul_assoc, mul_star_of_unit (hh y), one_mul]
    have h2 := hn' y hy
    rwa [h1, norm_mul, hh y, one_mul, ← hδ] at h2
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ y ∈ sites k, s y := ⟨_, rfl⟩
  obtain ⟨q, hq, hAq⟩ := exists_unit_mul_eq_norm A
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (#(sites k) : ℝ) := ⟨_, rfl⟩
  -- the constant of the comparison against the unit that makes the sum real
  have h1 : ∀ y ∈ sites k, ‖s y * q - 1‖ ≤ 3 * δ := by
    intro y hy
    have N0 : 0 < N := by
      rw [hN]
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨y, hy⟩)
    have h2 : ‖A - N • q'‖ ≤ N * δ := by
      have a1 : A - N • q' = ∑ y ∈ sites k, (s y - q') := by
        rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← hN, ← hA]
      rw [a1, hN, ← nsmul_eq_mul]
      exact norm_sum_le_of_le _ ns |>.trans (le_of_eq (sum_const δ))
    have h3 : |‖A‖ - N| ≤ N * δ := by
      have a1 := abs_norm_sub_norm_le A (N • q')
      rw [norm_smul, Real.norm_of_nonneg N0.le, hq', mul_one] at a1
      exact a1.trans h2
    have h4 : N • (q' * q - 1) = ((‖A‖ - N : ℝ) : ℍ) - (A - N • q') * q := by
      have a1 : ((N : ℝ) : ℍ) = N • (1 : ℍ) := by
        rw [← Quaternion.coe_one, Quaternion.smul_coe, mul_one]
      rw [sub_mul, hAq, Quaternion.coe_sub, a1, smul_sub, smul_mul_assoc]
      abel
    have h5 : ‖q' * q - 1‖ ≤ 2 * δ := by
      have a1 : N * ‖q' * q - 1‖ ≤ N * (2 * δ) := by
        have a2 : N * ‖q' * q - 1‖ = ‖N • (q' * q - 1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg N0.le]
        rw [a2, h4]
        refine (norm_sub_le _ _).trans ?_
        rw [Quaternion.norm_coe, norm_mul, hq, mul_one, Real.norm_eq_abs]
        linarith only [h2, h3]
      exact le_of_mul_le_mul_left a1 N0
    have h6 : s y * q - 1 = (s y - q') * q + (q' * q - 1) := by
      rw [sub_mul]
      abel
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hq, mul_one]
    linarith only [ns y hy, h5]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Pt → ℍ, ∀ y, ξ y = if y ∈ sites k then (s y * q).im else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have x1 : ∀ y ∈ sites k, ξ y = (s y * q).im := fun y hy ↦ by rw [hξ, ite_eq_left hy]
  refine ⟨ξ, fun y ↦ ?_, fun y ↦ ?_, ?_, ?_⟩
  · by_cases hy : y ∈ sites k
    · rw [x1 y hy]
      exact Quaternion.re_im _
    · rw [hξ, ite_eq_right hy, Quaternion.re_zero]
  · by_cases hy : y ∈ sites k
    · rw [x1 y hy]
      exact (norm_im_le_dev _).trans (h1 y hy)
    · rw [hξ, ite_eq_right hy, norm_zero]
      linarith only [δ0]
  · rw [sum_congr rfl x1, sum_im, ← sum_mul, ← hA, hAq, Quaternion.im_coe]
  · have h2 : ∀ y ∈ sites k, h y * arcOf (ξ y) = χ y * q := fun y hy ↦ by
      have a1 : ‖s y * q‖ = 1 := by rw [norm_mul, us, hq, one_mul]
      have a2 : 0 ≤ (s y * q).re := by
        have a3 := abs_le.mp ((abs_re_le_norm (s y * q - 1)).trans (h1 y hy))
        rw [Quaternion.re_sub, Quaternion.re_one] at a3
        linarith only [a3.1, small]
      rw [x1 y hy, arcOf_im a1 a2, hs1, ← mul_assoc, ← mul_assoc, mul_star_of_unit (hh y),
        one_mul]
    rw [boxSum_congr_frame h2]
    have h3 : turn (fun y ↦ χ y * q) u = turn (fun _ ↦ q) (turn χ u) := (turn_turn _ _ _).symm
    rw [h3]
    exact (leastFrame_const hq hl').2

/-- A least frame costs at most as much as every other one. -/
theorem boxSum_le_of_least (hχ : UnitFrame χ) (hl : LeastFrame k (turn χ u)) {ψ : Pt → ℍ}
    (hψ : UnitFrame ψ) : boxSum k (turn χ u) ≤ boxSum k (turn ψ u) := by
  have h1 := hl (fun y ↦ star (χ y) * ψ y) fun y ↦ by
    rw [norm_mul, Quaternion.norm_star, hχ y, hψ y, one_mul]
  rw [turn_turn] at h1
  have h2 : (fun y ↦ χ y * (star (χ y) * ψ y)) = ψ := funext fun y ↦ by
    rw [← mul_assoc, mul_star_of_unit (hχ y), one_mul]
  rwa [h2] at h1

end Least

/-! ## Section 5. The frames of a trial at four points -/

section Trial

variable {k : Pt} {S l n : ℝ} {p : LinkField} {h T z₁ z₂ : Pt → ℍ}

/-- **THE FRAMES OF A TRIAL** at four points: given ones at the two middle points, and at the other
    two those that make the wide combination of the four a given function. -/
def trial (l : ℝ) (T z₁ z₂ : Pt → ℍ) : Fin 4 → Pt → ℍ :=
  ![(l⁻¹ + l)⁻¹ • (T + l⁻¹ • z₁ + l • z₂), z₁, z₂,
    z₁ + z₂ - (l⁻¹ + l)⁻¹ • (T + l⁻¹ • z₁ + l • z₂)]

theorem cross_trial (l : ℝ) (T z₁ z₂ : Pt → ℍ) : cross (trial l T z₁ z₂) = 0 := by
  change (l⁻¹ + l)⁻¹ • (T + l⁻¹ • z₁ + l • z₂) - z₁ - z₂ +
    (z₁ + z₂ - (l⁻¹ + l)⁻¹ • (T + l⁻¹ • z₁ + l • z₂)) = 0
  abel

/-- The wide combination of the frames of a trial is the given function. -/
theorem wide_trial (hl : 0 < l) (T z₁ z₂ : Pt → ℍ) : wide l (trial l T z₁ z₂) = T := by
  have a0 : l⁻¹ + l ≠ 0 := (add_pos (inv_pos.mpr hl) hl).ne'
  obtain ⟨t, ht⟩ : ∃ t, t = (l⁻¹ + l)⁻¹ • (T + l⁻¹ • z₁ + l • z₂) := ⟨_, rfl⟩
  have h1 : (l⁻¹ + l) • t = T + l⁻¹ • z₁ + l • z₂ := by
    rw [ht, smul_smul, mul_inv_cancel₀ a0, one_smul]
  change l⁻¹ • ((l⁻¹ + l)⁻¹ • (T + l⁻¹ • z₁ + l • z₂) - z₁) +
    l • ((l⁻¹ + l)⁻¹ • (T + l⁻¹ • z₁ + l • z₂) - z₂) = T
  rw [← ht]
  have h2 : l⁻¹ • (t - z₁) + l • (t - z₂) = (l⁻¹ + l) • t - l⁻¹ • z₁ - l • z₂ := by module
  rw [h2, h1]
  abel

/-- The thin combination of the frames of a trial. -/
theorem thin_trial (hl : 0 < l) (T z₁ z₂ : Pt → ℍ) : thin l (trial l T z₁ z₂) =
    ((l⁻¹ - l) / (l⁻¹ + l)) • T - (2 / (l⁻¹ + l)) • (z₁ - z₂) := by
  have a0 : 0 < l⁻¹ + l := add_pos (inv_pos.mpr hl) hl
  have l1 : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
  obtain ⟨a, ha⟩ : ∃ a, a = l⁻¹ + l := ⟨_, rfl⟩
  have a1 : a * a⁻¹ = 1 := mul_inv_cancel₀ (by rw [ha]; exact a0.ne')
  have c1 : (l⁻¹ - l) * (a⁻¹ * l⁻¹) - l⁻¹ = -(2 * a⁻¹) := by
    have b1 : l⁻¹ = l⁻¹ * (a * a⁻¹) := by rw [a1, mul_one]
    calc (l⁻¹ - l) * (a⁻¹ * l⁻¹) - l⁻¹ = (l⁻¹ - l) * (a⁻¹ * l⁻¹) - l⁻¹ * (a * a⁻¹) := by rw [← b1]
      _ = -(2 * (l⁻¹ * l) * a⁻¹) := by
        rw [ha]
        ring
      _ = -(2 * a⁻¹) := by rw [l1, mul_one]
  have c2 : (l⁻¹ - l) * (a⁻¹ * l) + l = 2 * a⁻¹ := by
    have b1 : l = l * (a * a⁻¹) := by rw [a1, mul_one]
    calc (l⁻¹ - l) * (a⁻¹ * l) + l = (l⁻¹ - l) * (a⁻¹ * l) + l * (a * a⁻¹) := by rw [← b1]
      _ = 2 * (l⁻¹ * l) * a⁻¹ := by
        rw [ha]
        ring
      _ = 2 * a⁻¹ := by rw [l1, mul_one]
  change l⁻¹ • ((l⁻¹ + l)⁻¹ • (T + l⁻¹ • z₁ + l • z₂) - z₁) -
    l • ((l⁻¹ + l)⁻¹ • (T + l⁻¹ • z₁ + l • z₂) - z₂) = _
  rw [← ha, div_eq_mul_inv, div_eq_mul_inv]
  have h2 : l⁻¹ • (a⁻¹ • (T + l⁻¹ • z₁ + l • z₂) - z₁) - l • (a⁻¹ • (T + l⁻¹ • z₁ + l • z₂) - z₂) =
      ((l⁻¹ - l) * a⁻¹) • T + ((l⁻¹ - l) * (a⁻¹ * l⁻¹) - l⁻¹) • z₁ +
        ((l⁻¹ - l) * (a⁻¹ * l) + l) • z₂ := by module
  rw [h2, c1, c2]
  module

/-- The two numbers of the thin combination are at most one. -/
theorem thin_numbers (hl : 0 < l) :
    |(l⁻¹ - l) / (l⁻¹ + l)| ≤ 1 ∧ 0 ≤ 2 / (l⁻¹ + l) := by
  have i0 := inv_pos.mpr hl
  have a0 : 0 < l⁻¹ + l := add_pos i0 hl
  refine ⟨?_, by positivity⟩
  rw [abs_div, abs_of_pos a0, div_le_one a0, abs_le]
  constructor
  · linarith only [i0]
  · linarith only [hl]

/-- The frames of a trial are imaginary. -/
theorem re_trial {y : Pt} (hT : (T y).re = 0) (h1 : (z₁ y).re = 0) (h2 : (z₂ y).re = 0) (l : ℝ)
    (j : Fin 4) : (trial l T z₁ z₂ j y).re = 0 := by
  have h0 : ((l⁻¹ + l)⁻¹ • (T y + l⁻¹ • z₁ y + l • z₂ y)).re = 0 := by
    rw [Quaternion.re_smul, Quaternion.re_add, Quaternion.re_add, Quaternion.re_smul,
      Quaternion.re_smul, hT, h1, h2, smul_zero, smul_zero, add_zero, add_zero, smul_zero]
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · change (z₁ y + z₂ y - (l⁻¹ + l)⁻¹ • (T y + l⁻¹ • z₁ y + l • z₂ y)).re = 0
    rw [Quaternion.re_sub, h0, Quaternion.re_add, h1, h2, add_zero, sub_zero]

/-- The size of the frames of a trial. -/
theorem norm_trial_le (hl : 0 < l) {B₁ B₂ : ℝ} (b1 : 0 ≤ B₁) (b2 : 0 ≤ B₂) {y : Pt}
    (hT : ‖T y‖ ≤ (l⁻¹ + l) * B₁) (h1 : ‖z₁ y‖ ≤ B₂) (h2 : ‖z₂ y‖ ≤ B₂) (j : Fin 4) :
    ‖trial l T z₁ z₂ j y‖ ≤ B₁ + 3 * B₂ := by
  have i0 := inv_pos.mpr hl
  have a0 : 0 < l⁻¹ + l := add_pos i0 hl
  have h0 : ‖(l⁻¹ + l)⁻¹ • (T y + l⁻¹ • z₁ y + l • z₂ y)‖ ≤ B₁ + B₂ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr a0.le), inv_mul_le_iff₀ a0]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg i0.le, Real.norm_of_nonneg hl.le]
    have a1 := mul_le_mul_of_nonneg_left h1 i0.le
    have a2 := mul_le_mul_of_nonneg_left h2 hl.le
    linarith only [hT, a1, a2]
  fin_cases j
  · exact h0.trans (by linarith only [b2])
  · exact h1.trans (by linarith only [b1, b2])
  · exact h2.trans (by linarith only [b1, b2])
  · change ‖z₁ y + z₂ y - (l⁻¹ + l)⁻¹ • (T y + l⁻¹ • z₁ y + l • z₂ y)‖ ≤ B₁ + 3 * B₂
    refine (norm_sub_le _ _).trans ?_
    have a1 := norm_add_le (z₁ y) (z₂ y)
    linarith only [h0, h1, h2, a1]

/-- The increments of a function against its flat difference. -/
theorem incSum_le_of_flat (w : LinkField) (T : Pt → ℍ) :
    incSum k T ≤ 2 * linkSq k (flatDiff w T) + 2 * linkSq k w := by
  refine linkSq_le_two (v := fun μ y ↦ T (up y μ) - T y) fun μ y _ ↦ ?_
  have h1 : T (up y μ) - T y = flatDiff w T μ y - w μ y := by
    change T (up y μ) - T y = w μ y + T (up y μ) - T y - w μ y
    abel
  rw [h1]
  exact norm_sub_le _ _

/-- **THE THIN COMBINATION OF THE LEAST FRAMES IS PAID BY ITS OWN DIFFERENCES.** `Y` is a multiple
    of a function `T` with the sum zero less a multiple of a function that has the sum zero when it
    is read in the frame `h`. Then the fourth powers of `Y` are below the increments of `T`, the
    differences of `Y` with any links, and the links. -/
theorem siteFour_thin_le (S0 : 0 ≤ S) (S1 : S ^ 2 ≤ 1 / 16640) (hn : 0 < n) (hk : ∀ μ, n ≤ k μ)
    (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n) (hp : UnitLinks p) (hh : UnitFrame h) (hS : size k p ≤ S ^ 2)
    (hS' : size k (turn h p) ≤ S ^ 2) (hT0 : ∑ y ∈ sites k, T y = 0) {ξ : Pt → ℍ}
    (hξ : ∑ y ∈ sites k, ξ y = 0) {t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ 1) (w : LinkField) {Y : Pt → ℍ}
    (hY : ∀ y, Y y = t₁ • T y - t₂ • (h y * ξ y * star (h y))) :
    siteFour k Y ≤ 15000 * (incSum k T + linkSq k (rotDiff p w Y) + linkSq k w) := by
  have _ := S0
  obtain ⟨η, hη⟩ : ∃ η : Pt → ℍ, ∀ y, η y = t₂ • ξ y := ⟨_, fun _ ↦ rfl⟩
  have η0 : ∑ y ∈ sites k, η y = 0 := by
    simp only [hη]
    rw [← smul_sum, hξ, smul_zero]
  have uh := unitLinks_turn hp hh
  have eY : ∀ y, h y * η y * star (h y) = t₁ • T y - Y y := fun y ↦ by
    rw [hY, hη, sub_sub_cancel, mul_smul_comm, smul_mul_assoc]
  -- the increments of the turned function
  have h1 : ∀ μ, ∀ y ∈ links k μ, ‖η (up y μ) - η y‖ ^ 2 ≤ 5 * (‖T (up y μ) - T y‖ ^ 2 +
      4 * (‖p μ y - 1‖ ^ 2 * ‖T (up y μ)‖ ^ 2) + ‖rotDiff p w Y μ y‖ ^ 2 + ‖w μ y‖ ^ 2 +
        4 * (‖turn h p μ y - 1‖ ^ 2 * ‖η (up y μ)‖ ^ 2)) := by
    intro μ y _
    obtain ⟨g, hg⟩ : ∃ g, g = turn h p μ y := ⟨_, rfl⟩
    have g1 : ‖g‖ = 1 := by
      rw [hg]
      exact uh μ y
    have a1 : h y * (g * η (up y μ) * star g - η y) * star (h y) =
        t₁ • (p μ y * T (up y μ) * star (p μ y) - T y) - (rotDiff p w Y μ y - w μ y) := by
      have b1 : h y * (g * η (up y μ) * star g - η y) * star (h y) =
          p μ y * (h (up y μ) * η (up y μ) * star (h (up y μ))) * star (p μ y) -
            h y * η y * star (h y) := by
        rw [hg]
        change h y * (star (h y) * p μ y * h (up y μ) * η (up y μ) *
          star (star (h y) * p μ y * h (up y μ)) - η y) * star (h y) = _
        have b2 : h y * (star (h y) * p μ y * h (up y μ) * η (up y μ) *
            star (star (h y) * p μ y * h (up y μ)) - η y) * star (h y) =
              (h y * star (h y)) * p μ y * h (up y μ) * η (up y μ) * star (h (up y μ)) *
                star (p μ y) * (h y * star (h y)) - h y * η y * star (h y) := by
          rw [star_mul, star_mul, star_star, mul_sub, sub_mul]
          simp only [mul_assoc]
        rw [b2, mul_star_of_unit (hh y), one_mul, mul_one]
        simp only [mul_assoc]
      rw [b1, eY, eY]
      change _ = t₁ • (p μ y * T (up y μ) * star (p μ y) - T y) -
        (w μ y + p μ y * Y (up y μ) * star (p μ y) - Y y - w μ y)
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    have a2 : ‖g * η (up y μ) * star g - η y‖ ≤ ‖T (up y μ) - T y‖ +
        2 * (‖p μ y - 1‖ * ‖T (up y μ)‖) + ‖rotDiff p w Y μ y‖ + ‖w μ y‖ := by
      have b1 : ‖g * η (up y μ) * star g - η y‖ =
          ‖h y * (g * η (up y μ) * star g - η y) * star (h y)‖ := by
        rw [norm_mul, norm_mul, Quaternion.norm_star, hh y, one_mul, mul_one]
      rw [b1, a1]
      refine (norm_sub_le _ _).trans ?_
      have b2 := norm_sub_le (rotDiff p w Y μ y) (w μ y)
      have b3 : ‖t₁ • (p μ y * T (up y μ) * star (p μ y) - T y)‖ ≤
          ‖p μ y * T (up y μ) * star (p μ y) - T y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) ht₁
      have b4 := norm_rotate_sub_le (hp μ y) (T (up y μ))
      have b5 : p μ y * T (up y μ) * star (p μ y) - T y =
          (p μ y * T (up y μ) * star (p μ y) - T (up y μ)) + (T (up y μ) - T y) := by abel
      have b6 := norm_add_le (p μ y * T (up y μ) * star (p μ y) - T (up y μ)) (T (up y μ) - T y)
      rw [← b5] at b6
      linarith only [b2, b3, b4, b6]
    have a3 := norm_rotate_sub_le g1 (η (up y μ))
    have a4 : ‖η (up y μ) - η y‖ ≤ ‖T (up y μ) - T y‖ + 2 * (‖p μ y - 1‖ * ‖T (up y μ)‖) +
        ‖rotDiff p w Y μ y‖ + ‖w μ y‖ + 2 * (‖g - 1‖ * ‖η (up y μ)‖) := by
      have b1 : η (up y μ) - η y = (g * η (up y μ) * star g - η y) -
          (g * η (up y μ) * star g - η (up y μ)) := by abel
      rw [b1]
      refine (norm_sub_le _ _).trans ?_
      linarith only [a2, a3]
    rw [← hg]
    have a5 := pow_le_pow_left₀ (norm_nonneg _) a4 2
    refine a5.trans ?_
    generalize ‖T (up y μ) - T y‖ = x₁
    generalize ‖rotDiff p w Y μ y‖ = x₃
    generalize ‖w μ y‖ = x₄
    have e2 : 4 * (‖p μ y - 1‖ ^ 2 * ‖T (up y μ)‖ ^ 2) =
        (2 * (‖p μ y - 1‖ * ‖T (up y μ)‖)) ^ 2 := by ring
    have e5 : 4 * (‖g - 1‖ ^ 2 * ‖η (up y μ)‖ ^ 2) = (2 * (‖g - 1‖ * ‖η (up y μ)‖)) ^ 2 := by ring
    rw [e2, e5]
    generalize 2 * (‖p μ y - 1‖ * ‖T (up y μ)‖) = x₂
    generalize 2 * (‖g - 1‖ * ‖η (up y μ)‖) = x₅
    linarith only [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
      sq_nonneg (x₁ - x₅), sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄), sq_nonneg (x₂ - x₅),
      sq_nonneg (x₃ - x₄), sq_nonneg (x₃ - x₅), sq_nonneg (x₄ - x₅)]
  have h2 : incSum k η ≤ 5 * (incSum k T + 4 * (S ^ 2 * siteFour k T) + linkSq k (rotDiff p w Y) +
      linkSq k w + 4 * (S ^ 2 * siteFour k η)) := by
    have a1 : incSum k η ≤ ∑ μ, ∑ y ∈ links k μ, 5 * (‖T (up y μ) - T y‖ ^ 2 +
        4 * (‖p μ y - 1‖ ^ 2 * ‖T (up y μ)‖ ^ 2) + ‖rotDiff p w Y μ y‖ ^ 2 + ‖w μ y‖ ^ 2 +
          4 * (‖turn h p μ y - 1‖ ^ 2 * ‖η (up y μ)‖ ^ 2)) :=
      sum_le_sum fun μ _ ↦ sum_le_sum (h1 μ)
    refine a1.trans ?_
    have a2 := sum_dev_sq_mul_le hS T
    have a3 := sum_dev_sq_mul_le hS' η
    simp only [← mul_sum, sum_add_distrib]
    unfold incSum linkSq
    linarith only [a2, a3]
  have h3 := siteFour_le_of_sum_zero hn hk hk' η0
  have h4 := siteFour_le_of_sum_zero hn hk hk' hT0
  have E0 := siteFour_nonneg k η
  have I0 := incSum_nonneg k T
  have R0 := linkSq_nonneg k (rotDiff p w Y)
  have W0 := linkSq_nonneg k w
  have T0 := siteFour_nonneg k T
  have h5 := mul_le_mul_of_nonneg_right S1 E0
  have h6 := mul_le_mul_of_nonneg_right S1 T0
  have h7 : siteFour k η ≤ 4576 * (incSum k T + linkSq k (rotDiff p w Y) + linkSq k w) := by
    linarith only [h2, h3, h4, h5, h6, I0, R0, W0, E0, T0]
  have h8 : siteFour k Y ≤ 3 * (siteFour k T + siteFour k η) := by
    refine siteFour_le_two fun y _ ↦ ?_
    rw [hY]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht₁
    · rw [hη, norm_smul, norm_smul, norm_mul, norm_mul, Quaternion.norm_star, hh y, one_mul,
        mul_one]
  linarith only [h4, h7, h8, I0, R0, W0]

end Trial

/-! ## Section 6. The least energies of the frames over the four points of a parallelogram -/

section LeastFour

variable {k : Pt} {K : ℕ} {S b c l n : ℝ} {p : LinkField} {h T : Pt → ℍ}
  {w W : Fin 4 → LinkField} {χ : Fin 4 → Pt → ℍ}

/-- A letter with a larger constant. -/
theorem letter_mono {c c' : ℝ} {x u : ℍ} (h : Letter c x u) (hc : c ≤ c') : Letter c' x u where
  re := h.re
  short := h.short
  unit := h.unit
  near := h.near.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) 3))

/-- The letter of a turned exponent beside the turn. -/
theorem arcOf_turn_mul {q : ℍ} (hq : ‖q‖ = 1) (x : ℍ) :
    arcOf (q * x * star q) * q = q * arcOf x := by
  have h1 : ‖q * x * star q‖ = ‖x‖ := by
    rw [norm_mul, norm_mul, Quaternion.norm_star, hq, one_mul, mul_one]
  unfold arcOf
  rw [h1, add_mul, mul_add, mul_assoc (q * x) (star q) q, star_mul_of_unit hq, mul_one]
  congr 1
  exact Quaternion.coe_commutes _ _

/-- The squares of the wide combination of links of the size `b`. -/
theorem linkSq_wide_le (hK : ∀ μ, k μ ≤ K) (hl : 0 < l)
    (bw : ∀ j μ, ∀ y ∈ links k μ, ‖w j μ y‖ ≤ b) :
    linkSq k (wide l w) ≤ 4 * (K : ℝ) ^ 4 * (2 * b * (l⁻¹ + l)) ^ 2 := by
  have i0 := inv_pos.mpr hl
  refine le_trans ?_ (sum_links_const_le hK (sq_nonneg (2 * b * (l⁻¹ + l))))
  refine sum_le_sum fun μ _ ↦ sum_le_sum fun y hy ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖l⁻¹ • (w 0 μ y - w 1 μ y) + l • (w 0 μ y - w 2 μ y)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg i0.le, Real.norm_of_nonneg hl.le]
  have a1 := norm_sub_le (w 0 μ y) (w 1 μ y)
  have a2 := norm_sub_le (w 0 μ y) (w 2 μ y)
  have a3 := bw 0 μ y hy
  have a4 : ‖w 0 μ y - w 1 μ y‖ ≤ 2 * b := by linarith only [a1, a3, bw 1 μ y hy]
  have a5 : ‖w 0 μ y - w 2 μ y‖ ≤ 2 * b := by linarith only [a2, a3, bw 2 μ y hy]
  have a6 := mul_le_mul_of_nonneg_left a4 i0.le
  have a7 := mul_le_mul_of_nonneg_left a5 hl.le
  linarith only [a6, a7]

/-- A frame at one site of the box against its fourth powers. -/
theorem sq_norm_le_siteFour (z : Pt → ℍ) {y : Pt} (hy : y ∈ sites k) :
    ‖z y‖ ^ 2 ≤ siteFour k z := by
  have h1 : ‖z y‖ ^ 4 ≤ ∑ y ∈ sites k, ‖z y‖ ^ 4 :=
    single_le_sum (f := fun y ↦ ‖z y‖ ^ 4) (fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) hy
  have h2 := Real.sqrt_le_sqrt h1
  have h3 : ‖z y‖ ^ 4 = (‖z y‖ ^ 2) ^ 2 := by ring
  rwa [h3, Real.sqrt_sq (sq_nonneg _)] at h2

/-- The size of the frames of the trial. -/
def trialSize (K : ℕ) (c b : ℝ) : ℝ := 2400 * (K : ℝ) ^ 4 * ((c + 2) * b)

/-- The numbers of the sizes of the trial. -/
theorem trial_numbers (hK1 : 1 ≤ K) (hc : 1 ≤ c) (b0 : 0 ≤ b) :
    164 * (K : ℝ) ^ 2 * b + 3 * (768 * (K : ℝ) ^ 4 * ((c + 2) * b)) ≤ trialSize K c b ∧
      b ≤ trialSize K c b ∧ 768 * (K : ℝ) ^ 4 * ((c + 2) * b) ≤ trialSize K c b := by
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have h1 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ K1 (by norm_num)
  have h2 : (1 : ℝ) ≤ (K : ℝ) ^ 4 := one_le_pow₀ K1
  have h3 : 3 * b ≤ (c + 2) * b := mul_le_mul_of_nonneg_right (by linarith only [hc]) b0
  have h4 : 0 ≤ (c + 2) * b := by linarith only [h3, b0]
  have h5 := mul_le_mul_of_nonneg_right h1 b0
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 4)
  have h7 := mul_le_mul_of_nonneg_right h2 h4
  have h8 := mul_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 4) h4
  unfold trialSize
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h5, h6, h8]
  · linarith only [h3, h7, h8, b0]
  · linarith only [h8]

/-- **THE LEAST ENERGIES OF THE FRAMES OF A CUBE OVER THE FOUR POINTS OF A PARALLELOGRAM.** The
    links `W j p` have exponents that run over the four points of parallelograms, `χ j` is a least
    frame at each point and `h` one for the reference `p`. For every function `T` with the sum zero
    whose flat difference with the wide combination of the links has at most the squares of that
    combination, the alternating sum of the least energies is at most half the squares of this flat
    difference, up to a multiple of `S` times the squares of the wide links, the squares of the thin
    ones and the third power of the sizes. -/
theorem cross_least_le (hc : 1 ≤ c) (hl : 0 < l) (S0 : 0 ≤ S) (S1 : S ≤ 1 / 130000) (hn : 0 < n)
    (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n) (hK : ∀ μ, k μ ≤ K) (b0 : 0 ≤ b)
    (small : trialSize K c b ≤ 1) (hp : UnitLinks p) (hh : UnitFrame h) (hS : size k p ≤ S ^ 2)
    (hS' : size k (turn h p) ≤ S ^ 2) (hlh : LeastFrame k (turn h p))
    (hW1 : ∀ j μ y, ‖W j μ y‖ = 1) (hW : ∀ j μ, ∀ y ∈ links k μ, Letter c (w j μ y) (W j μ y))
    (pw : ∀ μ, ∀ y ∈ links k μ, (cross fun j ↦ w j μ y) = 0)
    (bw : ∀ j μ, ∀ y ∈ links k μ, ‖w j μ y‖ ≤ b) (hχ : ∀ j, UnitFrame (χ j))
    (hlχ : ∀ j, LeastFrame k (turn (χ j) fun ν x ↦ W j ν x * p ν x))
    (hsχ : ∀ j, size k (turn (χ j) fun ν x ↦ W j ν x * p ν x) ≤ 1 / 6656)
    (hTr : ∀ y, (T y).re = 0) (hTo : ∀ y, y ∉ sites k → T y = 0)
    (hT0 : ∑ y ∈ sites k, T y = 0)
    (hTf : linkSq k (flatDiff (wide l w) T) ≤ linkSq k (wide l w)) :
    (cross fun j ↦ boxSum k (turn (χ j) fun ν x ↦ W j ν x * p ν x)) ≤
      1 / 2 * linkSq k (flatDiff (wide l w) T) + 260000 * S * linkSq k (wide l w) +
        linkSq k (thin l w) +
          32 * (K : ℝ) ^ 4 * ((c + 2) * (3 * trialSize K c b) ^ 3) := by
  have c0 : 0 ≤ c := zero_le_one.trans hc
  have hK1 : 1 ≤ K := by
    have h1 : (0 : ℝ) < k 0 := hn.trans_le (hk 0)
    exact (Nat.cast_pos.mp h1).trans_le (hK 0)
  have K0 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  obtain ⟨n1, n2, n3⟩ := trial_numbers hK1 hc b0
  obtain ⟨B, hB⟩ : ∃ B, B = trialSize K c b := ⟨_, rfl⟩
  rw [← hB] at small n1 n2 n3 ⊢
  have B0 : 0 ≤ B := b0.trans n2
  have i0 := inv_pos.mpr hl
  have a0 : 0 < l⁻¹ + l := add_pos i0 hl
  have uW : ∀ j, UnitLinks fun ν x ↦ W j ν x * p ν x := fun j ν x ↦ by
    rw [norm_mul, hW1, hp ν x, one_mul]
  have S2 : S ^ 2 ≤ 1 / 16640 := by
    have h1 := pow_le_pow_left₀ S0 S1 2
    refine h1.trans ?_
    norm_num
  have S3 : S ≤ 1 := S1.trans (by norm_num)
  have dW : ∀ j μ, ∀ y ∈ links k μ, ‖W j μ y * p μ y - p μ y‖ ≤ (c + 2) * b := fun j μ y hy ↦ by
    have h1 : W j μ y * p μ y - p μ y = (W j μ y - 1) * p μ y := by rw [sub_mul, one_mul]
    rw [h1, norm_mul, hp μ y, mul_one]
    exact (norm_letter_sub_one c0 (hW j μ y hy)).trans
      (mul_le_mul_of_nonneg_left (bw j μ y hy) (by linarith only [c0]))
  have cb0 : 0 ≤ (c + 2) * b := mul_nonneg (by linarith only [c0]) b0
  -- the letters of the least frames at the two middle points
  have hξ : ∀ j, ∃ ξ : Pt → ℍ, (∀ y, (ξ y).re = 0) ∧
      (∀ y, ‖ξ y‖ ≤ 768 * (K : ℝ) ^ 4 * ((c + 2) * b)) ∧ ∑ y ∈ sites k, ξ y = 0 ∧
        boxSum k (turn (fun y ↦ h y * arcOf (ξ y)) fun ν x ↦ W j ν x * p ν x) =
          boxSum k (turn (χ j) fun ν x ↦ W j ν x * p ν x) := fun j ↦
    exists_least_letters hn hk hk' hK cb0 hp (uW j) hh (hχ j) (dW j) hlh (hlχ j)
      (hS'.trans (S2.trans (by norm_num))) (hsχ j) (n3.trans small)
  choose ξ x1 x2 x3 x4 using hξ
  obtain ⟨z, hz⟩ : ∃ z : Fin 4 → Pt → ℍ, ∀ j y, z j y = h y * ξ j y * star (h y) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have z1 : ∀ j y, (z j y).re = 0 := fun j y ↦ by
    have h1 : star (ξ j y) = -ξ j y := Quaternion.star_eq_neg.mpr (x1 j y)
    refine Quaternion.star_eq_neg.mp ?_
    rw [hz, star_mul, star_mul, star_star, h1, neg_mul, mul_neg, mul_assoc]
  have z2 : ∀ j y, ‖z j y‖ ≤ 768 * (K : ℝ) ^ 4 * ((c + 2) * b) := fun j y ↦ by
    rw [hz, norm_mul, norm_mul, Quaternion.norm_star, hh y, one_mul, mul_one]
    exact x2 j y
  -- the size of the given function
  have Q0 := linkSq_nonneg k (wide l w)
  have T1 : incSum k T ≤ 4 * linkSq k (wide l w) := by
    have h1 := incSum_le_of_flat (k := k) (wide l w) T
    linarith only [h1, hTf]
  have T2 := siteFour_le_of_sum_zero hn hk hk' hT0
  have T3 : ∀ y, ‖T y‖ ≤ (l⁻¹ + l) * (164 * (K : ℝ) ^ 2 * b) := fun y ↦ by
    by_cases hy : y ∈ sites k
    · refine le_of_sq_le_sq ?_ (by positivity)
      have h1 := sq_norm_le_siteFour T hy
      have h2 := linkSq_wide_le (w := w) hK hl bw
      have h3 : 0 ≤ ((l⁻¹ + l) * ((K : ℝ) ^ 2 * b)) ^ 2 := sq_nonneg _
      calc ‖T y‖ ^ 2 ≤ 26624 * ((l⁻¹ + l) * ((K : ℝ) ^ 2 * b)) ^ 2 := by
            linarith only [h1, h2, T1, T2]
        _ ≤ ((l⁻¹ + l) * (164 * (K : ℝ) ^ 2 * b)) ^ 2 := by linarith only [h3]
    · rw [hTo y hy, norm_zero]
      positivity
  -- the frames of the trial
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = trial l T (z 1) (z 2) := ⟨_, rfl⟩
  have ζ1 : ∀ j y, (ζ j y).re = 0 := fun j y ↦ by
    rw [hζ]
    exact re_trial (hTr y) (z1 1 y) (z1 2 y) l j
  have ζ2 : ∀ j y, ‖ζ j y‖ ≤ B := fun j y ↦ by
    rw [hζ]
    exact (norm_trial_le hl (by positivity) (by positivity) (T3 y) (z2 1 y) (z2 2 y) j).trans n1
  have ζL : ∀ j y, Letter c (ζ j y) (arcOf (ζ j y)) := fun j y ↦
    letter_mono (letter_arcOf (ζ1 j y) ((ζ2 j y).trans small)) hc
  have uZ : ∀ j, UnitFrame fun y ↦ arcOf (ζ j y) * h y := fun j y ↦ by
    rw [norm_mul, (ζL j y).unit, hh y, one_mul]
  have ps : ∀ y, (cross fun j ↦ ζ j y) = 0 := fun y ↦ by
    have h1 := cross_trial l T (z 1) (z 2)
    rw [← hζ] at h1
    exact congrFun h1 y
  have main := (abs_le.mp (abs_cross_energy_le c0 hl.ne' S0 B0 hK hp hh hS' hW
    (Z := fun j y ↦ arcOf (ζ j y)) (fun j y _ ↦ ζL j y) pw (fun y _ ↦ ps y)
    (fun j μ y hy ↦ (bw j μ y hy).trans n2) fun j y _ ↦ ζ2 j y)).2
  have wT : wide l ζ = T := by
    rw [hζ]
    exact wide_trial hl T (z 1) (z 2)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = thin l ζ := ⟨_, rfl⟩
  have hY1 : ∀ y, Y y = ((l⁻¹ - l) / (l⁻¹ + l)) • T y -
      (2 / (l⁻¹ + l)) • (h y * (ξ 1 y - ξ 2 y) * star (h y)) := fun y ↦ by
    rw [hY, hζ, thin_trial hl]
    change ((l⁻¹ - l) / (l⁻¹ + l)) • T y - (2 / (l⁻¹ + l)) • (z 1 y - z 2 y) = _
    rw [hz, hz, mul_sub, sub_mul]
  have Y1 := siteFour_thin_le S0 S2 hn hk hk' hp hh hS hS' hT0
    (ξ := fun y ↦ ξ 1 y - ξ 2 y) (by rw [sum_sub_distrib, x3, x3, sub_zero])
    (thin_numbers hl).1 (thin l w) hY1
  rw [wT, ← hY] at main
  -- the energies of the trial against the least ones
  have t1 : ∀ j, (j = 1 ∨ j = 2) → boxSum k (turn (fun y ↦ arcOf (ζ j y) * h y)
      fun ν x ↦ W j ν x * p ν x) = boxSum k (turn (χ j) fun ν x ↦ W j ν x * p ν x) := by
    intro j hj
    rw [← x4 j]
    refine boxSum_congr_frame fun y _ ↦ ?_
    have h1 : ζ j y = h y * ξ j y * star (h y) := by
      rw [← hz, hζ]
      rcases hj with rfl | rfl
      · rfl
      · rfl
    rw [h1]
    exact arcOf_turn_mul (hh y) _
  have t2 : (cross fun j ↦ boxSum k (turn (χ j) fun ν x ↦ W j ν x * p ν x)) ≤
      cross fun j ↦ boxSum k (turn (fun y ↦ arcOf (ζ j y) * h y) fun ν x ↦ W j ν x * p ν x) := by
    unfold cross
    beta_reduce
    rw [t1 1 (Or.inl rfl), t1 2 (Or.inr rfl)]
    have h1 := boxSum_le_of_least (hχ 0) (hlχ 0) (uZ 0)
    have h2 := boxSum_le_of_least (hχ 3) (hlχ 3) (uZ 3)
    linarith only [h1, h2]
  refine t2.trans ?_
  -- the numbers
  have r1 := (abs_le.mp (abs_linkSq_rot_sub_le S0 S3 hp hS (wide l w) T)).2
  have D0 := linkSq_nonneg k (thin l w)
  have R0 := linkSq_nonneg k (rotDiff p (thin l w) Y)
  have F0 := linkSq_nonneg k (flatDiff (wide l w) T)
  have G0 := siteFour_nonneg k T
  have T4 : siteFour k T ≤ 1664 * linkSq k (wide l w) := by linarith only [T1, T2]
  unfold rotSize at main
  have m1 := mul_le_mul_of_nonneg_left hTf S0
  have m2 := mul_le_mul_of_nonneg_left T4 S0
  have m3 := mul_le_mul_of_nonneg_right S1 R0
  have m4 := mul_le_mul_of_nonneg_right S1 D0
  have m5 := mul_le_mul_of_nonneg_left Y1 S0
  have m6 := mul_le_mul_of_nonneg_left T1 S0
  have m7 := mul_nonneg S0 Q0
  have m8 := mul_le_mul_of_nonneg_left r1 S0
  have m9 := mul_le_mul_of_nonneg_right S1 (mul_nonneg S0 (add_nonneg F0 G0))
  linarith only [main, r1, m1, m2, m3, m4, m5, m6, m7, m8, m9, D0, R0]

end LeastFour

/-! ## Section 7. The energy above the least one over the four points of a parallelogram -/

section OneCube

variable {k : Pt} {K : ℕ} {S b c l n : ℝ} {p : LinkField} {φ h T : Pt → ℍ}
  {w W : Fin 4 → LinkField} {ζ Z χ : Fin 4 → Pt → ℍ}

/-- **THE ENERGY OF THE FRAMES OF A CUBE** from below, with the flat difference of the wide
    combination. -/
theorem cross_energy_ge (hc : 0 ≤ c) (hl : l ≠ 0) (S0 : 0 ≤ S) (S1 : S ≤ 1 / 130000) (b0 : 0 ≤ b)
    (hK : ∀ μ, k μ ≤ K) (hp : UnitLinks p) (hφ : UnitFrame φ) (hS : size k p ≤ S ^ 2)
    (hS' : size k (turn φ p) ≤ S ^ 2)
    (hW : ∀ j μ, ∀ y ∈ links k μ, Letter c (w j μ y) (W j μ y))
    (hZ : ∀ j, ∀ y ∈ sites k, Letter c (ζ j y) (Z j y))
    (pw : ∀ μ, ∀ y ∈ links k μ, (cross fun j ↦ w j μ y) = 0)
    (pz : ∀ y ∈ sites k, (cross fun j ↦ ζ j y) = 0)
    (bw : ∀ j μ, ∀ y ∈ links k μ, ‖w j μ y‖ ≤ b) (bz : ∀ j, ∀ y ∈ sites k, ‖ζ j y‖ ≤ b) :
    1 / 2 * linkSq k (flatDiff (wide l w) (wide l ζ)) -
        (15 * S * flatSize k (wide l w) (wide l ζ) + flatSize k (thin l w) (thin l ζ) +
          32 * (K : ℝ) ^ 4 * ((c + 2) * (3 * b) ^ 3)) ≤
      cross fun j ↦ boxSum k (turn (fun x ↦ Z j x * φ x) fun ν x ↦ W j ν x * p ν x) := by
  have main := (abs_le.mp (abs_cross_energy_le hc hl S0 b0 hK hp hφ hS' hW hZ pw pz bw bz)).1
  have S3 : S ≤ 1 := S1.trans (by norm_num)
  have r1 := abs_le.mp (abs_linkSq_rot_sub_le S0 S3 hp hS (wide l w) (wide l ζ))
  have r2 := abs_le.mp (abs_linkSq_rot_sub_le S0 S3 hp hS (thin l w) (thin l ζ))
  have a1 := linkSq_nonneg k (wide l w)
  have a2 := linkSq_nonneg k (thin l w)
  have a3 := linkSq_nonneg k (flatDiff (wide l w) (wide l ζ))
  have a4 := linkSq_nonneg k (flatDiff (thin l w) (thin l ζ))
  have a5 := siteFour_nonneg k (wide l ζ)
  have a6 := siteFour_nonneg k (thin l ζ)
  unfold rotSize at main
  unfold flatSize
  have m1 := mul_le_mul_of_nonneg_left r1.2 S0
  have m2 := mul_le_mul_of_nonneg_left r2.2 S0
  have m3 := mul_le_mul_of_nonneg_right S1 (mul_nonneg S0 (add_nonneg a3 a5))
  have m4 := mul_le_mul_of_nonneg_right S1 (mul_nonneg S0 (add_nonneg a4 a6))
  have m5 := mul_le_mul_of_nonneg_right S1 a4
  have m6 := mul_le_mul_of_nonneg_right S1 a6
  have m7 := mul_le_mul_of_nonneg_right S1 a2
  have m8 := mul_nonneg S0 a1
  have m9 := mul_nonneg S0 a3
  have m10 := mul_nonneg S0 a5
  linarith only [main, r1.1, r2.2, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, a2, a4, a6]

/-- **THE EXCESS OF THE FRAMES OF A CUBE OVER THE FOUR POINTS OF A PARALLELOGRAM.** The links and
    the frames of a cube run over four points round a reference `p` that is near the unit field and
    has a frame `φ` in which it is small. The excess is the energy of the links in the frames above
    the least energy of all frames. Its alternating sum over the four points is at least half the
    squares of the flat difference of the wide combination less those with any other imaginary
    function in the place of the frames, up to a multiple of `S` times the size of the wide
    combination, twice the size of the thin one and the third power of the sizes. -/
theorem one_cube (hc : 1 ≤ c) (hl : 0 < l) (S0 : 0 ≤ S) (S1 : S ≤ 1 / 130000) (hn : 0 < n)
    (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n) (hK : ∀ μ, k μ ≤ K) (b0 : 0 ≤ b)
    (small : trialSize K c b ≤ 1) (hp : UnitLinks p) (hφ : UnitFrame φ) (hh : UnitFrame h)
    (hS : size k p ≤ S ^ 2) (hSφ : size k (turn φ p) ≤ S ^ 2) (hSh : size k (turn h p) ≤ S ^ 2)
    (hlh : LeastFrame k (turn h p)) (hW1 : ∀ j μ y, ‖W j μ y‖ = 1)
    (hW : ∀ j μ, ∀ y ∈ links k μ, Letter c (w j μ y) (W j μ y))
    (hZ : ∀ j, ∀ y ∈ sites k, Letter c (ζ j y) (Z j y))
    (pw : ∀ μ, ∀ y ∈ links k μ, (cross fun j ↦ w j μ y) = 0)
    (pz : ∀ y ∈ sites k, (cross fun j ↦ ζ j y) = 0)
    (bw : ∀ j μ, ∀ y ∈ links k μ, ‖w j μ y‖ ≤ b) (bz : ∀ j, ∀ y ∈ sites k, ‖ζ j y‖ ≤ b)
    (hχ : ∀ j, UnitFrame (χ j)) (hlχ : ∀ j, LeastFrame k (turn (χ j) fun ν x ↦ W j ν x * p ν x))
    (hsχ : ∀ j, size k (turn (χ j) fun ν x ↦ W j ν x * p ν x) ≤ 1 / 6656)
    (hT : ∀ y ∈ sites k, (T y).re = 0) :
    1 / 2 * (linkSq k (flatDiff (wide l w) (wide l ζ)) - linkSq k (flatDiff (wide l w) T)) -
        (260015 * S * flatSize k (wide l w) (wide l ζ) +
          2 * flatSize k (thin l w) (thin l ζ) +
            64 * (K : ℝ) ^ 4 * ((c + 2) * (3 * trialSize K c b) ^ 3)) ≤
      cross fun j ↦ boxSum k (turn (fun x ↦ Z j x * φ x) fun ν x ↦ W j ν x * p ν x) -
        boxSum k (turn (χ j) fun ν x ↦ W j ν x * p ν x) := by
  classical
  have c0 : 0 ≤ c := zero_le_one.trans hc
  have k0 : ∀ μ, 0 < k μ := fun μ ↦ Nat.cast_pos.mp (hn.trans_le (hk μ))
  have hK1 : 1 ≤ K := (k0 0).trans_le (hK 0)
  obtain ⟨-, n2, -⟩ := trial_numbers hK1 hc b0
  -- the function of the comparison: less its mean, or zero
  obtain ⟨T₀, h1, h2, h3, h4, h5⟩ : ∃ T₀ : Pt → ℍ, (∀ y, (T₀ y).re = 0) ∧
      (∀ y, y ∉ sites k → T₀ y = 0) ∧ ∑ y ∈ sites k, T₀ y = 0 ∧
        linkSq k (flatDiff (wide l w) T₀) ≤ linkSq k (wide l w) ∧
          linkSq k (flatDiff (wide l w) T₀) ≤ linkSq k (flatDiff (wide l w) T) := by
    by_cases hF : linkSq k (flatDiff (wide l w) T) ≤ linkSq k (wide l w)
    · have hne : (sites k).Nonempty := ⟨fun _ ↦ 0, mem_sites.mpr k0⟩
      obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (#(sites k) : ℝ) := ⟨_, rfl⟩
      have N0 : N ≠ 0 := by
        rw [hN]
        exact Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'
      obtain ⟨q, hq⟩ : ∃ q : ℍ, q = N⁻¹ • ∑ y ∈ sites k, T y := ⟨_, rfl⟩
      have q0 : q.re = 0 := by
        refine Quaternion.star_eq_neg.mp ?_
        rw [hq, Quaternion.star_smul, star_sum, ← smul_neg, ← sum_neg_distrib]
        refine congrArg (N⁻¹ • ·) (sum_congr rfl fun y hy ↦ ?_)
        exact Quaternion.star_eq_neg.mpr (hT y hy)
      obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Pt → ℍ, ∀ y, T₀ y = if y ∈ sites k then T y - q else 0 :=
        ⟨_, fun _ ↦ rfl⟩
      have e1 : ∀ y ∈ sites k, T₀ y = T y - q := fun y hy ↦ by rw [hT₀, ite_eq_left hy]
      have e2 : linkSq k (flatDiff (wide l w) T₀) = linkSq k (flatDiff (wide l w) T) := by
        refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun y hy ↦ ?_
        have a1 : flatDiff (wide l w) T₀ μ y = flatDiff (wide l w) T μ y := by
          change wide l w μ y + T₀ (up y μ) - T₀ y = wide l w μ y + T (up y μ) - T y
          rw [e1 y (mem_links.mp hy).1, e1 _ (up_mem_sites hy)]
          abel
        rw [a1]
      refine ⟨T₀, fun y ↦ ?_, fun y hy ↦ by rw [hT₀, ite_eq_right hy], ?_, ?_, le_of_eq e2⟩
      · by_cases hy : y ∈ sites k
        · rw [e1 y hy, Quaternion.re_sub, hT y hy, q0, sub_zero]
        · rw [hT₀, ite_eq_right hy, Quaternion.re_zero]
      · rw [sum_congr rfl e1, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← hN, hq,
          smul_smul, mul_inv_cancel₀ N0, one_smul, sub_self]
      · rw [e2]
        exact hF
    · have e1 : flatDiff (wide l w) (fun _ ↦ 0) = wide l w := by
        funext μ y
        change wide l w μ y + 0 - 0 = wide l w μ y
        rw [add_zero, sub_zero]
      refine ⟨fun _ ↦ 0, fun _ ↦ Quaternion.re_zero, fun _ _ ↦ rfl, sum_const_zero, ?_, ?_⟩
      · rw [e1]
      · rw [e1]
        exact (not_le.mp hF).le
  have u1 := cross_least_le hc hl S0 S1 hn hk hk' hK b0 small hp hh hS hSh hlh hW1 hW pw bw hχ hlχ
    hsχ h1 h2 h3 h4
  have u2 := cross_energy_ge c0 hl.ne' S0 S1 b0 hK hp hφ hS hSφ hW hZ pw pz bw bz
  have u3 : (cross fun j ↦ boxSum k (turn (fun x ↦ Z j x * φ x) fun ν x ↦ W j ν x * p ν x) -
      boxSum k (turn (χ j) fun ν x ↦ W j ν x * p ν x)) =
        (cross fun j ↦ boxSum k (turn (fun x ↦ Z j x * φ x) fun ν x ↦ W j ν x * p ν x)) -
          cross fun j ↦ boxSum k (turn (χ j) fun ν x ↦ W j ν x * p ν x) := by
    unfold cross
    beta_reduce
    ring
  rw [u3]
  have u4 : (c + 2) * (3 * b) ^ 3 ≤ (c + 2) * (3 * trialSize K c b) ^ 3 := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3)
      (by linarith only [c0])
    linarith only [n2]
  have u5 := mul_le_mul_of_nonneg_left u4 (by positivity : (0 : ℝ) ≤ 32 * (K : ℝ) ^ 4)
  have a1 := linkSq_nonneg k (wide l w)
  have a2 := linkSq_nonneg k (thin l w)
  have a3 := linkSq_nonneg k (flatDiff (wide l w) (wide l ζ))
  have a4 := linkSq_nonneg k (flatDiff (thin l w) (thin l ζ))
  have a5 := siteFour_nonneg k (wide l ζ)
  have a6 := siteFour_nonneg k (thin l ζ)
  unfold flatSize at u2 ⊢
  have m1 := mul_nonneg S0 (add_nonneg a3 a5)
  linarith only [u1, u2, u5, h5, m1, a4, a6]

end OneCube

end

end Aperanton.TheFramesOfOneCubeOverTheFourPointsOfAParallelogram4D
