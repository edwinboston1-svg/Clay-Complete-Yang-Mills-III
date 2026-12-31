/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
import Aperanton.TheCertificateAndTheSizeOfALeastFrameOnABox4D
/-!
# Two pairs of fields and frames with parts swapped: the algebra of their energies

Namespace `Aperanton.TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D`.

## What it binds

Unit quaternions: the links of two fields of SU(2) and the frames of one block step for each of
them. `chord η x y` is the point at the part `η` of the way from `x` to `y`, and `part η x y` is the
same point pushed to the unit sphere: `x` with the part `η` of `y` swapped in. With `x` and `y`
exchanged it is the new point of the other pair. `noise m q` is the length of a mean `m` less its
component along `q` (root 2966). `frameSum s p q v h` is the sum over the links `s` of a cube of the
squared distances from the unit of the framed links `v` turned by a frame `h`. `w` stands for the
weight `η (1 - η)` below.

## What it proves

1. `sq_norm_chord`: the square of the length of a chord is one less `w` times the squared
   difference, for both new points.
2. `norm_word_part_le`, `norm_word_part_add_le`: THE WORDS. The product of new points is the mixture
   of the two old products up to `3/2 w s ^ 2` and the changes of `η` along the word, `s` the sum of
   the differences of the letters. In the sum of the two new words the terms of the first order
   cancel, and `(4 w + v / 2) s ^ 2` is left.
3. `gap_pair_le`: THE PLAQUETTES. The squared gaps of the two new fields add up to at most those of
   the old ones less `w` times the squared difference of the gaps, up to errors with `w` in front
   and a small number behind.
4. `noise_pair_le`: THE NOISES. The gain is `2 w` times `‖M₁‖ ‖M₂‖ - ⟪M₁, M₂⟫` of the two means.
5. `framed_pair_le`: A FRAMED LINK. The frames of a cube are swapped with one number `η` and the
   link with a number near it. The errors have the size `T` of the difference of the frames only in
   products with a difference that is small in the mean over the cube.
6. `excess_pair_le`: THE EXCESS OF THE FRAMES above the least ones, of the two new pairs against the
   two old ones; `sum_sq_lift_le` and `sum_sq_lift_sub_le` bound the frames that enter the errors.

## The proof

The two new points add up to the two old ones up to the second order. A plaquette is a polynomial of
the second order in its links, a noise is a convex function of a mean, and the excess of a frame is
the largest value of a linear function of the framed links, so it is convex as well. For the framed
link the second pair is turned until its frames are one; then the new link is a mixture of the two
old ones with quaternions on both sides whose own mixture is a real number.

## The row

Root 2961 has the certificate of a least frame of one field, root 2966 the noise that a coarse
plaquette costs. Here two pairs are compared at once, with no derivative and with frames that need
not be least ones.

## The constants at the values the hypotheses force

`w ≤ 1/4`. AGAINST THE QUANTITY IT STANDS BESIDE: the gain is `w` times a squared difference and the
errors are at most `42 w` times such squares, times a small number: a plaquette, a noise, a framed
link less one or a difference.

## The controls

`η = 0`: the new pairs are the old ones and all errors are zero. Equal pairs: no difference, no
error. The forged claim leaves the errors out of the plaquettes: random unit quaternions raise the
left side above the right one.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`chord`; `part`; `weight_nonneg`; `weight_le`; `inner_sub_self_of_unit`; `sq_norm_chord`;
`norm_chord_swap`; `norm_chord_le`; `one_sub_norm_chord_le`; `le_norm_chord`; `norm_part`;
`norm_unit_sub`; `word`; `word_zero`; `word_succ`; `gapSum`; `moveSum`; `gapSum_nonneg`;
`moveSum_nonneg`; `gapSum_swap`; `norm_word_of_unit`; `norm_word_sub_le`; `slipWord`;
`slipWord_zero`; `step_one`; `slipWord_succ`; `step_sum`; `norm_slipWord_le`;
`norm_slipWord_add_le`; `word_part`; `one_sub_norm_word_le`; `norm_word_pos`;
`norm_word_part_sub_le`; `norm_word_part_le`; `norm_word_part_add_le`; `sq_add_sq_swap`;
`sq_norm_units_sub_le`; `norm_four_le`; `norm_four_le'`; `part_mul_part`; `rest`; `rest'`;
`gap_chords_eq`; `gap_chords_eq'`; `rest_sub_rest`; `weight_near`; `norm_rest_le`;
`norm_rest_sub_le`; `one_sub_prod_four_le`; `sq_gap_part_le`; `gap4`; `norm_gap4_le`; `gap_numbers`;
`gap_pair_le`; `norm_add_le_of_half`; `norm_mix_le`; `inner_mix`; `half_le_norm`;
`sq_norm_dir_sub_le`; `norm_dir_sub_dir_le`; `noise_pair_le`; `chord_mul_left`; `chord_mul_right`;
`star_chord`; `star_mul_self_smul`; `mul_star_self_smul`; `star_sub_one_eq`; `framed_core`;
`chord_one_right`; `chord_one_left`; `framed_numbers`; `abs_sq_norm_sub_le`; `norm_framed_core_le`;
`divisor_numbers`; `star_part_mul`; `framed_chord_eq`; `norm_sub_frame_le`; `framed_end_numbers`;
`turned_pair_le`; `part_mul_left`; `part_mul_right`; `framed_pair_le`; `frameSum`; `lift`;
`sq_turn_eq`; `frameSum_eq`; `norm_lift_le`; `sum_sq_lift_le`; `excess_pair_le`;
`norm_lift_sub_lift`; `sum_sq_lift_sub_le`.

## The domain of the statements

Unit quaternions; words of every length; cubes given by any finite set of links with their ends.
-/

set_option autoImplicit false

namespace Aperanton.TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (noise)
open Aperanton.LeastFramesOnABox4D (mul_star_of_unit star_mul_of_unit)

/-! ## Section 1. The two new points -/

section Points

variable {x y : ℍ} {η : ℝ}

/-- **(1) `chord`.** The point at the part `η` of the way from `x` to `y`. -/
def chord (η : ℝ) (x y : ℍ) : ℍ := x - η • (x - y)

/-- **(1) `part`.** The same point pushed to the unit sphere: `x` with the part `η` of `y` swapped
    in. -/
def part (η : ℝ) (x y : ℍ) : ℍ := ‖chord η x y‖⁻¹ • chord η x y

theorem weight_nonneg (h0 : 0 ≤ η) (h1 : η ≤ 1) : 0 ≤ η * (1 - η) :=
  mul_nonneg h0 (sub_nonneg.mpr h1)

theorem weight_le (η : ℝ) : η * (1 - η) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (η - 1 / 2)]

theorem inner_sub_self_of_unit (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    inner ℝ x (x - y) = ‖x - y‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real x (x - y)
  rw [sub_sub_cancel, hx, hy, one_pow] at h
  linarith

/-- **(1) `sq_norm_chord`.** The square of the length of a chord of the unit sphere. -/
theorem sq_norm_chord (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (η : ℝ) :
    ‖chord η x y‖ ^ 2 = 1 - η * (1 - η) * ‖x - y‖ ^ 2 := by
  unfold chord
  rw [norm_sub_sq_real, real_inner_smul_right, inner_sub_self_of_unit hx hy, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, hx]
  ring

/-- **(1) `norm_chord_swap`.** Both new points have the same divisor. -/
theorem norm_chord_swap (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (η : ℝ) :
    ‖chord η y x‖ = ‖chord η x y‖ := by
  have h1 := sq_norm_chord hy hx η
  rw [norm_sub_rev y x, ← sq_norm_chord hx hy η] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

theorem norm_chord_le (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ‖chord η x y‖ ≤ 1 := by
  have h2 := mul_nonneg (weight_nonneg h0 h1) (sq_nonneg ‖x - y‖)
  have h3 : ‖chord η x y‖ ^ 2 ≤ 1 ^ 2 := by
    rw [sq_norm_chord hx hy η, one_pow]
    linarith
  exact le_of_sq_le_sq h3 zero_le_one

theorem one_sub_norm_chord_le (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    1 - ‖chord η x y‖ ≤ η * (1 - η) * ‖x - y‖ ^ 2 := by
  have h := sq_norm_chord hx hy η
  have h2 := norm_chord_le hx hy h0 h1
  nlinarith [mul_nonneg (norm_nonneg (chord η x y)) (sub_nonneg.mpr h2)]

/-- Two unit quaternions at a distance of at most one: the chord has at least the length `3/4`. -/
theorem le_norm_chord (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (h : ‖x - y‖ ≤ 1) : 3 / 4 ≤ ‖chord η x y‖ := by
  have h2 := one_sub_norm_chord_le hx hy h0 h1
  have h3 : ‖x - y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  have h4 := mul_le_mul (weight_le η) h3 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith

theorem norm_part (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) (h : ‖x - y‖ ≤ 1) :
    ‖part η x y‖ = 1 := by
  have h2 : 0 < ‖chord η x y‖ := lt_of_lt_of_le (by norm_num) (le_norm_chord hx hy h0 h1 h)
  unfold part
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2.ne']

/-- **(1) `norm_unit_sub`.** Pushing a quaternion of length at most one to the unit sphere moves it
    by the length that it lacks. -/
theorem norm_unit_sub {z : ℍ} (h0 : 0 < ‖z‖) (h1 : ‖z‖ ≤ 1) : ‖‖z‖⁻¹ • z - z‖ = 1 - ‖z‖ := by
  have h2 : ‖z‖⁻¹ • z - z = (‖z‖⁻¹ - 1) • z := by rw [sub_smul, one_smul]
  have h3 : 0 ≤ ‖z‖⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ h0).mpr h1)
  rw [h2, norm_smul, Real.norm_of_nonneg h3, sub_mul, inv_mul_cancel₀ h0.ne', one_mul]

end Points

/-! ## Section 2. Words -/

section Words

/-- **(2) `word`.** The product of the first `n` letters. -/
def word (f : ℕ → ℍ) (n : ℕ) : ℍ := ((List.range n).map f).prod

theorem word_zero (f : ℕ → ℍ) : word f 0 = 1 := rfl

theorem word_succ (f : ℕ → ℍ) (n : ℕ) : word f (n + 1) = word f n * f n :=
  List.prod_range_succ f n

/-- **(2) `gapSum`.** The sum of the differences of the first `n` letters of two words. -/
def gapSum (x y : ℕ → ℍ) (n : ℕ) : ℝ := ∑ j ∈ range n, ‖x j - y j‖

/-- **(2) `moveSum`.** The sum of the changes of the parts along a word. -/
def moveSum (η : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, |η (j + 1) - η j|

theorem gapSum_nonneg (x y : ℕ → ℍ) (n : ℕ) : 0 ≤ gapSum x y n :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

theorem moveSum_nonneg (η : ℕ → ℝ) (n : ℕ) : 0 ≤ moveSum η n :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem gapSum_swap (x y : ℕ → ℍ) (n : ℕ) : gapSum y x n = gapSum x y n :=
  sum_congr rfl fun _ _ ↦ norm_sub_rev _ _

variable {x y : ℕ → ℍ} {η : ℕ → ℝ} {w : ℝ}

theorem norm_word_of_unit {f : ℕ → ℍ} (n : ℕ) (h : ∀ j < n, ‖f j‖ = 1) : ‖word f n‖ = 1 := by
  induction n with
  | zero => rw [word_zero, norm_one]
  | succ n ih =>
    rw [word_succ, norm_mul, ih fun j hj ↦ h j (by omega), h n (by omega), mul_one]

theorem norm_word_sub_le (n : ℕ) (hx : ∀ j < n, ‖x j‖ = 1) (hy : ∀ j < n, ‖y j‖ = 1) :
    ‖word x n - word y n‖ ≤ gapSum x y n := by
  induction n with
  | zero =>
    rw [word_zero, word_zero, sub_self, norm_zero]
    exact gapSum_nonneg x y 0
  | succ n ih =>
    have h1 := ih (fun j hj ↦ hx j (by omega)) fun j hj ↦ hy j (by omega)
    have h2 : word x (n + 1) - word y (n + 1) =
        (word x n - word y n) * x n + word y n * (x n - y n) := by
      rw [word_succ, word_succ, sub_mul, mul_sub]
      abel
    have h3 : gapSum x y (n + 1) = gapSum x y n + ‖x n - y n‖ := sum_range_succ _ _
    rw [h2, h3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, hx n (by omega), mul_one]
      exact h1
    · rw [norm_mul, norm_word_of_unit n fun j hj ↦ hy j (by omega), one_mul]

/-- **(2) `slipWord`.** The word of the chords less the mixture of the two words. -/
def slipWord (η : ℕ → ℝ) (x y : ℕ → ℍ) (n : ℕ) : ℍ :=
  word (fun j ↦ chord (η j) (x j) (y j)) n - (1 - η n) • word x n - η n • word y n

theorem slipWord_zero (η : ℕ → ℝ) (x y : ℕ → ℍ) : slipWord η x y 0 = 0 := by
  unfold slipWord
  rw [word_zero, word_zero, word_zero]
  module

/-- One letter more: the algebra. -/
theorem step_one (C P Q x y : ℍ) (η η' : ℝ) :
    C * chord η x y - (1 - η') • (P * x) - η' • (Q * y) =
      (C - (1 - η) • P - η • Q) * chord η x y - (η * (1 - η)) • ((P - Q) * (x - y)) +
        (η' - η) • (P * x - Q * y) := by
  simp only [chord, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
  module

theorem slipWord_succ (η : ℕ → ℝ) (x y : ℕ → ℍ) (n : ℕ) :
    slipWord η x y (n + 1) = slipWord η x y n * chord (η n) (x n) (y n) -
      (η n * (1 - η n)) • ((word x n - word y n) * (x n - y n)) +
        (η (n + 1) - η n) • (word x (n + 1) - word y (n + 1)) := by
  unfold slipWord
  rw [word_succ, word_succ x, word_succ y]
  exact step_one _ _ _ _ _ _ _

/-- One letter more in the sum of the two slips: the changes of the parts cancel. -/
theorem step_sum (E₁ E₂ P Q P' Q' x y : ℍ) (η v : ℝ) :
    E₁ * chord η x y - (η * (1 - η)) • ((P - Q) * (x - y)) + v • (P' - Q') +
        (E₂ * chord η y x - (η * (1 - η)) • ((Q - P) * (y - x)) + v • (Q' - P')) =
      (1 / 2 : ℝ) • ((E₁ + E₂) * (x + y)) + ((1 - 2 * η) / 2) • ((E₁ - E₂) * (x - y)) -
        (2 * (η * (1 - η))) • ((P - Q) * (x - y)) := by
  simp only [chord, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_sub, smul_add]
  module

/-- **(2) `norm_slipWord_le`.** The slip of a word is of the second order, up to the changes of the
    parts along the word. The second bound is linear, for words with a large sum of differences. -/
theorem norm_slipWord_le (hw : 0 ≤ w) (n : ℕ) (hx : ∀ j < n, ‖x j‖ = 1)
    (hy : ∀ j < n, ‖y j‖ = 1) (h0 : ∀ j ≤ n, 0 ≤ η j) (h1 : ∀ j ≤ n, η j ≤ 1)
    (hη : ∀ j ≤ n, η j * (1 - η j) ≤ w) :
    ‖slipWord η x y n‖ ≤ w * gapSum x y n ^ 2 / 2 + moveSum η n * gapSum x y n ∧
      ‖slipWord η x y n‖ ≤ (2 * w + moveSum η n) * gapSum x y n := by
  induction n with
  | zero =>
    have hs : gapSum x y 0 = 0 := sum_range_zero _
    rw [slipWord_zero, norm_zero, hs]
    constructor <;> (refine le_of_eq ?_; ring)
  | succ n ih =>
    have hx' : ∀ j < n, ‖x j‖ = 1 := fun j hj ↦ hx j (by omega)
    have hy' : ∀ j < n, ‖y j‖ = 1 := fun j hj ↦ hy j (by omega)
    obtain ⟨i1, i2⟩ := ih hx' hy' (fun j hj ↦ h0 j (by omega)) (fun j hj ↦ h1 j (by omega))
      fun j hj ↦ hη j (by omega)
    have hs : gapSum x y (n + 1) = gapSum x y n + ‖x n - y n‖ := sum_range_succ _ _
    have hm : moveSum η (n + 1) = moveSum η n + |η (n + 1) - η n| := sum_range_succ _ _
    have hc : ‖chord (η n) (x n) (y n)‖ ≤ 1 :=
      norm_chord_le (hx n (by omega)) (hy n (by omega)) (h0 n (by omega)) (h1 n (by omega))
    have hpq := norm_word_sub_le n hx' hy'
    have hpq2 : ‖word x n - word y n‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_word_of_unit n hx', norm_word_of_unit n hy']
      norm_num
    have hnext := norm_word_sub_le (n + 1) hx hy
    rw [hs] at hnext
    have hw0 := weight_nonneg (h0 n (by omega)) (h1 n (by omega))
    have hE : ‖slipWord η x y (n + 1)‖ ≤ ‖slipWord η x y n‖ +
        w * (‖word x n - word y n‖ * ‖x n - y n‖) +
          |η (n + 1) - η n| * (gapSum x y n + ‖x n - y n‖) := by
      rw [slipWord_succ]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans (le_of_eq (mul_one _))
      · rw [norm_smul, Real.norm_of_nonneg hw0, norm_mul]
        exact mul_le_mul_of_nonneg_right (hη n (by omega))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hnext (abs_nonneg _)
    have m0 := moveSum_nonneg η n
    have d0 := norm_nonneg (x n - y n)
    have j1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpq d0) hw
    have j2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpq2 d0) hw
    rw [hs, hm]
    constructor
    · nlinarith [mul_nonneg hw (sq_nonneg ‖x n - y n‖), mul_nonneg m0 d0]
    · nlinarith [mul_nonneg m0 d0]

/-- **(2) `norm_slipWord_add_le`.** THE TWO SLIPS TOGETHER are of the second order with the weight
    in front, whatever the sum of the differences is. -/
theorem norm_slipWord_add_le (hw : 0 ≤ w) (n : ℕ) (hx : ∀ j < n, ‖x j‖ = 1)
    (hy : ∀ j < n, ‖y j‖ = 1) (h0 : ∀ j ≤ n, 0 ≤ η j) (h1 : ∀ j ≤ n, η j ≤ 1)
    (hη : ∀ j ≤ n, η j * (1 - η j) ≤ w) :
    ‖slipWord η x y n + slipWord η y x n‖ ≤ (2 * w + moveSum η n / 2) * gapSum x y n ^ 2 := by
  induction n with
  | zero =>
    have hs : gapSum x y 0 = 0 := sum_range_zero _
    rw [slipWord_zero, slipWord_zero, add_zero, norm_zero, hs]
    refine le_of_eq ?_
    ring
  | succ n ih =>
    have hx' : ∀ j < n, ‖x j‖ = 1 := fun j hj ↦ hx j (by omega)
    have hy' : ∀ j < n, ‖y j‖ = 1 := fun j hj ↦ hy j (by omega)
    have h0' : ∀ j ≤ n, 0 ≤ η j := fun j hj ↦ h0 j (by omega)
    have h1' : ∀ j ≤ n, η j ≤ 1 := fun j hj ↦ h1 j (by omega)
    have hη' : ∀ j ≤ n, η j * (1 - η j) ≤ w := fun j hj ↦ hη j (by omega)
    have i0 := ih hx' hy' h0' h1' hη'
    have i1 := (norm_slipWord_le hw n hx' hy' h0' h1' hη').2
    have i2 := (norm_slipWord_le hw n hy' hx' h0' h1' hη').2
    rw [gapSum_swap] at i2
    have hs : gapSum x y (n + 1) = gapSum x y n + ‖x n - y n‖ := sum_range_succ _ _
    have hm : moveSum η (n + 1) = moveSum η n + |η (n + 1) - η n| := sum_range_succ _ _
    have hpq := norm_word_sub_le n hx' hy'
    have e0 := h0' n le_rfl
    have e1 := h1' n le_rfl
    have hw0 := weight_nonneg e0 e1
    have d0 := norm_nonneg (x n - y n)
    have hE : ‖slipWord η x y (n + 1) + slipWord η y x (n + 1)‖ ≤
        ‖slipWord η x y n + slipWord η y x n‖ +
          1 / 2 * ((‖slipWord η x y n‖ + ‖slipWord η y x n‖) * ‖x n - y n‖) +
            2 * (w * (‖word x n - word y n‖ * ‖x n - y n‖)) := by
      rw [slipWord_succ η x y, slipWord_succ η y x, step_sum]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · have h2 : ‖x n + y n‖ ≤ 2 := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [hx n (by omega), hy n (by omega)]
          norm_num
        rw [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (slipWord η x y n + slipWord η y x n))
        linarith
      · have h2 : ‖(1 - 2 * η n) / 2‖ ≤ 1 / 2 := by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        rw [norm_smul, norm_mul]
        exact mul_le_mul h2 (mul_le_mul_of_nonneg_right (norm_sub_le _ _) d0)
          (mul_nonneg (norm_nonneg _) d0) (by norm_num)
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hw0), norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hη' n le_rfl)
          (mul_nonneg (norm_nonneg _) d0)) zero_le_two
    have m0 := moveSum_nonneg η n
    have s0 := gapSum_nonneg x y n
    have v0 := abs_nonneg (η (n + 1) - η n)
    have j1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpq d0) hw
    have j2 := mul_le_mul_of_nonneg_right (add_le_add i1 i2) d0
    rw [hs, hm]
    nlinarith [mul_nonneg hw (sq_nonneg ‖x n - y n‖), mul_nonneg m0 (sq_nonneg ‖x n - y n‖),
      mul_nonneg v0 (sq_nonneg (gapSum x y n + ‖x n - y n‖))]

/-- **(2) `word_part`.** The word of the new points is the word of the chords pushed to the unit
    sphere. -/
theorem word_part (η : ℕ → ℝ) (x y : ℕ → ℍ) (n : ℕ) :
    word (fun j ↦ part (η j) (x j) (y j)) n =
      ‖word (fun j ↦ chord (η j) (x j) (y j)) n‖⁻¹ •
        word (fun j ↦ chord (η j) (x j) (y j)) n := by
  induction n with
  | zero => rw [word_zero, word_zero, norm_one, inv_one, one_smul]
  | succ n ih =>
    rw [word_succ, word_succ, ih, norm_mul, mul_inv]
    unfold part
    rw [smul_mul_smul_comm]

/-- The length that the word of the chords lacks. -/
theorem one_sub_norm_word_le (hw : 0 ≤ w) (n : ℕ) (hx : ∀ j < n, ‖x j‖ = 1)
    (hy : ∀ j < n, ‖y j‖ = 1) (h0 : ∀ j ≤ n, 0 ≤ η j) (h1 : ∀ j ≤ n, η j ≤ 1)
    (hη : ∀ j ≤ n, η j * (1 - η j) ≤ w) :
    ‖word (fun j ↦ chord (η j) (x j) (y j)) n‖ ≤ 1 ∧
      1 - ‖word (fun j ↦ chord (η j) (x j) (y j)) n‖ ≤ w * gapSum x y n ^ 2 := by
  induction n with
  | zero =>
    rw [word_zero, norm_one, sub_self]
    exact ⟨le_rfl, mul_nonneg hw (sq_nonneg _)⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih (fun j hj ↦ hx j (by omega)) (fun j hj ↦ hy j (by omega))
      (fun j hj ↦ h0 j (by omega)) (fun j hj ↦ h1 j (by omega)) fun j hj ↦ hη j (by omega)
    have hs : gapSum x y (n + 1) = gapSum x y n + ‖x n - y n‖ := sum_range_succ _ _
    have hc := norm_chord_le (hx n (by omega)) (hy n (by omega)) (h0 n (by omega))
      (h1 n (by omega))
    have hc' := one_sub_norm_chord_le (hx n (by omega)) (hy n (by omega)) (h0 n (by omega))
      (h1 n (by omega))
    have hη' := mul_le_mul_of_nonneg_right (hη n (by omega)) (sq_nonneg ‖x n - y n‖)
    have c0 := norm_nonneg (chord (η n) (x n) (y n))
    have p0 := norm_nonneg (word (fun j ↦ chord (η j) (x j) (y j)) n)
    have s0 := mul_nonneg hw (mul_nonneg (gapSum_nonneg x y n) (norm_nonneg (x n - y n)))
    rw [word_succ, norm_mul, hs]
    constructor
    · exact (mul_le_mul i1 hc c0 zero_le_one).trans (le_of_eq (mul_one _))
    · nlinarith [mul_nonneg (sub_nonneg.mpr i1) (sub_nonneg.mpr hc)]

theorem norm_word_pos (n : ℕ) (hx : ∀ j < n, ‖x j‖ = 1) (hy : ∀ j < n, ‖y j‖ = 1)
    (h0 : ∀ j ≤ n, 0 ≤ η j) (h1 : ∀ j ≤ n, η j ≤ 1) (hd : ∀ j < n, ‖x j - y j‖ ≤ 1) :
    0 < ‖word (fun j ↦ chord (η j) (x j) (y j)) n‖ := by
  induction n with
  | zero =>
    rw [word_zero, norm_one]
    exact zero_lt_one
  | succ n ih =>
    rw [word_succ, norm_mul]
    refine mul_pos (ih (fun j hj ↦ hx j (by omega)) (fun j hj ↦ hy j (by omega))
      (fun j hj ↦ h0 j (by omega)) (fun j hj ↦ h1 j (by omega)) fun j hj ↦ hd j (by omega)) ?_
    exact lt_of_lt_of_le (by norm_num) (le_norm_chord (hx n (by omega)) (hy n (by omega))
      (h0 n (by omega)) (h1 n (by omega)) (hd n (by omega)))

/-- The word of the new points against the word of the chords. -/
theorem norm_word_part_sub_le (hw : 0 ≤ w) (n : ℕ) (hx : ∀ j < n, ‖x j‖ = 1)
    (hy : ∀ j < n, ‖y j‖ = 1) (h0 : ∀ j ≤ n, 0 ≤ η j) (h1 : ∀ j ≤ n, η j ≤ 1)
    (hη : ∀ j ≤ n, η j * (1 - η j) ≤ w) (hd : ∀ j < n, ‖x j - y j‖ ≤ 1) :
    ‖word (fun j ↦ part (η j) (x j) (y j)) n - word (fun j ↦ chord (η j) (x j) (y j)) n‖ ≤
      w * gapSum x y n ^ 2 := by
  obtain ⟨i1, i2⟩ := one_sub_norm_word_le hw n hx hy h0 h1 hη
  rw [word_part, norm_unit_sub (norm_word_pos n hx hy h0 h1 hd) i1]
  exact i2

/-- **(2) `norm_word_part_le`.** ONE NEW WORD against the mixture of the two old ones. -/
theorem norm_word_part_le (hw : 0 ≤ w) (n : ℕ) (hx : ∀ j < n, ‖x j‖ = 1)
    (hy : ∀ j < n, ‖y j‖ = 1) (h0 : ∀ j ≤ n, 0 ≤ η j) (h1 : ∀ j ≤ n, η j ≤ 1)
    (hη : ∀ j ≤ n, η j * (1 - η j) ≤ w) (hd : ∀ j < n, ‖x j - y j‖ ≤ 1) :
    ‖word (fun j ↦ part (η j) (x j) (y j)) n - (1 - η n) • word x n - η n • word y n‖ ≤
      3 / 2 * (w * gapSum x y n ^ 2) + moveSum η n * gapSum x y n := by
  have h2 := norm_word_part_sub_le hw n hx hy h0 h1 hη hd
  have h3 := (norm_slipWord_le hw n hx hy h0 h1 hη).1
  have h4 : word (fun j ↦ part (η j) (x j) (y j)) n - (1 - η n) • word x n - η n • word y n =
      (word (fun j ↦ part (η j) (x j) (y j)) n - word (fun j ↦ chord (η j) (x j) (y j)) n) +
        slipWord η x y n := by
    unfold slipWord
    abel
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **(2) `norm_word_part_add_le`.** THE TWO NEW WORDS against the two old ones: only products of
    two differences are left, with the weight in front. -/
theorem norm_word_part_add_le (hw : 0 ≤ w) (n : ℕ) (hx : ∀ j < n, ‖x j‖ = 1)
    (hy : ∀ j < n, ‖y j‖ = 1) (h0 : ∀ j ≤ n, 0 ≤ η j) (h1 : ∀ j ≤ n, η j ≤ 1)
    (hη : ∀ j ≤ n, η j * (1 - η j) ≤ w) (hd : ∀ j < n, ‖x j - y j‖ ≤ 1) :
    ‖word (fun j ↦ part (η j) (x j) (y j)) n + word (fun j ↦ part (η j) (y j) (x j)) n -
      word x n - word y n‖ ≤ (4 * w + moveSum η n / 2) * gapSum x y n ^ 2 := by
  have hd' : ∀ j < n, ‖y j - x j‖ ≤ 1 := fun j hj ↦ by
    rw [norm_sub_rev]
    exact hd j hj
  have h2 := norm_word_part_sub_le hw n hx hy h0 h1 hη hd
  have h2' := norm_word_part_sub_le hw n hy hx h0 h1 hη hd'
  rw [gapSum_swap] at h2'
  have h3 := norm_slipWord_add_le hw n hx hy h0 h1 hη
  have h4 : word (fun j ↦ part (η j) (x j) (y j)) n + word (fun j ↦ part (η j) (y j) (x j)) n -
      word x n - word y n =
      (word (fun j ↦ part (η j) (x j) (y j)) n - word (fun j ↦ chord (η j) (x j) (y j)) n) +
        (word (fun j ↦ part (η j) (y j) (x j)) n - word (fun j ↦ chord (η j) (y j) (x j)) n) +
          (slipWord η x y n + slipWord η y x n) := by
    unfold slipWord
    module
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  have h5 := norm_add_le
    (word (fun j ↦ part (η j) (x j) (y j)) n - word (fun j ↦ chord (η j) (x j) (y j)) n)
    (word (fun j ↦ part (η j) (y j) (x j)) n - word (fun j ↦ chord (η j) (y j) (x j)) n)
  linarith

end Words

/-! ## Section 3. Plaquettes -/

section Plaquettes

/-- **(3) `sq_add_sq_swap`.** The squares of two vectors with a part swapped, and with two rests,
    exactly. -/
theorem sq_add_sq_swap (A B K K' : ℍ) (η : ℝ) :
    ‖A - η • (A - B) - K‖ ^ 2 + ‖B + η • (A - B) + K'‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * (η * (1 - η)) * ‖A - B‖ ^ 2 -
        2 * inner ℝ (A - η • (A - B)) (K - K') - 2 * ((1 - 2 * η) * inner ℝ (A - B) K') +
          ‖K‖ ^ 2 + ‖K'‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm A B, real_inner_comm A K, real_inner_comm A K',
    real_inner_comm B K, real_inner_comm B K']
  ring

/-- **(3) `sq_norm_units_sub_le`.** Two quaternions pushed to the unit sphere: the square of the
    distance times the two lengths is at most the square of the old distance. -/
theorem sq_norm_units_sub_le {u v : ℍ} (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 * (‖u‖ * ‖v‖) ≤ ‖u - v‖ ^ 2 := by
  have h1 : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 = 2 - 2 * (‖u‖⁻¹ * (‖v‖⁻¹ * inner ℝ u v)) := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      norm_inv, norm_norm, norm_inv, norm_norm, inv_mul_cancel₀ hu.ne', inv_mul_cancel₀ hv.ne']
    ring
  have h2 : ‖u‖⁻¹ * (‖v‖⁻¹ * inner ℝ u v) * (‖u‖ * ‖v‖) = inner ℝ u v := by
    have h3 : ‖u‖⁻¹ * (‖v‖⁻¹ * inner ℝ u v) * (‖u‖ * ‖v‖) =
        (‖u‖⁻¹ * ‖u‖) * (‖v‖⁻¹ * ‖v‖) * inner ℝ u v := by ring
    rw [h3, inv_mul_cancel₀ hu.ne', inv_mul_cancel₀ hv.ne', one_mul, one_mul]
  have h4 : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 * (‖u‖ * ‖v‖) =
      2 * (‖u‖ * ‖v‖) - 2 * inner ℝ u v := by
    rw [h1, sub_mul, mul_assoc 2 (‖u‖⁻¹ * (‖v‖⁻¹ * inner ℝ u v)), h2]
  rw [h4, norm_sub_sq_real]
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

theorem norm_four_le (x y z t : ℍ) : ‖x - y + z - t‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖t‖ :=
  (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)

theorem norm_four_le' (x y z t : ℍ) : ‖x - y - z + t‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖t‖ :=
  (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)

/-- The product of two new points is the product of the chords pushed to the unit sphere. -/
theorem part_mul_part (η θ : ℝ) (a a' b b' : ℍ) :
    part η a a' * part θ b b' =
      ‖chord η a a' * chord θ b b'‖⁻¹ • (chord η a a' * chord θ b b') := by
  unfold part
  rw [smul_mul_smul_comm, norm_mul, mul_inv]

/-- The rests of the first pair: the parts at the two ends of the plaquette differ, and a product of
    chords is not the chord of the products. -/
def rest (η ηb ηd : ℝ) (a a' b b' c c' d d' : ℍ) : ℍ :=
  (ηb - η) • (a * (b - b')) - (ηd - η) • (c * (d - d')) +
    (η * (1 - ηb)) • ((a - a') * (b - b')) - (η * (1 - ηd)) • ((c - c') * (d - d'))

/-- The rests of the second pair. -/
def rest' (η ηb ηd : ℝ) (a a' b b' c c' d d' : ℍ) : ℍ :=
  (ηb - η) • (a' * (b - b')) - (ηd - η) • (c' * (d - d')) -
    (η * (1 - ηb)) • ((a - a') * (b - b')) + (η * (1 - ηd)) • ((c - c') * (d - d'))

theorem gap_chords_eq (η ηb ηd : ℝ) (a a' b b' c c' d d' : ℍ) :
    chord η a a' * chord ηb b b' - chord η c c' * chord ηd d d' =
      (a * b - c * d) - η • ((a * b - c * d) - (a' * b' - c' * d')) -
        rest η ηb ηd a a' b b' c c' d d' := by
  simp only [chord, rest, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
  module

theorem gap_chords_eq' (η ηb ηd : ℝ) (a a' b b' c c' d d' : ℍ) :
    chord η a' a * chord ηb b' b - chord η c' c * chord ηd d' d =
      (a' * b' - c' * d') + η • ((a * b - c * d) - (a' * b' - c' * d')) +
        rest' η ηb ηd a a' b b' c c' d d' := by
  simp only [chord, rest', mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
  module

theorem rest_sub_rest (η ηb ηd : ℝ) (a a' b b' c c' d d' : ℍ) :
    rest η ηb ηd a a' b b' c c' d d' - rest' η ηb ηd a a' b b' c c' d d' =
      (η * (1 - ηb) + ηb * (1 - η)) • ((a - a') * (b - b')) -
        (η * (1 - ηd) + ηd * (1 - η)) • ((c - c') * (d - d')) := by
  simp only [rest, rest', mul_sub, sub_mul, smul_sub]
  module

/-- The parts at two neighbouring places: what a small difference means for the weights. -/
theorem weight_near {η θ κ : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hκ : κ ≤ 1)
    (h : |θ - η| ≤ κ * (η * (1 - η))) :
    |θ - η| ≤ η * (1 - η) ∧ η * (1 - θ) ≤ 2 * (η * (1 - η)) ∧
      θ * (1 - η) ≤ 2 * (η * (1 - η)) ∧ θ * (1 - θ) ≤ 2 * (η * (1 - η)) := by
  have hw := weight_nonneg h0 h1
  have h2 : |θ - η| ≤ η * (1 - η) :=
    h.trans ((mul_le_mul_of_nonneg_right hκ hw).trans (le_of_eq (one_mul _)))
  obtain ⟨h3, h4⟩ := abs_le.mp h2
  have h5 : 0 ≤ 1 - η := sub_nonneg.mpr h1
  refine ⟨h2, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg h0 (by linarith : 0 ≤ η * (1 - η) + (θ - η)), mul_nonneg hw h5]
  · nlinarith [mul_nonneg h5 (by linarith : 0 ≤ η * (1 - η) - (θ - η)), mul_nonneg hw h0]
  · nlinarith [sq_nonneg (θ - η), mul_nonneg h0 (by linarith : 0 ≤ η * (1 - η) + (θ - η)),
      mul_nonneg h5 (by linarith : 0 ≤ η * (1 - η) - (θ - η)), mul_nonneg hw h5,
      mul_nonneg hw h0]

/-- The size of the rests, for unit quaternions with differences of the size at most one. -/
theorem norm_rest_le {a a' b b' c c' d d' : ℍ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hc : ‖c‖ = 1)
    (hc' : ‖c'‖ = 1) {η ηb ηd κ : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (b1 : ηb ≤ 1) (d1 : ηd ≤ 1)
    (hκ1 : κ ≤ 1) (hb : |ηb - η| ≤ κ * (η * (1 - η))) (hd : |ηd - η| ≤ κ * (η * (1 - η))) {S : ℝ}
    (hS : ‖a - a'‖ ^ 2 + ‖b - b'‖ ^ 2 + ‖c - c'‖ ^ 2 + ‖d - d'‖ ^ 2 ≤ S) :
    ‖rest η ηb ηd a a' b b' c c' d d'‖ ≤ η * (1 - η) * (κ * (‖b - b'‖ + ‖d - d'‖) + S) ∧
      ‖rest' η ηb ηd a a' b b' c c' d d'‖ ≤
        η * (1 - η) * (κ * (‖b - b'‖ + ‖d - d'‖) + S) := by
  obtain ⟨-, m1, -, -⟩ := weight_near h0 h1 hκ1 hb
  obtain ⟨-, n1, -, -⟩ := weight_near h0 h1 hκ1 hd
  have hw := weight_nonneg h0 h1
  have m0 : 0 ≤ η * (1 - ηb) := mul_nonneg h0 (sub_nonneg.mpr b1)
  have n0 : 0 ≤ η * (1 - ηd) := mul_nonneg h0 (sub_nonneg.mpr d1)
  have p1 : ∀ p : ℍ, ‖p‖ = 1 → ‖(ηb - η) • (p * (b - b'))‖ ≤ κ * (η * (1 - η)) * ‖b - b'‖ :=
    fun p hp ↦ by
      rw [norm_smul, norm_mul, hp, one_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have p2 : ∀ p : ℍ, ‖p‖ = 1 → ‖(ηd - η) • (p * (d - d'))‖ ≤ κ * (η * (1 - η)) * ‖d - d'‖ :=
    fun p hp ↦ by
      rw [norm_smul, norm_mul, hp, one_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  have p3 : ‖(η * (1 - ηb)) • ((a - a') * (b - b'))‖ ≤
      2 * (η * (1 - η)) * (‖a - a'‖ * ‖b - b'‖) := by
    rw [norm_smul, Real.norm_of_nonneg m0, norm_mul]
    exact mul_le_mul_of_nonneg_right m1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have p4 : ‖(η * (1 - ηd)) • ((c - c') * (d - d'))‖ ≤
      2 * (η * (1 - η)) * (‖c - c'‖ * ‖d - d'‖) := by
    rw [norm_smul, Real.norm_of_nonneg n0, norm_mul]
    exact mul_le_mul_of_nonneg_right n1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h5 : 2 * (‖a - a'‖ * ‖b - b'‖) + 2 * (‖c - c'‖ * ‖d - d'‖) ≤ S := by
    nlinarith [sq_nonneg (‖a - a'‖ - ‖b - b'‖), sq_nonneg (‖c - c'‖ - ‖d - d'‖)]
  have h6 := mul_le_mul_of_nonneg_left h5 hw
  constructor
  · unfold rest
    refine (norm_four_le _ _ _ _).trans ?_
    linarith [p1 a ha, p2 c hc]
  · unfold rest'
    refine (norm_four_le' _ _ _ _).trans ?_
    linarith [p1 a' ha', p2 c' hc']

theorem norm_rest_sub_le {a a' b b' c c' d d' : ℍ} {η ηb ηd κ : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (b0 : 0 ≤ ηb) (b1 : ηb ≤ 1) (d0 : 0 ≤ ηd) (d1 : ηd ≤ 1) (hκ1 : κ ≤ 1)
    (hb : |ηb - η| ≤ κ * (η * (1 - η))) (hd : |ηd - η| ≤ κ * (η * (1 - η))) {S : ℝ}
    (hS : ‖a - a'‖ ^ 2 + ‖b - b'‖ ^ 2 + ‖c - c'‖ ^ 2 + ‖d - d'‖ ^ 2 ≤ S) :
    ‖rest η ηb ηd a a' b b' c c' d d' - rest' η ηb ηd a a' b b' c c' d d'‖ ≤
      2 * (η * (1 - η)) * S := by
  obtain ⟨-, m1, m2, -⟩ := weight_near h0 h1 hκ1 hb
  obtain ⟨-, n1, n2, -⟩ := weight_near h0 h1 hκ1 hd
  have hw := weight_nonneg h0 h1
  have m0 : 0 ≤ η * (1 - ηb) + ηb * (1 - η) :=
    add_nonneg (mul_nonneg h0 (sub_nonneg.mpr b1)) (mul_nonneg b0 (sub_nonneg.mpr h1))
  have n0 : 0 ≤ η * (1 - ηd) + ηd * (1 - η) :=
    add_nonneg (mul_nonneg h0 (sub_nonneg.mpr d1)) (mul_nonneg d0 (sub_nonneg.mpr h1))
  have p3 : ‖(η * (1 - ηb) + ηb * (1 - η)) • ((a - a') * (b - b'))‖ ≤
      4 * (η * (1 - η)) * (‖a - a'‖ * ‖b - b'‖) := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg m0]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have p4 : ‖(η * (1 - ηd) + ηd * (1 - η)) • ((c - c') * (d - d'))‖ ≤
      4 * (η * (1 - η)) * (‖c - c'‖ * ‖d - d'‖) := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg n0]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h5 : 2 * (‖a - a'‖ * ‖b - b'‖) + 2 * (‖c - c'‖ * ‖d - d'‖) ≤ S := by
    nlinarith [sq_nonneg (‖a - a'‖ - ‖b - b'‖), sq_nonneg (‖c - c'‖ - ‖d - d'‖)]
  have h6 := mul_le_mul_of_nonneg_left h5 hw
  rw [rest_sub_rest]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- Four numbers between zero and one: what their product lacks is at most the sum of what they
    lack. -/
theorem one_sub_prod_four_le {p q r s : ℝ} (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (r1 : r ≤ 1)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    1 - p * q * (r * s) ≤ (1 - p) + (1 - q) + (1 - r) + (1 - s) := by
  have h1 : 1 - p * q ≤ (1 - p) + (1 - q) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr q1)]
  have h2 : 1 - r * s ≤ (1 - r) + (1 - s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr s1)]
  have h3 : p * q ≤ 1 := (mul_le_of_le_one_left q0 p1).trans q1
  have h4 : r * s ≤ 1 := (mul_le_of_le_one_left s0 r1).trans s1
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)]

/-- One pair: the squared gap of the new points against the squared gap of the chords. -/
theorem sq_gap_part_le {a a' b b' c c' d d' : ℍ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hb : ‖b‖ = 1)
    (hb' : ‖b'‖ = 1) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) (hd : ‖d‖ = 1) (hd' : ‖d'‖ = 1)
    {η ηb ηd κ : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (b0 : 0 ≤ ηb) (b1 : ηb ≤ 1) (d0 : 0 ≤ ηd)
    (d1 : ηd ≤ 1) (hκ1 : κ ≤ 1) (kb : |ηb - η| ≤ κ * (η * (1 - η)))
    (kd : |ηd - η| ≤ κ * (η * (1 - η))) {S : ℝ}
    (hS : ‖a - a'‖ ^ 2 + ‖b - b'‖ ^ 2 + ‖c - c'‖ ^ 2 + ‖d - d'‖ ^ 2 ≤ S) (hS1 : S ≤ 1) :
    ‖part η a a' * part ηb b b' - part η c c' * part ηd d d'‖ ^ 2 ≤
        ‖chord η a a' * chord ηb b b' - chord η c c' * chord ηd d d'‖ ^ 2 *
          (1 + 4 * (η * (1 - η) * S)) ∧
      ‖chord η a a' * chord ηb b b' - chord η c c' * chord ηd d d'‖ ≤ 2 := by
  obtain ⟨-, -, -, m3⟩ := weight_near h0 h1 hκ1 kb
  obtain ⟨-, -, -, n3⟩ := weight_near h0 h1 hκ1 kd
  have hw := weight_nonneg h0 h1
  have hw4 := weight_le η
  have qa := sq_nonneg ‖a - a'‖
  have qb := sq_nonneg ‖b - b'‖
  have qc := sq_nonneg ‖c - c'‖
  have qd := sq_nonneg ‖d - d'‖
  have hS0 : 0 ≤ S := by linarith
  have one : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ 1 → t ≤ 1 := fun t _ ht ↦
    le_of_sq_le_sq (by rw [one_pow]; exact ht) zero_le_one
  have ga : ‖a - a'‖ ≤ 1 := one _ (norm_nonneg _) (by linarith)
  have gb : ‖b - b'‖ ≤ 1 := one _ (norm_nonneg _) (by linarith)
  have gc : ‖c - c'‖ ≤ 1 := one _ (norm_nonneg _) (by linarith)
  have gd : ‖d - d'‖ ≤ 1 := one _ (norm_nonneg _) (by linarith)
  have la := norm_chord_le ha ha' h0 h1
  have lb := norm_chord_le hb hb' b0 b1
  have lc := norm_chord_le hc hc' h0 h1
  have ld := norm_chord_le hd hd' d0 d1
  have ea := one_sub_norm_chord_le ha ha' h0 h1
  have eb := one_sub_norm_chord_le hb hb' b0 b1
  have ec := one_sub_norm_chord_le hc hc' h0 h1
  have ed := one_sub_norm_chord_le hd hd' d0 d1
  have pa : 0 < ‖chord η a a'‖ := lt_of_lt_of_le (by norm_num) (le_norm_chord ha ha' h0 h1 ga)
  have pb : 0 < ‖chord ηb b b'‖ := lt_of_lt_of_le (by norm_num) (le_norm_chord hb hb' b0 b1 gb)
  have pc : 0 < ‖chord η c c'‖ := lt_of_lt_of_le (by norm_num) (le_norm_chord hc hc' h0 h1 gc)
  have pd : 0 < ‖chord ηd d d'‖ := lt_of_lt_of_le (by norm_num) (le_norm_chord hd hd' d0 d1 gd)
  have hu : 0 < ‖chord η a a' * chord ηb b b'‖ := by
    rw [norm_mul]
    exact mul_pos pa pb
  have hv : 0 < ‖chord η c c' * chord ηd d d'‖ := by
    rw [norm_mul]
    exact mul_pos pc pd
  have h2 := sq_norm_units_sub_le hu hv
  rw [← part_mul_part, ← part_mul_part, norm_mul (chord η a a'), norm_mul (chord η c c')] at h2
  have h3 := one_sub_prod_four_le la pb.le lb lc pd.le ld
  have m4 := mul_le_mul_of_nonneg_right m3 qb
  have n4 := mul_le_mul_of_nonneg_right n3 qd
  have h4 : 1 - 2 * (η * (1 - η) * S) ≤
      ‖chord η a a'‖ * ‖chord ηb b b'‖ * (‖chord η c c'‖ * ‖chord ηd d d'‖) := by
    have h5 := mul_le_mul_of_nonneg_left hS hw
    nlinarith [mul_nonneg hw qa, mul_nonneg hw qc]
  constructor
  · obtain ⟨X, hX⟩ : ∃ X, X =
        ‖part η a a' * part ηb b b' - part η c c' * part ηd d d'‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y =
        ‖chord η a a' * chord ηb b b' - chord η c c' * chord ηd d d'‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = η * (1 - η) * S := ⟨_, rfl⟩
    have t0 : 0 ≤ t := by
      rw [ht]
      exact mul_nonneg hw hS0
    have t1 : t ≤ 1 / 4 := by
      rw [ht]
      exact (mul_le_mul hw4 hS1 hS0 (by norm_num)).trans (le_of_eq (mul_one _))
    have X0 : 0 ≤ X := by
      rw [hX]
      exact sq_nonneg _
    rw [← hX, ← hY] at h2
    rw [← ht] at h4
    rw [← hX, ← hY, ← ht]
    have h6 : X * (1 - 2 * t) ≤ Y := (mul_le_mul_of_nonneg_left h4 X0).trans h2
    have h7 := mul_le_mul_of_nonneg_right h6 (by linarith : 0 ≤ 1 + 4 * t)
    have h8 : X ≤ X * (1 - 2 * t) * (1 + 4 * t) := by
      have h9 : 0 ≤ X * (2 * t * (1 - 4 * t)) :=
        mul_nonneg X0 (mul_nonneg (by linarith) (by linarith))
      linarith
    exact h8.trans h7
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h5 := mul_le_mul la lb pb.le zero_le_one
    have h6 := mul_le_mul lc ld pd.le zero_le_one
    linarith

/-- **(3) `gap4`.** The gap of a plaquette: the product of two of its links less the product of the
    other two. -/
def gap4 (a b c d : ℍ) : ℍ := a * b - c * d

theorem norm_gap4_le {a b c d : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    ‖gap4 a b c d‖ ≤ 2 := by
  unfold gap4
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, ha, hb, hc, hd]
  norm_num

/-- The numbers of the next theorem. -/
theorem gap_numbers {w S κ t nA nB nD nK nK' iE iF Y X₁ X₂ Y₁ Y₂ : ℝ} (w0 : 0 ≤ w)
    (w4 : w ≤ 1 / 4) (S0 : 0 ≤ S) (S1 : S ≤ 1) (ht : t ^ 2 ≤ 2 * S) (a0 : 0 ≤ nA) (a2 : nA ≤ 2)
    (b0 : 0 ≤ nB) (b2 : nB ≤ 2) (D0 : 0 ≤ nD) (k0 : 0 ≤ nK) (k1 : nK ≤ w * (κ * t + S))
    (l0 : 0 ≤ nK') (l1 : nK' ≤ w * (κ * t + S)) (hE : -iE ≤ (nA + nB) * (2 * w * S))
    (hF : -iF ≤ nD * nK')
    (hY : Y = nA ^ 2 + nB ^ 2 - 2 * w * nD ^ 2 - 2 * iE - 2 * iF + nK ^ 2 + nK' ^ 2)
    (h12 : Y₁ + Y₂ = Y) (hX₁ : X₁ ≤ Y₁ * (1 + 4 * (w * S))) (hX₂ : X₂ ≤ Y₂ * (1 + 4 * (w * S))) :
    X₁ + X₂ ≤ nA ^ 2 + nB ^ 2 - w * nD ^ 2 + 16 * (w * S) * (nA + nB) + 12 * κ ^ 2 * (w * S) +
      6 * (w * S) * S := by
  obtain ⟨p, hp⟩ : ∃ p, p = κ * t + S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = w * S := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg w0 S0
  have T4 : T ≤ 1 / 4 := by
    rw [hT]
    exact (mul_le_mul w4 S1 S0 (by norm_num)).trans (le_of_eq (mul_one _))
  have hE' : -iE ≤ 2 * T * (nA + nB) := by
    rw [hT]
    linarith
  rw [← hp] at k1 l1
  have p2 : p ^ 2 ≤ 4 * κ ^ 2 * S + 2 * S ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht (sq_nonneg κ)
    have h2 := sq_nonneg (κ * t - S)
    rw [hp]
    linarith only [h1, h2]
  have wp : w * p ^ 2 ≤ 4 * κ ^ 2 * T + 2 * T * S := by
    have h1 := mul_le_mul_of_nonneg_left p2 w0
    rw [hT]
    linarith only [h1]
  have wp0 : 0 ≤ w * p ^ 2 := mul_nonneg w0 (sq_nonneg p)
  have wp4 : (w * p) ^ 2 ≤ 1 / 4 * (w * p ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right w4 wp0
    linarith only [h1]
  have s1 : 2 * (nD * nK') ≤ w * nD ^ 2 + w * p ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left l1 D0
    have h2 := mul_nonneg w0 (sq_nonneg (nD - p))
    linarith only [h1, h2]
  have s2 : nK ^ 2 ≤ 1 / 4 * (w * p ^ 2) := (pow_le_pow_left₀ k0 k1 2).trans wp4
  have s3 : nK' ^ 2 ≤ 1 / 4 * (w * p ^ 2) := (pow_le_pow_left₀ l0 l1 2).trans wp4
  have G0 : 0 ≤ nA + nB := add_nonneg a0 b0
  have s4 : Y ≤ nA ^ 2 + nB ^ 2 - w * nD ^ 2 + 4 * T * (nA + nB) + 6 * κ ^ 2 * T +
      3 * T * S := by
    rw [hY]
    linarith only [hE', hF, s1, s2, s3, wp]
  have qA : nA ^ 2 ≤ 2 * nA := by
    have h1 := mul_le_mul_of_nonneg_right a2 a0
    linarith only [h1]
  have qB : nB ^ 2 ≤ 2 * nB := by
    have h1 := mul_le_mul_of_nonneg_right b2 b0
    linarith only [h1]
  have qD : 0 ≤ w * nD ^ 2 := mul_nonneg w0 (sq_nonneg nD)
  have s5 : Y ≤ 2 * (nA + nB) + 4 * T * (nA + nB) + 6 * κ ^ 2 * T + 3 * T * S := by
    linarith only [s4, qA, qB, qD]
  have s6 : 4 * T * Y ≤ 12 * T * (nA + nB) + 6 * κ ^ 2 * T + 3 * T * S := by
    have h1 := mul_le_mul_of_nonneg_left s5 (by linarith : 0 ≤ 4 * T)
    have h2 : 0 ≤ T * (1 - 4 * T) := mul_nonneg T0 (by linarith)
    have h3 := mul_nonneg h2 G0
    have h4 := mul_nonneg h2 (sq_nonneg κ)
    have h5 := mul_nonneg h2 S0
    linarith only [h1, h3, h4, h5]
  have s7 : X₁ + X₂ ≤ Y + 4 * T * Y := by
    rw [← h12]
    rw [← hT] at hX₁ hX₂
    linarith only [hX₁, hX₂]
  rw [← hT]
  linarith only [s4, s6, s7]

/-- **(3) `gap_pair_le`.** THE PLAQUETTES OF THE TWO NEW FIELDS. The sum of the squared gaps is
    lowered by the weight times the squared difference of the gaps. The errors have the same weight
    in front. -/
theorem gap_pair_le {a a' b b' c c' d d' : ℍ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hb : ‖b‖ = 1)
    (hb' : ‖b'‖ = 1) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) (hd : ‖d‖ = 1) (hd' : ‖d'‖ = 1)
    {η ηb ηd κ : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (b0 : 0 ≤ ηb) (b1 : ηb ≤ 1) (d0 : 0 ≤ ηd)
    (d1 : ηd ≤ 1) (hκ1 : κ ≤ 1) (kb : |ηb - η| ≤ κ * (η * (1 - η)))
    (kd : |ηd - η| ≤ κ * (η * (1 - η))) {S : ℝ}
    (hS : ‖a - a'‖ ^ 2 + ‖b - b'‖ ^ 2 + ‖c - c'‖ ^ 2 + ‖d - d'‖ ^ 2 ≤ S) (hS1 : S ≤ 1) :
    ‖gap4 (part η a a') (part ηb b b') (part η c c') (part ηd d d')‖ ^ 2 +
        ‖gap4 (part η a' a) (part ηb b' b) (part η c' c) (part ηd d' d)‖ ^ 2 ≤
      ‖gap4 a b c d‖ ^ 2 + ‖gap4 a' b' c' d'‖ ^ 2 -
        η * (1 - η) * ‖gap4 a b c d - gap4 a' b' c' d'‖ ^ 2 +
          16 * (η * (1 - η) * S) * (‖gap4 a b c d‖ + ‖gap4 a' b' c' d'‖) +
            12 * κ ^ 2 * (η * (1 - η) * S) + 6 * (η * (1 - η) * S) * S := by
  have hS' : ‖a' - a‖ ^ 2 + ‖b' - b‖ ^ 2 + ‖c' - c‖ ^ 2 + ‖d' - d‖ ^ 2 ≤ S := by
    rw [norm_sub_rev a', norm_sub_rev b', norm_sub_rev c', norm_sub_rev d']
    exact hS
  have hS0 : 0 ≤ S := le_trans (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _)) (sq_nonneg _)) hS
  have x1 := (sq_gap_part_le ha ha' hb hb' hc hc' hd hd' h0 h1 b0 b1 d0 d1 hκ1 kb kd hS hS1).1
  have x2 := (sq_gap_part_le ha' ha hb' hb hc' hc hd' hd h0 h1 b0 b1 d0 d1 hκ1 kb kd hS' hS1).1
  obtain ⟨r1, r2⟩ := norm_rest_le (b := b) (b' := b') (d := d) (d' := d') ha ha' hc hc' h0 h1 b1
    d1 hκ1 kb kd hS
  have r3 := norm_rest_sub_le (a := a) (a' := a') (c := c) (c' := c') h0 h1 b0 b1 d0 d1 hκ1 kb kd
    hS
  have e1 := gap_chords_eq η ηb ηd a a' b b' c c' d d'
  have e2 := gap_chords_eq' η ηb ηd a a' b b' c c' d d'
  have sq := sq_add_sq_swap (a * b - c * d) (a' * b' - c' * d')
    (rest η ηb ηd a a' b b' c c' d d') (rest' η ηb ηd a a' b b' c c' d d') η
  rw [← e1, ← e2] at sq
  have n1 : ‖gap4 a b c d‖ ≤ 2 := norm_gap4_le ha hb hc hd
  have n2 : ‖gap4 a' b' c' d'‖ ≤ 2 := norm_gap4_le ha' hb' hc' hd'
  have ht : (‖b - b'‖ + ‖d - d'‖) ^ 2 ≤ 2 * S := by
    have h2 := sq_nonneg (‖b - b'‖ - ‖d - d'‖)
    have h3 := sq_nonneg ‖a - a'‖
    have h4 := sq_nonneg ‖c - c'‖
    linarith only [h2, h3, h4, hS]
  have mix : ‖gap4 a b c d - η • (gap4 a b c d - gap4 a' b' c' d')‖ ≤
      ‖gap4 a b c d‖ + ‖gap4 a' b' c' d'‖ := by
    have h2 : gap4 a b c d - η • (gap4 a b c d - gap4 a' b' c' d') =
        (1 - η) • gap4 a b c d + η • gap4 a' b' c' d' := by module
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1), Real.norm_of_nonneg h0]
    have h3 := mul_nonneg h0 (norm_nonneg (gap4 a b c d))
    have h4 := mul_nonneg (sub_nonneg.mpr h1) (norm_nonneg (gap4 a' b' c' d'))
    linarith only [h3, h4]
  refine gap_numbers (weight_nonneg h0 h1) (weight_le η) hS0 hS1 ht (norm_nonneg _) n1
    (norm_nonneg _) n2 (norm_nonneg _) (norm_nonneg _) r1 (norm_nonneg _) r2 ?_ ?_ sq rfl x1 x2
  · refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    exact mul_le_mul mix r3 (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    have h2 : |1 - 2 * η| ≤ 1 := abs_le.mpr ⟨by linarith only [h1], by linarith only [h0]⟩
    exact (mul_le_mul h2 (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one).trans
      (le_of_eq (one_mul _))

end Plaquettes

/-! ## Section 4. The noise of two means -/

section Noises

/-- The length of a sum, to the second order, for a first term of the length at least one half. -/
theorem norm_add_le_of_half {m e : ℍ} (hm : 1 / 2 ≤ ‖m‖) :
    ‖m + e‖ ≤ ‖m‖ + inner ℝ (‖m‖⁻¹ • m) e + ‖e‖ ^ 2 := by
  have m0 : 0 < ‖m‖ := lt_of_lt_of_le (by norm_num) hm
  obtain ⟨u, hu⟩ : ∃ u, u = inner ℝ (‖m‖⁻¹ • m) e := ⟨_, rfl⟩
  have hi : inner ℝ m e = ‖m‖ * u := by
    rw [hu, real_inner_smul_left, mul_inv_cancel_left₀ m0.ne']
  have hu1 : |u| ≤ ‖e‖ := by
    rw [hu]
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ m0.ne', one_mul]
  have hu2 := (abs_le.mp hu1).1
  have e0 := norm_nonneg e
  rw [← hu]
  refine le_of_sq_le_sq ?_ (by nlinarith [sq_nonneg (‖e‖ - 1 / 2)])
  rw [norm_add_sq_real, hi]
  nlinarith [sq_nonneg (u + ‖e‖ ^ 2), mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg ‖e‖)]

/-- The mixture of two vectors is shorter than the mixture of their lengths. -/
theorem norm_mix_le {M₁ M₂ : ℍ} (l1 : ‖M₁‖ ≤ 1) (l2 : ‖M₂‖ ≤ 1) {η : ℝ} (h0 : 0 ≤ η)
    (h1 : η ≤ 1) :
    ‖(1 - η) • M₁ + η • M₂‖ ≤ (1 - η) * ‖M₁‖ + η * ‖M₂‖ -
      η * (1 - η) * (‖M₁‖ * ‖M₂‖ - inner ℝ M₁ M₂) := by
  have h1' : 0 ≤ 1 - η := sub_nonneg.mpr h1
  obtain ⟨X, hX⟩ : ∃ X, X = (1 - η) * ‖M₁‖ + η * ‖M₂‖ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ‖(1 - η) • M₁ + η • M₂‖ := ⟨_, rfl⟩
  have hsq : Y ^ 2 = X ^ 2 - 2 * (η * (1 - η) * (‖M₁‖ * ‖M₂‖ - inner ℝ M₁ M₂)) := by
    rw [hX, hY, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
      norm_smul, Real.norm_of_nonneg h1', Real.norm_of_nonneg h0]
    ring
  have hX1 : X ≤ 1 := by
    rw [hX]
    have h2 := mul_le_mul_of_nonneg_left l1 h1'
    have h3 := mul_le_mul_of_nonneg_left l2 h0
    linarith
  have hg : 0 ≤ η * (1 - η) * (‖M₁‖ * ‖M₂‖ - inner ℝ M₁ M₂) :=
    mul_nonneg (mul_nonneg h0 h1') (sub_nonneg.mpr (real_inner_le_norm _ _))
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact norm_nonneg _
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact add_nonneg (mul_nonneg h1' (norm_nonneg _)) (mul_nonneg h0 (norm_nonneg _))
  have hYX : Y ≤ X := le_of_sq_le_sq (by linarith) hX0
  rw [← hX, ← hY]
  nlinarith [mul_nonneg (sub_nonneg.mpr hYX) (by linarith : 0 ≤ 2 - (X + Y))]

theorem inner_mix (M₁ M₂ q : ℍ) (s t : ℝ) :
    inner ℝ (s • M₁ + t • M₂) q = s * inner ℝ M₁ q + t * inner ℝ M₂ q := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem half_le_norm {m q : ℍ} (hq : ‖q‖ = 1) (h : 1 / 2 ≤ inner ℝ m q) : 1 / 2 ≤ ‖m‖ := by
  have h2 := real_inner_le_norm m q
  rw [hq, mul_one] at h2
  exact h.trans h2

/-- The direction of a mean against the direction that its noise is read in. -/
theorem sq_norm_dir_sub_le {m q : ℍ} (hq : ‖q‖ = 1) (h : 1 / 2 ≤ inner ℝ m q) :
    ‖‖m‖⁻¹ • m - q‖ ^ 2 ≤ 4 * noise m q := by
  have m2 := half_le_norm hq h
  have m0 : 0 < ‖m‖ := lt_of_lt_of_le (by norm_num) m2
  have i0 : 0 < ‖m‖⁻¹ := inv_pos.mpr m0
  have i2 : ‖m‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ m0 zero_lt_two]
    linarith
  have hn : 0 ≤ ‖m‖ - inner ℝ m q := by
    have h2 := real_inner_le_norm m q
    rw [hq, mul_one] at h2
    linarith
  have h3 : ‖‖m‖⁻¹ • m - q‖ ^ 2 = 2 * (‖m‖⁻¹ * (‖m‖ - inner ℝ m q)) := by
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ m0.ne', hq, mul_sub, inv_mul_cancel₀ m0.ne']
    ring
  have h4 := mul_le_mul_of_nonneg_right i2 hn
  unfold noise
  rw [h3]
  linarith

/-- Two directions against the two means. -/
theorem norm_dir_sub_dir_le {m n : ℍ} (hm : 1 / 2 ≤ ‖m‖) (hn : 1 / 2 ≤ ‖n‖) :
    ‖‖m‖⁻¹ • m - ‖n‖⁻¹ • n‖ ≤ 2 * ‖m - n‖ := by
  have m0 : 0 < ‖m‖ := lt_of_lt_of_le (by norm_num) hm
  have n0 : 0 < ‖n‖ := lt_of_lt_of_le (by norm_num) hn
  have h2 := sq_norm_units_sub_le m0 n0
  have h3 : 1 / 4 ≤ ‖m‖ * ‖n‖ := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖‖m‖⁻¹ • m - ‖n‖⁻¹ • n‖)
  refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (norm_nonneg _))
  nlinarith

/-- **(4) `noise_pair_le`.** THE NOISES OF THE TWO NEW MEANS. The gain is the weight times the
    number that says how far the two old means are from one direction. -/
theorem noise_pair_le {M₁ M₂ e₁ e₂ q : ℍ} {η f₁ f₂ D : ℝ} (hq : ‖q‖ = 1) (l1 : ‖M₁‖ ≤ 1)
    (l2 : ‖M₂‖ ≤ 1) (g1 : 1 / 2 ≤ inner ℝ M₁ q) (g2 : 1 / 2 ≤ inner ℝ M₂ q) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) (he1 : ‖e₁‖ ≤ f₁) (he2 : ‖e₂‖ ≤ f₁) (he : ‖e₁ + e₂‖ ≤ f₂)
    (hD : ‖M₁ - M₂‖ ≤ D) :
    noise ((1 - η) • M₁ + η • M₂ + e₁) q + noise (η • M₁ + (1 - η) • M₂ + e₂) q ≤
      noise M₁ q + noise M₂ q - 2 * (η * (1 - η)) * (‖M₁‖ * ‖M₂‖ - inner ℝ M₁ M₂) +
        2 * √(noise M₁ q + noise M₂ q) * f₂ + 2 * D * f₁ + 2 * f₁ ^ 2 := by
  have h1' : 0 ≤ 1 - η := sub_nonneg.mpr h1
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - η) • M₁ + η • M₂ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = η • M₁ + (1 - η) • M₂ := ⟨_, rfl⟩
  have im : inner ℝ m q = (1 - η) * inner ℝ M₁ q + η * inner ℝ M₂ q := by
    rw [hm, inner_mix]
  have i_n : inner ℝ n q = η * inner ℝ M₁ q + (1 - η) * inner ℝ M₂ q := by
    rw [hn, inner_mix]
  have gm : 1 / 2 ≤ inner ℝ m q := by
    rw [im]
    have h2 := mul_le_mul_of_nonneg_left g1 h1'
    have h3 := mul_le_mul_of_nonneg_left g2 h0
    linarith
  have gn : 1 / 2 ≤ inner ℝ n q := by
    rw [i_n]
    have h2 := mul_le_mul_of_nonneg_left g1 h0
    have h3 := mul_le_mul_of_nonneg_left g2 h1'
    linarith
  have m2 := half_le_norm hq gm
  have n2 := half_le_norm hq gn
  have p1 : 0 ≤ noise M₁ q := by
    have h2 := real_inner_le_norm M₁ q
    rw [hq, mul_one] at h2
    exact sub_nonneg.mpr h2
  have p2 : 0 ≤ noise M₂ q := by
    have h2 := real_inner_le_norm M₂ q
    rw [hq, mul_one] at h2
    exact sub_nonneg.mpr h2
  have lm : ‖m‖ ≤ (1 - η) * ‖M₁‖ + η * ‖M₂‖ -
      η * (1 - η) * (‖M₁‖ * ‖M₂‖ - inner ℝ M₁ M₂) := by
    rw [hm]
    exact norm_mix_le l1 l2 h0 h1
  have ln : ‖n‖ ≤ (1 - η) * ‖M₂‖ + η * ‖M₁‖ -
      η * (1 - η) * (‖M₁‖ * ‖M₂‖ - inner ℝ M₁ M₂) := by
    have h2 := norm_mix_le l2 l1 h0 h1
    rw [real_inner_comm M₁ M₂, mul_comm ‖M₂‖ ‖M₁‖, add_comm ((1 - η) • M₂)] at h2
    rw [hn]
    exact h2
  have g0 : 0 ≤ η * (1 - η) * (‖M₁‖ * ‖M₂‖ - inner ℝ M₁ M₂) :=
    mul_nonneg (mul_nonneg h0 h1') (sub_nonneg.mpr (real_inner_le_norm _ _))
  have nm : noise m q ≤ noise M₁ q + noise M₂ q := by
    unfold noise at p1 p2 ⊢
    rw [im]
    nlinarith [mul_nonneg h0 p1, mul_nonneg h1' p2]
  have am := norm_add_le_of_half (e := e₁) m2
  have an := norm_add_le_of_half (e := e₂) n2
  have split : inner ℝ (‖m‖⁻¹ • m) e₁ + inner ℝ (‖n‖⁻¹ • n) e₂ - inner ℝ e₁ q - inner ℝ e₂ q =
      inner ℝ (‖m‖⁻¹ • m - q) (e₁ + e₂) + inner ℝ (‖n‖⁻¹ • n - ‖m‖⁻¹ • m) e₂ := by
    simp only [inner_sub_left, inner_add_right]
    rw [real_inner_comm q e₁, real_inner_comm q e₂]
    ring
  have b1 : inner ℝ (‖m‖⁻¹ • m - q) (e₁ + e₂) ≤ 2 * √(noise M₁ q + noise M₂ q) * f₂ := by
    have h2 : ‖‖m‖⁻¹ • m - q‖ ≤ 2 * √(noise M₁ q + noise M₂ q) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      rw [mul_pow, Real.sq_sqrt (add_nonneg p1 p2)]
      linarith [sq_norm_dir_sub_le hq gm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul h2 he (norm_nonneg _)
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))
  have b2 : inner ℝ (‖n‖⁻¹ • n - ‖m‖⁻¹ • m) e₂ ≤ 2 * D * f₁ := by
    have h2 : ‖n - m‖ ≤ D := by
      have h3 : n - m = (2 * η - 1) • (M₁ - M₂) := by
        rw [hm, hn]
        module
      have h4 : |2 * η - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h3, norm_smul, Real.norm_eq_abs]
      exact ((mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans (le_of_eq (one_mul _))).trans
        hD
    have h3 := (norm_dir_sub_dir_le n2 m2).trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
    exact (real_inner_le_norm _ _).trans (mul_le_mul h3 he2 (norm_nonneg _)
      ((norm_nonneg _).trans h3))
  have c1 := pow_le_pow_left₀ (norm_nonneg _) he1 2
  have c2 := pow_le_pow_left₀ (norm_nonneg _) he2 2
  rw [← hm, ← hn]
  unfold noise at b1 ⊢
  rw [inner_add_left, inner_add_left, im, i_n]
  linarith

end Noises

/-! ## Section 5. A framed link -/

section FramedLink

theorem chord_mul_left (g x y : ℍ) (η : ℝ) : chord η (g * x) (g * y) = g * chord η x y := by
  unfold chord
  rw [mul_sub, mul_smul_comm, mul_sub]

theorem chord_mul_right (g x y : ℍ) (η : ℝ) : chord η (x * g) (y * g) = chord η x y * g := by
  unfold chord
  rw [sub_mul, smul_mul_assoc, sub_mul]

theorem star_chord (x y : ℍ) (η : ℝ) : star (chord η x y) = chord η (star x) (star y) := by
  unfold chord
  rw [star_sub, Quaternion.star_smul, star_sub]

theorem star_mul_self_smul (h : ℍ) : star h * h = ‖h‖ ^ 2 • (1 : ℍ) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← pow_two,
    ← Quaternion.coe_mul_eq_smul, mul_one]

theorem mul_star_self_smul (h : ℍ) : h * star h = ‖h‖ ^ 2 • (1 : ℍ) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← pow_two,
    ← Quaternion.coe_mul_eq_smul, mul_one]

/-- For a unit quaternion `1 + h` the real part of `h` is given by the square of its length. -/
theorem star_sub_one_eq {a : ℍ} (ha : ‖a‖ = 1) :
    star (a - 1) = -(‖a - 1‖ ^ 2 • (1 : ℍ)) - (a - 1) := by
  rw [← star_mul_self_smul, star_sub, star_one, sub_mul, mul_sub, star_mul_of_unit ha]
  noncomm_ring

/-- Two rests of a framed link: the algebra. -/
theorem framed_core (h g h' g' x y : ℍ) (n n' η : ℝ) (hg : g = -(n • (1 : ℍ)) - h)
    (hg' : g' = -(n' • (1 : ℍ)) - h') :
    (1 - η) • ((1 + η • h) * x * (1 + η • g')) +
        η • ((1 + (1 - η) • g) * y * (1 + (1 - η) • h')) -
          (1 - η * (1 - η) * n) • ((1 - η) • x + η • y) =
      (η * (1 - η)) • (η • (h * x * g) + (1 - η) • (g * x * h) - n • x) +
        (η * (1 - η)) • ((n - n') • x + η • (h * x * (g' - g)) + (1 - η) • (g * x * (h' - h))) -
          η • ((1 - η) • (g * (x - y) * (1 + (1 - η) • h')) + (1 - η) • ((x - y) * h') +
            (η * (1 - η) * n) • (x - y)) := by
  subst hg hg'
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_add, smul_sub, smul_neg, smul_smul, mul_assoc]
  module

theorem chord_one_right (a : ℍ) (η : ℝ) : chord η a 1 = 1 + (1 - η) • (a - 1) := by
  unfold chord
  module

theorem chord_one_left (a : ℍ) (η : ℝ) : chord η 1 a = 1 + η • (a - 1) := by
  unfold chord
  module

/-- The numbers of the next theorem. -/
theorem framed_numbers {η T X D b : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (T0 : 0 ≤ T) (T1 : T ≤ 1)
    (b0 : 0 ≤ b) :
    η * (1 - η) * (2 * (T ^ 2 * X)) + η * (1 - η) * (3 * (T * D)) +
        η * ((1 - η) * (T * b) + (1 - η) * (T * b) + η * (1 - η) * (T ^ 2 * b)) ≤
      η * (1 - η) * (T * (2 * (T * X) + 3 * D + 3 * b)) := by
  have hw := weight_nonneg h0 h1
  have h2 : η * T ≤ 1 := (mul_le_of_le_one_left T0 h1).trans T1
  have h3 := mul_nonneg (mul_nonneg hw (mul_nonneg T0 b0)) (sub_nonneg.mpr h2)
  nlinarith

theorem abs_sq_norm_sub_le {a a' : ℍ} {T : ℝ} (t : ‖a - 1‖ ≤ T) (t' : ‖a' - 1‖ ≤ T) :
    |‖a - 1‖ ^ 2 - ‖a' - 1‖ ^ 2| ≤ 2 * (T * ‖a - a'‖) := by
  have T0 : 0 ≤ T := (norm_nonneg _).trans t
  have h2 : ‖a - 1‖ ^ 2 - ‖a' - 1‖ ^ 2 = (‖a - 1‖ + ‖a' - 1‖) * (‖a - 1‖ - ‖a' - 1‖) := by
    ring
  have h3 : |‖a - 1‖ - ‖a' - 1‖| ≤ ‖a - a'‖ := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [sub_sub_sub_cancel_right]
  rw [h2, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul (add_le_add t t') h3 (abs_nonneg _) (add_nonneg T0 T0)).trans (le_of_eq ?_)
  ring

/-- **(5) `norm_framed_core_le`.** The mixture of two framed links with the parts of the frames
    swapped as well: up to a real factor it is the mixture of the framed links. The errors are
    products of the difference of the frames with a difference that is small in the mean. -/
theorem norm_framed_core_le {a a' x y : ℍ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hx : ‖x‖ = 1)
    {η T : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (T1 : T ≤ 1) (t : ‖a - 1‖ ≤ T) (t' : ‖a' - 1‖ ≤ T) :
    ‖(1 - η) • (chord η 1 a * x * star (chord η 1 a')) +
        η • (star (chord η a 1) * y * chord η a' 1) -
          (1 - η * (1 - η) * ‖a - 1‖ ^ 2) • ((1 - η) • x + η • y)‖ ≤
      η * (1 - η) * (T * (2 * (T * ‖x - 1‖) + 3 * ‖a - a'‖ + 3 * ‖x - y‖)) := by
  have hw := weight_nonneg h0 h1
  have h1' : 0 ≤ 1 - η := sub_nonneg.mpr h1
  have T0 : 0 ≤ T := (norm_nonneg _).trans t
  have K1 : ‖chord η a' 1‖ ≤ 1 := norm_chord_le ha' norm_one h0 h1
  have k := framed_core (a - 1) (star (a - 1)) (a' - 1) (star (a' - 1)) x y (‖a - 1‖ ^ 2)
    (‖a' - 1‖ ^ 2) η (star_sub_one_eq ha) (star_sub_one_eq ha')
  have s1 : star (chord η 1 a') = 1 + η • star (a' - 1) := by
    rw [chord_one_left, star_add, star_one, Quaternion.star_smul]
  have s2 : star (chord η a 1) = 1 + (1 - η) • star (a - 1) := by
    rw [chord_one_right, star_add, star_one, Quaternion.star_smul]
  rw [s1, s2, chord_one_left, chord_one_right a', k, ← chord_one_right a']
  have ng : ‖star (a - 1)‖ = ‖a - 1‖ := norm_star _
  have hd : ‖a' - 1 - (a - 1)‖ = ‖a - a'‖ := by
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
  have hd' : ‖star (a' - 1) - star (a - 1)‖ = ‖a - a'‖ := by
    rw [← star_sub, norm_star, hd]
  have hn : ‖a - 1‖ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t 2
  have hnn := abs_sq_norm_sub_le t t'
  -- the first group: it is zero for a real framed link
  have z1 : ‖η • ((a - 1) * x * star (a - 1)) + (1 - η) • (star (a - 1) * x * (a - 1)) -
      ‖a - 1‖ ^ 2 • x‖ ≤ 2 * (T ^ 2 * ‖x - 1‖) := by
    have h2 : η • ((a - 1) * x * star (a - 1)) + (1 - η) • (star (a - 1) * x * (a - 1)) -
        ‖a - 1‖ ^ 2 • x =
        η • ((a - 1) * (x - 1) * star (a - 1)) + (1 - η) • (star (a - 1) * (x - 1) * (a - 1)) -
          ‖a - 1‖ ^ 2 • (x - 1) := by
      rw [mul_sub (a - 1) x 1, mul_one, sub_mul _ (a - 1) (star (a - 1)), mul_star_self_smul,
        mul_sub (star (a - 1)) x 1, mul_one, sub_mul _ (star (a - 1)) (a - 1), star_mul_self_smul]
      module
    have h3 : ‖(a - 1) * (x - 1) * star (a - 1)‖ = ‖a - 1‖ ^ 2 * ‖x - 1‖ := by
      rw [norm_mul, norm_mul, ng]
      ring
    have h4 : ‖star (a - 1) * (x - 1) * (a - 1)‖ = ‖a - 1‖ ^ 2 * ‖x - 1‖ := by
      rw [norm_mul, norm_mul, ng]
      ring
    have h5 := mul_le_mul_of_nonneg_right hn (norm_nonneg (x - 1))
    rw [h2]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, norm_smul, h3, h4, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1',
      Real.norm_of_nonneg (sq_nonneg ‖a - 1‖)]
    linarith
  -- the second group: the two ends of the link
  have z2 : ‖(‖a - 1‖ ^ 2 - ‖a' - 1‖ ^ 2) • x +
      η • ((a - 1) * x * (star (a' - 1) - star (a - 1))) +
        (1 - η) • (star (a - 1) * x * (a' - 1 - (a - 1)))‖ ≤ 3 * (T * ‖a - a'‖) := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, norm_smul, norm_mul, norm_mul, norm_mul, norm_mul, ng, hx, hd, hd',
      Real.norm_eq_abs, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1']
    have h2 := mul_le_mul_of_nonneg_right t (norm_nonneg (a - a'))
    linarith
  -- the third group: the difference of the framed links
  have z3 : ‖(1 - η) • (star (a - 1) * (x - y) * chord η a' 1) + (1 - η) • ((x - y) * (a' - 1)) +
      (η * (1 - η) * ‖a - 1‖ ^ 2) • (x - y)‖ ≤
        (1 - η) * (T * ‖x - y‖) + (1 - η) * (T * ‖x - y‖) + η * (1 - η) * (T ^ 2 * ‖x - y‖) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul, norm_mul, norm_mul, ng, Real.norm_of_nonneg h1']
      refine mul_le_mul_of_nonneg_left ?_ h1'
      have h2 := mul_le_mul_of_nonneg_right t (norm_nonneg (x - y))
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) K1).trans h2
    · rw [norm_smul, norm_mul, Real.norm_of_nonneg h1', mul_comm ‖x - y‖]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t' (norm_nonneg _)) h1'
    · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) hw
  refine le_trans ?_ (framed_numbers (X := ‖x - 1‖) (D := ‖a - a'‖) h0 h1 T0 T1
    (norm_nonneg (x - y)))
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left z1 hw
  · rw [norm_smul, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left z2 hw
  · rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left z3 h0

/-- The three divisors of a framed link against the one real factor. -/
theorem divisor_numbers {w T D d ν ν' μ n n' : ℝ} (w0 : 0 ≤ w) (hν : ν ^ 2 = 1 - w * n)
    (hν' : ν' ^ 2 = 1 - w * n') (hn : |n - n'| ≤ 2 * (T * D)) (l1 : 3 / 4 ≤ ν) (l1' : ν ≤ 1)
    (l2 : 3 / 4 ≤ ν') (l2' : ν' ≤ 1) (l3 : 3 / 4 ≤ μ) (l3' : μ ≤ 1)
    (hμ : 1 - μ ≤ 2 * (w * d ^ 2)) :
    |1 - w * n - ν * μ * ν'| ≤ 4 / 3 * (w * (T * D)) + 2 * (w * d ^ 2) ∧
      0 < (ν * μ * ν')⁻¹ ∧ (ν * μ * ν')⁻¹ ≤ 64 / 27 := by
  have p1 : 9 / 16 ≤ ν * μ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr l1) (sub_nonneg.mpr l3)]
  have p2 : 27 / 64 ≤ ν * μ * ν' := by
    nlinarith [mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr l2)]
  have p0 : 0 < ν * μ * ν' := lt_of_lt_of_le (by norm_num) p2
  refine ⟨?_, inv_pos.mpr p0, ?_⟩
  · have h2 : |ν - ν'| * (3 / 2) ≤ w * (2 * (T * D)) := by
      have h3 : |ν - ν'| * |ν + ν'| = w * |n - n'| := by
        have h30 : (ν - ν') * (ν + ν') = w * (n' - n) := by linear_combination hν - hν'
        rw [← abs_mul, h30, abs_mul, abs_of_nonneg w0, abs_sub_comm n' n]
      have h4 : 3 / 2 ≤ |ν + ν'| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (ν - ν'))
      have h6 := mul_le_mul_of_nonneg_left hn w0
      linarith
    have h7 : 1 - w * n - ν * μ * ν' = ν * (ν - ν') + ν * ν' * (1 - μ) := by
      rw [← hν]
      ring
    have h8 : |ν * (ν - ν')| ≤ |ν - ν'| := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ ν)]
      exact mul_le_of_le_one_left (abs_nonneg _) l1'
    have h9 : |ν * ν' * (1 - μ)| ≤ 1 - μ := by
      have h10 : 0 ≤ ν * ν' := mul_nonneg (by linarith) (by linarith)
      rw [abs_mul, abs_of_nonneg h10, abs_of_nonneg (by linarith : 0 ≤ 1 - μ)]
      exact mul_le_of_le_one_left (by linarith)
        ((mul_le_of_le_one_left (by linarith) l1').trans l2')
    rw [h7]
    refine (abs_add_le _ _).trans ?_
    linarith
  · rw [inv_le_comm₀ p0 (by norm_num)]
    refine le_trans (le_of_eq ?_) p2
    norm_num

/-- A framed link of new points is the framed link of the chords over the three divisors. -/
theorem star_part_mul (a b c d e f : ℍ) (η θ : ℝ) :
    star (part η a b) * part θ c d * part η e f =
      (‖chord η a b‖ * ‖chord θ c d‖ * ‖chord η e f‖)⁻¹ •
        (star (chord η a b) * chord θ c d * chord η e f) := by
  unfold part
  rw [Quaternion.star_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_inv, mul_inv]

/-- The chord of the link itself, seen from the two frames. -/
theorem framed_chord_eq {a a' u x : ℍ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1)
    (hx : x = star a * u * a') (y : ℍ) (η θ : ℝ) :
    star (chord η a 1) * chord θ u y * chord η a' 1 =
        (1 - η) • (chord η 1 a * x * star (chord η 1 a')) +
          η • (star (chord η a 1) * y * chord η a' 1) -
            (θ - η) • (star (chord η a 1) * (u - y) * chord η a' 1) ∧
      star (chord η 1 a) * chord θ y u * chord η 1 a' =
        (1 - η) • (star (chord η 1 a) * y * chord η 1 a') +
          η • (chord η a 1 * x * star (chord η a' 1)) +
            (θ - η) • (star (chord η 1 a) * (u - y) * chord η 1 a') := by
  have e1 : ∀ b : ℍ, ‖b‖ = 1 → chord η 1 b = star (chord η b 1) * b := fun b hb ↦ by
    rw [star_chord, star_one, ← chord_mul_right, star_mul_of_unit hb, one_mul]
  have e2 : ∀ b : ℍ, ‖b‖ = 1 → chord η b 1 = star (chord η 1 b) * b := fun b hb ↦ by
    rw [star_chord, star_one, ← chord_mul_right, star_mul_of_unit hb, one_mul]
  have hu : a * x * star a' = u := by
    calc a * x * star a' = (a * star a) * u * (a' * star a') := by
          rw [hx]
          noncomm_ring
      _ = u := by rw [mul_star_of_unit ha, mul_star_of_unit ha', one_mul, mul_one]
  have k1 : chord η 1 a * x * star (chord η 1 a') =
      star (chord η a 1) * u * chord η a' 1 := by
    rw [e1 a ha, e1 a' ha', star_mul, star_star, ← hu]
    noncomm_ring
  have k2 : chord η a 1 * x * star (chord η a' 1) =
      star (chord η 1 a) * u * chord η 1 a' := by
    rw [e2 a ha, e2 a' ha', star_mul, star_star, ← hu]
    noncomm_ring
  constructor
  · rw [k1]
    generalize star (chord η a 1) = K
    generalize chord η a' 1 = K'
    unfold chord
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    module
  · rw [k2]
    generalize star (chord η 1 a) = P
    generalize chord η 1 a' = P'
    unfold chord
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    module

/-- The difference of the two frames of a pair, seen through the framed links. -/
theorem norm_sub_frame_le {a a' u x : ℍ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1)
    (hx : x = star a * u * a') (y : ℍ) {T : ℝ} (t : ‖a - 1‖ ≤ T) (t' : ‖a' - 1‖ ≤ T) :
    ‖a - a'‖ ≤ ‖x - y‖ + ‖u - y‖ + T * (‖x - 1‖ + ‖y - 1‖) := by
  have h2 : a * x = u * a' := by
    rw [hx]
    calc a * (star a * u * a') = (a * star a) * u * a' := by noncomm_ring
      _ = u * a' := by rw [mul_star_of_unit ha, one_mul]
  have h3 : a - a' = (u - y) * a' - (x - y) - (a - 1) * (x - 1) + (y - 1) * (a' - 1) := by
    have h4 : (u - y) * a' - (x - y) - (a - 1) * (x - 1) + (y - 1) * (a' - 1) =
        u * a' - a * x + (a - a') := by noncomm_ring
    rw [h4, h2, sub_self, zero_add]
  have i1 : ‖(u - y) * a'‖ = ‖u - y‖ := by rw [norm_mul, ha', mul_one]
  have i2 : ‖(a - 1) * (x - 1)‖ ≤ T * ‖x - 1‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right t (norm_nonneg _)
  have i3 : ‖(y - 1) * (a' - 1)‖ ≤ T * ‖y - 1‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right t' (norm_nonneg _)
  rw [h3]
  refine (norm_four_le' _ _ _ _).trans ?_
  rw [i1]
  linarith

/-- The numbers of one new framed link and of the sum of the two. -/
theorem framed_end_numbers {w z ρ T X Y D b d γ : ℝ} (w0 : 0 ≤ w) (z0 : 0 ≤ z) (zw : z ≤ w)
    (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 64 / 27) (T0 : 0 ≤ T) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (b0 : 0 ≤ b)
    (d0 : 0 ≤ d) (hD : D ≤ b + d + T * (X + Y)) (hγ : b + d + T * (X + Y) ≤ γ) :
    ρ * (w * (T * (2 * (T * X) + 3 * D + 3 * b)) + z * d) +
        ρ * (4 / 3 * (w * (T * D)) + 2 * (w * d ^ 2)) ≤
          w * (19 * (T * γ)) + 3 * (z * d) + w * (5 * d ^ 2) ∧
      ρ * (w * (T * (2 * (T * X) + 3 * D + 3 * b)) + w * (T * (2 * (T * Y) + 3 * D + 3 * b)) +
          z * (2 * (T * d))) + (ρ * (4 / 3 * (w * (T * D)) + 2 * (w * d ^ 2)) +
            ρ * (4 / 3 * (w * (T * D)) + 2 * (w * d ^ 2))) ≤
        w * (42 * (T * γ) + 10 * d ^ 2) := by
  have wT : 0 ≤ w * T := mul_nonneg w0 T0
  have k1 := mul_le_mul_of_nonneg_left hγ wT
  have k2 := mul_le_mul_of_nonneg_left (hD.trans hγ) wT
  have k3 := mul_nonneg wT b0
  have k4 := mul_nonneg wT d0
  have k5 := mul_nonneg wT (mul_nonneg T0 X0)
  have k6 := mul_nonneg wT (mul_nonneg T0 Y0)
  have k7 := mul_nonneg z0 d0
  have k8 := mul_nonneg w0 (sq_nonneg d)
  have k9 := mul_le_mul_of_nonneg_right zw (mul_nonneg T0 d0)
  have g0 : 0 ≤ w * T * γ := by linarith
  constructor
  · have m1 : w * (T * (2 * (T * X) + 3 * D + 3 * b)) + z * d + (4 / 3 * (w * (T * D)) +
        2 * (w * d ^ 2)) ≤ 22 / 3 * (w * T * γ) + z * d + 2 * (w * d ^ 2) := by
      linarith
    have m2 : 0 ≤ 22 / 3 * (w * T * γ) + z * d + 2 * (w * d ^ 2) := by linarith
    have m3 := (mul_le_mul_of_nonneg_left m1 ρ0).trans (mul_le_mul_of_nonneg_right ρ1 m2)
    linarith
  · have m1 : w * (T * (2 * (T * X) + 3 * D + 3 * b)) + w * (T * (2 * (T * Y) + 3 * D + 3 * b)) +
        z * (2 * (T * d)) + 2 * (4 / 3 * (w * (T * D)) + 2 * (w * d ^ 2)) ≤
          50 / 3 * (w * T * γ) + 4 * (w * d ^ 2) := by
      linarith
    have m2 : 0 ≤ 50 / 3 * (w * T * γ) + 4 * (w * d ^ 2) := by linarith
    have m3 := (mul_le_mul_of_nonneg_left m1 ρ0).trans (mul_le_mul_of_nonneg_right ρ1 m2)
    linarith

/-- **(5) `turned_pair_le`.** A framed link with the parts of the link and of both frames swapped,
    for a second pair whose frames are one. -/
theorem turned_pair_le {a a' u x y : ℍ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hu : ‖u‖ = 1)
    (hy : ‖y‖ = 1) (hx : x = star a * u * a') {η θ κ T γ : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (j0 : 0 ≤ θ) (j1 : θ ≤ 1) (hκ1 : κ ≤ 1) (hθ : |θ - η| ≤ κ * (η * (1 - η))) (T1 : T ≤ 1)
    (t : ‖a - 1‖ ≤ T) (t' : ‖a' - 1‖ ≤ T) (hd : ‖u - y‖ ≤ 1)
    (hγ : ‖x - y‖ + ‖u - y‖ + T * (‖x - 1‖ + ‖y - 1‖) ≤ γ) :
    ‖star (part η a 1) * part θ u y * part η a' 1 - ((1 - η) • x + η • y)‖ ≤
        η * (1 - η) * (19 * (T * γ)) + 3 * (κ * (η * (1 - η)) * ‖u - y‖) +
          η * (1 - η) * (5 * ‖u - y‖ ^ 2) ∧
      ‖star (part η 1 a) * part θ y u * part η 1 a' - ((1 - η) • y + η • x)‖ ≤
        η * (1 - η) * (19 * (T * γ)) + 3 * (κ * (η * (1 - η)) * ‖u - y‖) +
          η * (1 - η) * (5 * ‖u - y‖ ^ 2) ∧
      ‖star (part η a 1) * part θ u y * part η a' 1 - ((1 - η) • x + η • y) +
          (star (part η 1 a) * part θ y u * part η 1 a' - ((1 - η) • y + η • x))‖ ≤
        η * (1 - η) * (42 * (T * γ) + 10 * ‖u - y‖ ^ 2) := by
  have hx1 : ‖x‖ = 1 := by
    rw [hx, norm_mul, norm_mul, norm_star, ha, hu, ha', one_mul, one_mul]
  have hw := weight_nonneg h0 h1
  have h1' : 0 ≤ 1 - η := sub_nonneg.mpr h1
  have T0 : 0 ≤ T := (norm_nonneg _).trans t
  have z0 : 0 ≤ κ * (η * (1 - η)) := (abs_nonneg _).trans hθ
  have zw : κ * (η * (1 - η)) ≤ η * (1 - η) := mul_le_of_le_one_left hw hκ1
  obtain ⟨-, -, -, m4⟩ := weight_near h0 h1 hκ1 hθ
  have hD := norm_sub_frame_le ha ha' hx y t t'
  -- the three divisors
  have hν := sq_norm_chord ha norm_one η
  have hν' := sq_norm_chord ha' norm_one η
  have hμ : 1 - ‖chord θ u y‖ ≤ 2 * (η * (1 - η) * ‖u - y‖ ^ 2) := by
    have h2 := one_sub_norm_chord_le hu hy j0 j1
    have h3 := mul_le_mul_of_nonneg_right m4 (sq_nonneg ‖u - y‖)
    linarith
  obtain ⟨n1, n2, n3⟩ := divisor_numbers hw hν hν' (abs_sq_norm_sub_le t t')
    (le_norm_chord ha norm_one h0 h1 (t.trans T1)) (norm_chord_le ha norm_one h0 h1)
    (le_norm_chord ha' norm_one h0 h1 (t'.trans T1)) (norm_chord_le ha' norm_one h0 h1)
    (le_norm_chord hu hy j0 j1 hd) (norm_chord_le hu hy j0 j1) hμ
  have q1 := star_part_mul a 1 u y a' 1 η θ
  have q2 := star_part_mul 1 a y u 1 a' η θ
  rw [norm_chord_swap ha norm_one η, norm_chord_swap hu hy θ, norm_chord_swap ha' norm_one η] at q2
  obtain ⟨k1, k2⟩ := framed_chord_eq ha ha' hx y η θ
  have f1 := norm_framed_core_le (y := y) ha ha' hx1 h0 h1 T1 t t'
  have sa : ‖star a - 1‖ = ‖a - 1‖ := by
    rw [← norm_star (a - 1), star_sub, star_one]
  have sa' : ‖star a' - 1‖ = ‖a' - 1‖ := by
    rw [← norm_star (a' - 1), star_sub, star_one]
  have f2 := norm_framed_core_le (a := star a) (a' := star a') (y := x) ((norm_star a).trans ha)
    ((norm_star a').trans ha') hy h0 h1 T1 (sa.le.trans t) (sa'.le.trans t')
  have c1 : chord η 1 (star a) = star (chord η 1 a) := by rw [star_chord, star_one]
  have c2 : star (chord η 1 (star a')) = chord η 1 a' := by rw [star_chord, star_one, star_star]
  have c3 : star (chord η (star a) 1) = chord η a 1 := by rw [star_chord, star_one, star_star]
  have c4 : chord η (star a') 1 = star (chord η a' 1) := by rw [star_chord, star_one]
  rw [c1, c2, c3, c4, sa, ← star_sub, norm_star, norm_sub_rev y x] at f2
  -- the ends
  have b1 : ‖chord η a 1‖ ≤ 1 := norm_chord_le ha norm_one h0 h1
  have b2 : ‖chord η a' 1‖ ≤ 1 := norm_chord_le ha' norm_one h0 h1
  have b3 : ‖chord η 1 a'‖ ≤ 1 := norm_chord_le norm_one ha' h0 h1
  have b4 : ‖chord η 1 a‖ ≤ 1 := norm_chord_le norm_one ha h0 h1
  have g1 : ‖star (chord η a 1) * (u - y) * chord η a' 1‖ ≤ ‖u - y‖ := by
    rw [norm_mul, norm_mul, norm_star]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) b2).trans
      (mul_le_of_le_one_left (norm_nonneg _) b1)
  have g2 : ‖star (chord η 1 a) * (u - y) * chord η 1 a'‖ ≤ ‖u - y‖ := by
    rw [norm_mul, norm_mul, norm_star]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) b3).trans
      (mul_le_of_le_one_left (norm_nonneg _) b4)
  have hh : |2 * η - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have dc : ∀ c : ℍ, ‖c - 1‖ ≤ T → ‖chord η 1 c - chord η c 1‖ ≤ T := fun c hc ↦ by
    have h2 : chord η 1 c - chord η c 1 = (2 * η - 1) • (c - 1) := by
      unfold chord
      module
    rw [h2, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans hc
  have g3 : ‖star (chord η 1 a) * (u - y) * chord η 1 a' -
      star (chord η a 1) * (u - y) * chord η a' 1‖ ≤ 2 * (T * ‖u - y‖) := by
    have h2 : star (chord η 1 a) * (u - y) * chord η 1 a' -
        star (chord η a 1) * (u - y) * chord η a' 1 =
        star (chord η 1 a - chord η a 1) * (u - y) * chord η 1 a' +
          star (chord η a 1) * (u - y) * (chord η 1 a' - chord η a' 1) := by
      rw [star_sub]
      noncomm_ring
    rw [h2, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_star]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) b3).trans
        (mul_le_mul_of_nonneg_right (dc a t) (norm_nonneg _))
    · rw [norm_mul, norm_mul, norm_star, mul_comm]
      exact mul_le_mul (dc a' t') (mul_le_of_le_one_left (norm_nonneg _) b1)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) T0
  -- names for what has been found
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (‖chord η a 1‖ * ‖chord θ u y‖ * ‖chord η a' 1‖)⁻¹ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - η * (1 - η) * ‖a - 1‖ ^ 2 := ⟨_, rfl⟩
  rw [← hρ] at q1 q2 n2 n3
  rw [← hs] at f1 f2 n1
  have ρs : |ρ * s - 1| ≤ ρ * (4 / 3 * (η * (1 - η) * (T * ‖a - a'‖)) +
      2 * (η * (1 - η) * ‖u - y‖ ^ 2)) := by
    have h2 : ρ * (‖chord η a 1‖ * ‖chord θ u y‖ * ‖chord η a' 1‖) = 1 := by
      have h3 : ‖chord η a 1‖ * ‖chord θ u y‖ * ‖chord η a' 1‖ ≠ 0 := fun h ↦ by
        rw [hρ, h, inv_zero] at n2
        exact lt_irrefl _ n2
      rw [hρ, inv_mul_cancel₀ h3]
    have h4 : ρ * s - 1 = ρ * (s - ‖chord η a 1‖ * ‖chord θ u y‖ * ‖chord η a' 1‖) := by
      rw [mul_sub, h2]
    rw [h4, abs_mul, abs_of_nonneg n2.le]
    exact mul_le_mul_of_nonneg_left n1 n2.le
  obtain ⟨C₁, hC₁⟩ : ∃ C, C = (1 - η) • (chord η 1 a * x * star (chord η 1 a')) +
      η • (star (chord η a 1) * y * chord η a' 1) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = (1 - η) • (star (chord η 1 a) * y * chord η 1 a') +
      η • (chord η a 1 * x * star (chord η a' 1)) := ⟨_, rfl⟩
  obtain ⟨G₁, hG₁⟩ : ∃ G, G = star (chord η a 1) * (u - y) * chord η a' 1 := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G, G = star (chord η 1 a) * (u - y) * chord η 1 a' := ⟨_, rfl⟩
  rw [← hC₁] at f1 k1
  rw [← hC₂] at f2 k2
  rw [← hG₁] at g1 g3 k1
  rw [← hG₂] at g2 g3 k2
  have l1 : ‖(1 - η) • x + η • y‖ ≤ 1 := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, hx1, hy, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1']
    ring
  have l2 : ‖(1 - η) • y + η • x‖ ≤ 1 := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, hx1, hy, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1']
    ring
  have r1 : star (part η a 1) * part θ u y * part η a' 1 - ((1 - η) • x + η • y) =
      ρ • (C₁ - s • ((1 - η) • x + η • y) - (θ - η) • G₁) +
        (ρ * s - 1) • ((1 - η) • x + η • y) := by
    rw [q1, k1]
    module
  have r2 : star (part η 1 a) * part θ y u * part η 1 a' - ((1 - η) • y + η • x) =
      ρ • (C₂ - s • ((1 - η) • y + η • x) + (θ - η) • G₂) +
        (ρ * s - 1) • ((1 - η) • y + η • x) := by
    rw [q2, k2]
    module
  obtain ⟨e1, e3⟩ := framed_end_numbers hw z0 zw n2.le n3 T0 (norm_nonneg (x - 1))
    (norm_nonneg (y - 1)) (norm_nonneg (x - y)) (norm_nonneg (u - y)) hD hγ
  obtain ⟨e2, -⟩ := framed_end_numbers (D := ‖a - a'‖) (γ := γ) hw z0 zw n2.le n3 T0
    (norm_nonneg (y - 1)) (norm_nonneg (x - 1)) (norm_nonneg (x - y)) (norm_nonneg (u - y))
    (by rw [add_comm ‖y - 1‖]; exact hD) (by rw [add_comm ‖y - 1‖]; exact hγ)
  have o1 : ‖(θ - η) • G₁‖ ≤ κ * (η * (1 - η)) * ‖u - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hθ g1 (norm_nonneg _) z0
  have o2 : ‖(θ - η) • G₂‖ ≤ κ * (η * (1 - η)) * ‖u - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hθ g2 (norm_nonneg _) z0
  have o3 : ‖(θ - η) • (G₂ - G₁)‖ ≤ κ * (η * (1 - η)) * (2 * (T * ‖u - y‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hθ g3 (norm_nonneg _) z0
  have up : ∀ m : ℍ, ‖m‖ ≤ 1 → ‖(ρ * s - 1) • m‖ ≤ |ρ * s - 1| := fun m hm ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hm
  refine ⟨le_trans ?_ e1, le_trans ?_ e2, le_trans ?_ e3⟩
  · rw [r1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((up _ l1).trans ρs))
    rw [norm_smul, Real.norm_of_nonneg n2.le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add f1 o1)) n2.le
  · rw [r2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((up _ l2).trans ρs))
    rw [norm_smul, Real.norm_of_nonneg n2.le]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add f2 o2)) n2.le
  · have r3 : ρ • (C₁ - s • ((1 - η) • x + η • y) - (θ - η) • G₁) +
        (ρ * s - 1) • ((1 - η) • x + η • y) +
          (ρ • (C₂ - s • ((1 - η) • y + η • x) + (θ - η) • G₂) +
            (ρ * s - 1) • ((1 - η) • y + η • x)) =
        ρ • (C₁ - s • ((1 - η) • x + η • y) + (C₂ - s • ((1 - η) • y + η • x)) +
          (θ - η) • (G₂ - G₁)) +
            ((ρ * s - 1) • ((1 - η) • x + η • y) + (ρ * s - 1) • ((1 - η) • y + η • x)) := by
      module
    rw [r1, r2, r3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans
      (add_le_add ((up _ l1).trans ρs) ((up _ l2).trans ρs))))
    rw [norm_smul, Real.norm_of_nonneg n2.le]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add f1 f2)) o3)) n2.le

theorem part_mul_left {g : ℍ} (hg : ‖g‖ = 1) (x y : ℍ) (η : ℝ) :
    part η (g * x) (g * y) = g * part η x y := by
  unfold part
  rw [chord_mul_left, norm_mul, hg, one_mul, mul_smul_comm]

theorem part_mul_right {g : ℍ} (hg : ‖g‖ = 1) (x y : ℍ) (η : ℝ) :
    part η (x * g) (y * g) = part η x y * g := by
  unfold part
  rw [chord_mul_right, norm_mul, hg, mul_one, smul_mul_assoc]

/-- **(5) `framed_pair_le`.** THE TWO NEW FRAMED LINKS. The frames of the pairs have the numbers `T`
    between them, which may be large in the sum over the links of a cube. In the errors `T` has a
    partner in every term that is small in this sum. In the sum of the two new links the terms of
    the first order in the difference of the links are not there. -/
theorem framed_pair_le {r₁ r₂ r₁' r₂' U₁ U₂ v₁ v₂ : ℍ} (h₁ : ‖r₁‖ = 1) (h₂ : ‖r₂‖ = 1)
    (h₁' : ‖r₁'‖ = 1) (h₂' : ‖r₂'‖ = 1) (hU₁ : ‖U₁‖ = 1) (hU₂ : ‖U₂‖ = 1)
    (hv₁ : v₁ = star r₁ * U₁ * r₁') (hv₂ : v₂ = star r₂ * U₂ * r₂') {η θ κ T γ : ℝ} (h0 : 0 ≤ η)
    (h1 : η ≤ 1) (j0 : 0 ≤ θ) (j1 : θ ≤ 1) (hκ1 : κ ≤ 1) (hθ : |θ - η| ≤ κ * (η * (1 - η)))
    (T1 : T ≤ 1) (t : ‖r₁ - r₂‖ ≤ T) (t' : ‖r₁' - r₂'‖ ≤ T) (hd : ‖U₁ - U₂‖ ≤ 1)
    (hγ : ‖v₁ - v₂‖ + ‖U₁ - U₂‖ + T * (‖v₁ - 1‖ + ‖v₂ - 1‖) ≤ γ) :
    ‖star (part η r₁ r₂) * part θ U₁ U₂ * part η r₁' r₂' - ((1 - η) • v₁ + η • v₂)‖ ≤
        η * (1 - η) * (19 * (T * γ)) + 3 * (κ * (η * (1 - η)) * ‖U₁ - U₂‖) +
          η * (1 - η) * (5 * ‖U₁ - U₂‖ ^ 2) ∧
      ‖star (part η r₂ r₁) * part θ U₂ U₁ * part η r₂' r₁' - ((1 - η) • v₂ + η • v₁)‖ ≤
        η * (1 - η) * (19 * (T * γ)) + 3 * (κ * (η * (1 - η)) * ‖U₁ - U₂‖) +
          η * (1 - η) * (5 * ‖U₁ - U₂‖ ^ 2) ∧
      ‖star (part η r₁ r₂) * part θ U₁ U₂ * part η r₁' r₂' - ((1 - η) • v₁ + η • v₂) +
          (star (part η r₂ r₁) * part θ U₂ U₁ * part η r₂' r₁' - ((1 - η) • v₂ + η • v₁))‖ ≤
        η * (1 - η) * (42 * (T * γ) + 10 * ‖U₁ - U₂‖ ^ 2) := by
  have s₂ : ‖star r₂‖ = 1 := (norm_star r₂).trans h₂
  have s₂' : ‖star r₂'‖ = 1 := (norm_star r₂').trans h₂'
  have o₂ := star_mul_of_unit h₂
  have o₂' := star_mul_of_unit h₂'
  have p₂ := mul_star_of_unit h₂
  have p₂' := mul_star_of_unit h₂'
  have e1 : part η (star r₂ * r₁) 1 = star r₂ * part η r₁ r₂ := by
    rw [← part_mul_left s₂, o₂]
  have e1' : part η 1 (star r₂ * r₁) = star r₂ * part η r₂ r₁ := by
    rw [← part_mul_left s₂, o₂]
  have e2 : part η (star r₂' * r₁') 1 = star r₂' * part η r₁' r₂' := by
    rw [← part_mul_left s₂', o₂']
  have e2' : part η 1 (star r₂' * r₁') = star r₂' * part η r₂' r₁' := by
    rw [← part_mul_left s₂', o₂']
  have e3 : part θ (star r₂ * U₁ * r₂') v₂ = star r₂ * part θ U₁ U₂ * r₂' := by
    rw [hv₂, part_mul_right h₂', part_mul_left s₂]
  have e3' : part θ v₂ (star r₂ * U₁ * r₂') = star r₂ * part θ U₂ U₁ * r₂' := by
    rw [hv₂, part_mul_right h₂', part_mul_left s₂]
  have fold : ∀ p q p' : ℍ, star (star r₂ * p) * (star r₂ * q * r₂') * (star r₂' * p') =
      star p * q * p' := fun p q p' ↦ by
    calc star (star r₂ * p) * (star r₂ * q * r₂') * (star r₂' * p') =
          star p * (r₂ * star r₂) * q * (r₂' * star r₂') * p' := by
          rw [star_mul, star_star]
          noncomm_ring
      _ = star p * q * p' := by rw [p₂, p₂', mul_one, mul_one]
  have hx : v₁ = star (star r₂ * r₁) * (star r₂ * U₁ * r₂') * (star r₂' * r₁') := by
    rw [fold, hv₁]
  have n1 : ‖star r₂ * r₁ - 1‖ = ‖r₁ - r₂‖ := by
    rw [← o₂, ← mul_sub, norm_mul, s₂, one_mul]
  have n1' : ‖star r₂' * r₁' - 1‖ = ‖r₁' - r₂'‖ := by
    rw [← o₂', ← mul_sub, norm_mul, s₂', one_mul]
  have n2 : ‖star r₂ * U₁ * r₂' - v₂‖ = ‖U₁ - U₂‖ := by
    rw [hv₂, ← sub_mul, ← mul_sub, norm_mul, norm_mul, s₂, h₂', one_mul, mul_one]
  have hv : ‖v₂‖ = 1 := by
    rw [hv₂, norm_mul, norm_mul, s₂, hU₂, h₂', one_mul, one_mul]
  have key := turned_pair_le (a := star r₂ * r₁) (a' := star r₂' * r₁') (u := star r₂ * U₁ * r₂')
    (y := v₂) (γ := γ) (by rw [norm_mul, s₂, h₁, one_mul]) (by rw [norm_mul, s₂', h₁', one_mul])
    (by rw [norm_mul, norm_mul, s₂, hU₁, h₂', one_mul, one_mul]) hv hx h0 h1 j0 j1 hκ1 hθ T1
    (n1.le.trans t) (n1'.le.trans t') (n2.le.trans hd) (by rw [n2]; exact hγ)
  rw [n2, e1, e1', e2, e2', e3, e3', fold, fold] at key
  exact key

end FramedLink

/-! ## Section 6. The excess of the frames of a cube -/

section Excess

variable {ι Z : Type*} (s : Finset ι) (p q : ι → Z)

/-- **(6) `frameSum`.** The sum over the links of the squared distances of the framed links from the
    unit, when the framed links `v` are turned once more by the frame `h`. -/
def frameSum (v : ι → ℍ) (h : Z → ℍ) : ℝ := ∑ i ∈ s, ‖star (h (p i)) * v i * h (q i) - 1‖ ^ 2

/-- **(6) `lift`.** What a frame adds to the unit at a link. -/
def lift (h : Z → ℍ) (i : ι) : ℍ := h (p i) * star (h (q i)) - 1

variable {s p q}

theorem sq_turn_eq {a b v : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖star a * v * b - 1‖ ^ 2 = ‖v - 1‖ ^ 2 - 2 * inner ℝ v (a * star b - 1) := by
  have h2 : ‖star a * v * b - 1‖ = ‖v - a * star b‖ := by
    have h3 : star a * v * b - 1 = star a * (v - a * star b) * b := by
      rw [mul_sub, sub_mul, ← mul_assoc (star a) a, star_mul_of_unit ha, one_mul,
        star_mul_of_unit hb]
    rw [h3, norm_mul, norm_mul, norm_star, ha, hb, one_mul, mul_one]
  have h4 : ‖a * star b‖ = 1 := by rw [norm_mul, norm_star, ha, hb, one_mul]
  rw [h2, norm_sub_sq_real, norm_sub_sq_real, h4, norm_one, inner_sub_right]
  ring

theorem frameSum_eq {v : ι → ℍ} {h : Z → ℍ} (hh : ∀ z, ‖h z‖ = 1) :
    frameSum s p q v h = frameSum s p q v 1 - 2 * ∑ i ∈ s, inner ℝ (v i) (lift p q h i) := by
  unfold frameSum
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sq_turn_eq (hh _) (hh _), Pi.one_apply, Pi.one_apply, star_one, one_mul, mul_one]
  rfl

theorem norm_lift_le {a b v : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a * star b - 1‖ ≤ ‖v - 1‖ + ‖star a * v * b - 1‖ := by
  have h2 : a * star b - 1 = (v - 1) - a * (star a * v * b - 1) * star b := by
    have h3 : a * (star a * v * b - 1) * star b = (a * star a) * v * (b * star b) -
        a * star b := by noncomm_ring
    rw [h3, mul_star_of_unit ha, mul_star_of_unit hb, one_mul, mul_one]
    abel
  rw [h2]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [norm_mul, norm_mul, norm_star, ha, hb, one_mul, mul_one]

/-- **(6) `sum_sq_lift_le`.** A frame that does not raise the sum adds little to the unit. -/
theorem sum_sq_lift_le {v : ι → ℍ} {h : Z → ℍ} (hh : ∀ z, ‖h z‖ = 1)
    (hle : frameSum s p q v h ≤ frameSum s p q v 1) :
    ∑ i ∈ s, ‖lift p q h i‖ ^ 2 ≤ 4 * frameSum s p q v 1 := by
  have h2 : ∑ i ∈ s, ‖lift p q h i‖ ^ 2 ≤
      ∑ i ∈ s, (2 * ‖v i - 1‖ ^ 2 + 2 * ‖star (h (p i)) * v i * h (q i) - 1‖ ^ 2) := by
    refine sum_le_sum fun i _ ↦ ?_
    have h3 := norm_lift_le (v := v i) (hh (p i)) (hh (q i))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    refine h4.trans ?_
    nlinarith [sq_nonneg (‖v i - 1‖ - ‖star (h (p i)) * v i * h (q i) - 1‖)]
  have h5 : frameSum s p q v 1 = ∑ i ∈ s, ‖v i - 1‖ ^ 2 := by
    unfold frameSum
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Pi.one_apply, Pi.one_apply, star_one, one_mul, mul_one]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← h5] at h2
  unfold frameSum at hle h2 ⊢
  linarith

/-- **(6) `excess_pair_le`.** THE EXCESS OF THE FRAMES OF THE TWO NEW PAIRS. The numbers `m₁`, `m₂`
    are below the sums of the old framed links in every frame; `h₁`, `h₂` are any frames. The excess
    of a frame is the largest value of a linear function of the framed links, so it is convex. -/
theorem excess_pair_le {v₁ v₂ v₁' v₂' e₁ e₂ : ι → ℍ} {h₁ h₂ : Z → ℍ} {η m₁ m₂ : ℝ} (h0 : 0 ≤ η)
    (h1 : η ≤ 1) (he₁ : ∀ i ∈ s, v₁' i = (1 - η) • v₁ i + η • v₂ i + e₁ i)
    (he₂ : ∀ i ∈ s, v₂' i = (1 - η) • v₂ i + η • v₁ i + e₂ i) (hh₁ : ∀ z, ‖h₁ z‖ = 1)
    (hh₂ : ∀ z, ‖h₂ z‖ = 1) (hm₁ : ∀ h : Z → ℍ, (∀ z, ‖h z‖ = 1) → m₁ ≤ frameSum s p q v₁ h)
    (hm₂ : ∀ h : Z → ℍ, (∀ z, ‖h z‖ = 1) → m₂ ≤ frameSum s p q v₂ h) :
    (frameSum s p q v₁' 1 - frameSum s p q v₁' h₁) +
        (frameSum s p q v₂' 1 - frameSum s p q v₂' h₂) ≤
      (frameSum s p q v₁ 1 - m₁) + (frameSum s p q v₂ 1 - m₂) +
        2 * ∑ i ∈ s, inner ℝ (e₁ i + e₂ i) (lift p q h₁ i) +
          2 * ∑ i ∈ s, inner ℝ (e₂ i) (lift p q h₂ i - lift p q h₁ i) := by
  have a1 := hm₁ h₁ hh₁
  have a2 := hm₁ h₂ hh₂
  have a3 := hm₂ h₁ hh₁
  have a4 := hm₂ h₂ hh₂
  rw [frameSum_eq hh₁] at a1 a3 ⊢
  rw [frameSum_eq hh₂] at a2 a4 ⊢
  have h1' : 0 ≤ 1 - η := sub_nonneg.mpr h1
  have b1 := mul_le_mul_of_nonneg_left a1 h1'
  have b2 := mul_le_mul_of_nonneg_left a2 h0
  have b3 := mul_le_mul_of_nonneg_left a3 h0
  have b4 := mul_le_mul_of_nonneg_left a4 h1'
  have key : ∑ i ∈ s, inner ℝ (v₁' i) (lift p q h₁ i) + ∑ i ∈ s, inner ℝ (v₂' i) (lift p q h₂ i) =
      (1 - η) * ∑ i ∈ s, inner ℝ (v₁ i) (lift p q h₁ i) +
        η * ∑ i ∈ s, inner ℝ (v₁ i) (lift p q h₂ i) +
          η * ∑ i ∈ s, inner ℝ (v₂ i) (lift p q h₁ i) +
            (1 - η) * ∑ i ∈ s, inner ℝ (v₂ i) (lift p q h₂ i) +
              ∑ i ∈ s, inner ℝ (e₁ i + e₂ i) (lift p q h₁ i) +
                ∑ i ∈ s, inner ℝ (e₂ i) (lift p q h₂ i - lift p q h₁ i) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [he₁ i hi, he₂ i hi]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left]
    ring
  linarith

/-- The difference of what two frames add, seen from the frame between them. -/
theorem norm_lift_sub_lift {h₁ h₂ : Z → ℍ} (hh₁ : ∀ z, ‖h₁ z‖ = 1) (hh₂ : ∀ z, ‖h₂ z‖ = 1)
    (i : ι) :
    ‖lift p q h₂ i - lift p q h₁ i‖ =
      ‖star (h₁ (p i)) * h₂ (p i) - star (h₁ (q i)) * h₂ (q i)‖ := by
  have h3 : star (h₁ (p i)) * (lift p q h₂ i - lift p q h₁ i) * h₂ (q i) =
      star (h₁ (p i)) * h₂ (p i) - star (h₁ (q i)) * h₂ (q i) := by
    unfold lift
    have h4 : star (h₁ (p i)) * (h₂ (p i) * star (h₂ (q i)) - 1 -
        (h₁ (p i) * star (h₁ (q i)) - 1)) * h₂ (q i) =
        star (h₁ (p i)) * h₂ (p i) * (star (h₂ (q i)) * h₂ (q i)) -
          (star (h₁ (p i)) * h₁ (p i)) * star (h₁ (q i)) * h₂ (q i) := by noncomm_ring
    rw [h4, star_mul_of_unit (hh₂ _), star_mul_of_unit (hh₁ _), mul_one, one_mul]
  rw [← h3, norm_mul, norm_mul, norm_star, hh₁, hh₂, one_mul, mul_one]

/-- **(6) `sum_sq_lift_sub_le`.** Two least frames of two families of framed links are as near as
    the families. The two hypotheses on the frames are what the certificate of a least frame
    gives. -/
theorem sum_sq_lift_sub_le {v₁ v₂ : ι → ℍ} {h₁ h₂ : Z → ℍ} (hh₁ : ∀ z, ‖h₁ z‖ = 1)
    (hh₂ : ∀ z, ‖h₂ z‖ = 1)
    (c₁ : frameSum s p q v₁ h₁ + 1 / 2 * ∑ i ∈ s, ‖lift p q h₂ i - lift p q h₁ i‖ ^ 2 ≤
      frameSum s p q v₁ h₂)
    (c₂ : frameSum s p q v₂ h₂ + 1 / 2 * ∑ i ∈ s, ‖lift p q h₂ i - lift p q h₁ i‖ ^ 2 ≤
      frameSum s p q v₂ h₁) :
    ∑ i ∈ s, ‖lift p q h₂ i - lift p q h₁ i‖ ^ 2 ≤ 4 * ∑ i ∈ s, ‖v₁ i - v₂ i‖ ^ 2 := by
  rw [frameSum_eq hh₁, frameSum_eq hh₂] at c₁
  rw [frameSum_eq hh₂, frameSum_eq hh₁] at c₂
  have key : ∑ i ∈ s, inner ℝ (v₁ i) (lift p q h₁ i) - ∑ i ∈ s, inner ℝ (v₁ i) (lift p q h₂ i) +
      (∑ i ∈ s, inner ℝ (v₂ i) (lift p q h₂ i) - ∑ i ∈ s, inner ℝ (v₂ i) (lift p q h₁ i)) ≤
        ∑ i ∈ s, ‖v₁ i - v₂ i‖ ^ 2 + 1 / 4 * ∑ i ∈ s, ‖lift p q h₂ i - lift p q h₁ i‖ ^ 2 := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have h2 : inner ℝ (v₁ i) (lift p q h₁ i) - inner ℝ (v₁ i) (lift p q h₂ i) +
        (inner ℝ (v₂ i) (lift p q h₂ i) - inner ℝ (v₂ i) (lift p q h₁ i)) =
        -inner ℝ (v₁ i - v₂ i) (lift p q h₂ i - lift p q h₁ i) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    have h3 := (neg_le_abs _).trans (abs_real_inner_le_norm (v₁ i - v₂ i)
      (lift p q h₂ i - lift p q h₁ i))
    rw [h2]
    nlinarith [sq_nonneg (‖v₁ i - v₂ i‖ - 1 / 2 * ‖lift p q h₂ i - lift p q h₁ i‖)]
  linarith

end Excess

end

end Aperanton.TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D
