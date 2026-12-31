/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLeastFrameOfAFieldOfSmallEnergyOnABoxExists4D
import Aperanton.TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D
import Aperanton.TwoFieldsOnOneBoxAndTheLargestDifferenceOfTheTransitionsBetweenTwoBoxes4D
/-!
# A frame that cannot be lowered by much is regular in one box of a block step

Namespace `Aperanton.AFrameThatCannotBeLoweredByMuchIsRegularInOneBoxOfABlockStep4D`.

## What it binds

A box of four dimensions with the sites `sites k`, a block `A` of `l ^ 4` of them, a field of unit
quaternions `u` on its links, and finitely many families of words `W j a` for the sites `a` of the
block, with unit quaternions `V j`: the framed lines of the coarse links that meet in one coarse
site, without the frame of this site, and the coarse links. `frameCost k A a W V u χ` is the energy
of the frame `χ` of this site with all else held: the sum over the links of the box of the squared
distances from one of the links in the frame, and `a` times the noises of the means
`wordMean A (W j) χ` of the words read in the frame. `size k v` is the sum over the four directions
of the root of the sum of `‖v - 1‖ ^ 4`.

## What it proves

1. `im_hub_eq`: AT A FRAME OF LEAST COST the imaginary part of the hub at a site is half of that of
   the pull of the noises, a sum with the factor `1 / l ^ 4`.
2. `noisy_certificate`: THE CERTIFICATE WITH THE NOISES. For a field of small size with such hubs
   every other frame costs more, by a part of the sum of the squares of its steps.
3. `size_of_leastCost`: A FRAME OF LEAST COST THAT IS NOT LARGE IS SMALL, and
   `exists_small_leastCost`: if the noises are small at one constant frame, a frame of least cost of
   small size exists.
4. `regular_frame`: A FRAME THAT CANNOT BE LOWERED BY MORE THAN `δ` IS REGULAR. If the field has a
   small energy, the frame an energy at most `b l ^ 2` and the means a distance at most `τ` from
   their coarse links, its size is at most 960 times the energy of the field, a number times
   `b + τ`, and `6 δ`.

## The proof

The noise is a convex function of the mean, so it lies above its tangent. The tangents of the noises
and the terms of the first order of the links cancel but for the distance of the mean of the other
frame from one constant, and a part of what the noises rise pays for this. For 3 the coarse links
are moved on convex combinations from the values at which the noises of the constant frame vanish to
the given ones: the frames of least cost form a closed set over this interval, and their size does
not enter the band between a small and a not small number.

## The row

Root 2961 has the certificate of a least frame of one field and root 2981 the existence of a least
frame of small size. Here the noises of the coarse links are part of the energy, and the frame need
not be of least cost.

## The constants at the values the hypotheses force

`256 (1600000 (1 + a₀)) ^ 2 (1664 b + 2 τ) ≤ 1` and the energy of the field at most `5 · 10 ^ (-9)`.
AGAINST THE QUANTITY IT STANDS BESIDE: `b` and `τ` are of the order of the energy of a coarse site
over a coarse field of small plaquettes, a number free of the side `l`, and `δ` is what the pair can
save.

## The controls

`u = 1`, `W = V = 1`: the frame one has no cost and the size zero. The forged claim leaves `6 δ`
out: a frame that is moved at one site of the field one refutes it for a small `a₀`.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`dot_eq_inner`; `dir`; `norm_dir`; `norm_smul_dir`; `inner_dir_self`; `rise`; `noise_eq_tangent`;
`rise_nonneg`; `rise_le`; `rise_ge`; `inner_pull`; `force_identity`; `sq_norm_im_le_of_linear`;
`baseMean`; `wordMean`; `spread`; `wordMean_mul`; `wordMean_one`; `wordMean_eq`; `spread_nonneg`;
`card_pos_of`; `sq_norm_baseMean_le`; `norm_baseMean_le_one`; `norm_rest_le`; `abs_norm_sub_one_le`;
`mul_spread_le`; `wordMean_update`; `wordMean_update_of_notMem`; `noiseGrad`; `norm_dir_le`;
`norm_noiseGrad_le_two`; `noise_nonneg_of_le`; `sq_norm_noiseGrad_le`; `frameCost`; `turn_by_one`;
`frameCost_one`; `frameCost_mul`; `force`; `norm_force_le`; `pullAt`; `norm_hub_le`;
`boxSum_update`; `noise_update_le`; `one_site`; `im_hub_eq`; `sum_im_hub`; `links_pairing`;
`sum_tangents`; `pull_term_ge`; `first_order_ge`; `sum_rise_ge`; `sum_noise_eq`;
`noisy_certificate`; `Held`; `LeastCost`; `boxSum_le_size`; `sum_steps_le_boxSum`; `wordMean_const`;
`frameCost_const`; `half_le_wordMean`; `sum_noiseGrad_le`; `leastCost_base`; `noise_of_leastCost`;
`least_facts`; `size_of_leastCost`; `way_unit`; `way_eq`; `steps_of_leastCost`;
`size_eq_of_leastCost`; `between`; `norm_between_le`; `noise_between`; `continuous_frameCost`;
`exists_leastCost`; `isClosed_least`; `exists_small_leastCost`; `size_turn_le`; `exists_unit_near`;
`two_mul_one_sub_inner`; `one_sub_inner_const_le`; `regular_frame`.

## The domain of the statements

Boxes whose sides differ by at most one, with at most `81 l ^ 4` sites; blocks of `l ^ 4` of them;
one to eight words at every site; unit quaternions.
-/

set_option autoImplicit false

namespace Aperanton.AFrameThatCannotBeLoweredByMuchIsRegularInOneBoxOfABlockStep4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (noise)
open Aperanton.LinkFieldsOnABox4D (Pt sites links up dn mem_sites mem_links up_mem_sites
  divPart)
open Aperanton.LeastFramesOnABox4D (LinkField UnitLinks UnitFrame turn energy size LeastFrame hub
  imPart turn_turn unitLinks_turn unitFrame_mul unitFrame_update energy_turn mul_star_of_unit
  star_mul_of_unit sq_norm_eq sq_norm_sub_one norm_turned re_ge_of_size sum_sqrt_imPart_le
  exists_const_frame sum_imPart_mul_inc_eq two_mul_sum_dot_le sum_re_turn_update sum_divPart_eq
  norm_im_le)
open Aperanton.LeastFramesOnABox4D renaming linkSum → boxSum, linkSum_turn → boxSum_turn,
  dot → pairH, dot_sub_right → pairH_sub_right
open Aperanton.ExistenceOfLeastFramesOnABox4D (exists_leastFrame_spec exists_side continuous_turn
  isCompact_unitFrames size_turn_const pow_four_add_le)
open Aperanton.ExistenceOfLeastFramesOnABox4D renaming continuous_linkSum → continuous_boxSum,
  continuous_size → continuous_boxSize
open Aperanton.TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D
  (norm_add_le_of_half)
open Aperanton.TwoFieldsOnOneBoxAndTheLargestDifferenceOfTheTransitionsBetweenTwoBoxes4D
  (size_le_hub)

/-! ## Section 1. A noise and its tangent -/

section Tangent

variable {M M' E J X W h χ q g : ℍ}

/-- The pairing of root 2961 is the inner product. -/
theorem dot_eq_inner (a b : ℍ) : Aperanton.LeastFramesOnABox4D.dot a b = inner ℝ a b := rfl

/-- **(1) `dir`.** The direction of a quaternion. -/
def dir (M : ℍ) : ℍ := ‖M‖⁻¹ • M

theorem norm_dir (h : 0 < ‖M‖) : ‖dir M‖ = 1 := by
  unfold dir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

theorem norm_smul_dir (h : 0 < ‖M‖) : ‖M‖ • dir M = M := by
  unfold dir
  rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

theorem inner_dir_self (h : 0 < ‖M‖) : inner ℝ (dir M) M = ‖M‖ := by
  unfold dir
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
    inv_mul_cancel₀ h.ne', one_mul]

/-- **(1) `rise`.** What the length of a mean rises above its tangent at `M`. -/
def rise (M M' : ℍ) : ℝ := ‖M'‖ - inner ℝ (dir M) M'

/-- **(1) `noise_eq_tangent`.** The noise is a convex function of the mean: its tangent and the
    rise. -/
theorem noise_eq_tangent (h : 0 < ‖M‖) (M' q : ℍ) :
    noise M' q = noise M q + inner ℝ (dir M - q) (M' - M) + rise M M' := by
  unfold noise rise
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_dir_self h, real_inner_comm q M',
    real_inner_comm q M]
  ring

theorem rise_nonneg (h : 0 < ‖M‖) (M' : ℍ) : 0 ≤ rise M M' := by
  have h1 := real_inner_le_norm (dir M) M'
  rw [norm_dir h, one_mul] at h1
  exact sub_nonneg.mpr h1

/-- The rise is of the second order in the move. -/
theorem rise_le (h : 1 / 2 ≤ ‖M‖) (E : ℍ) : rise M (M + E) ≤ ‖E‖ ^ 2 := by
  have h0 : 0 < ‖M‖ := lt_of_lt_of_le (by norm_num) h
  have h1 := norm_add_le_of_half (e := E) h
  unfold rise
  rw [inner_add_right, inner_dir_self h0]
  change _ ≤ ‖M‖ + inner ℝ (dir M) E + ‖E‖ ^ 2 at h1
  linarith

/-- **(1) `rise_ge`.** THE RISE FROM BELOW, when a mean is moved by a constant `q` up to an error:
    it pays for the distance of `q` from the unit. -/
theorem rise_ge {x : ℝ} (hM : 1 / 2 ≤ ‖M‖) (hM1 : ‖M‖ ≤ 1) (hE : ‖E‖ ≤ x) (hq : |‖q‖ - 1| ≤ x) :
    1 / 32 * ‖q - 1‖ ^ 2 - 10 * x ^ 2 ≤ rise M (star q * M + E) := by
  have h0 : 0 < ‖M‖ := lt_of_lt_of_le (by norm_num) hM
  have x0 : 0 ≤ x := (norm_nonneg _).trans hE
  have r0 := rise_nonneg h0 (star q * M + E)
  have hq1 := (abs_le.mp hq).2
  have c1 : ‖q - 1‖ ≤ ‖q‖ + 1 := by
    have h1 := norm_sub_le q 1
    rwa [norm_one] at h1
  by_cases hx : 1 / 8 < x
  · have c2 : ‖q - 1‖ ≤ 17 * x := by linarith
    have c3 := pow_le_pow_left₀ (norm_nonneg _) c2 2
    nlinarith only [c3, r0, sq_nonneg x]
  · have hx' : x ≤ 1 / 8 := not_lt.mp hx
    obtain ⟨N, hN⟩ : ∃ N, N = star q * M + E := ⟨_, rfl⟩
    rw [← hN] at r0 ⊢
    -- the length of the moved mean
    have n1 : ‖star q * M‖ = ‖q‖ * ‖M‖ := by rw [norm_mul, norm_star]
    have n2 : ‖N‖ ≤ 5 / 4 := by
      rw [hN]
      refine (norm_add_le _ _).trans ?_
      rw [n1]
      nlinarith only [mul_le_mul_of_nonneg_left hM1 (norm_nonneg q), hq1, hx', hE]
    have n3 : |‖M‖ - ‖N‖| ≤ 2 * x := by
      have a1 : |‖N‖ - ‖star q * M‖| ≤ x := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [hN, add_sub_cancel_left]
        exact hE
      have a2 : |‖star q * M‖ - ‖M‖| ≤ x := by
        rw [n1, show ‖q‖ * ‖M‖ - ‖M‖ = (‖q‖ - 1) * ‖M‖ by ring, abs_mul, abs_norm]
        exact (mul_le_of_le_one_right (abs_nonneg _) hM1).trans hq
      have a3 := abs_sub_le ‖N‖ ‖star q * M‖ ‖M‖
      rw [abs_sub_comm]
      linarith
    -- the part of the moved mean across the old direction
    have e1 : ‖N - ‖N‖ • dir M‖ ^ 2 = 2 * ‖N‖ * rise M N := by
      unfold rise
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_norm, norm_dir h0,
        real_inner_comm]
      ring
    have e2 : ‖M‖ • ((star q - 1) * dir M) = N - ‖N‖ • dir M - E - (‖M‖ - ‖N‖) • dir M := by
      have h1 := norm_smul_dir h0
      rw [hN, sub_smul, sub_mul, one_mul, smul_sub, ← mul_smul_comm, h1]
      abel
    have c2 : 1 / 2 * ‖q - 1‖ ≤ ‖N - ‖N‖ • dir M‖ + 3 * x := by
      have h1 : ‖star q - 1‖ = ‖q - 1‖ := by
        rw [← norm_star (q - 1), star_sub, star_one]
      have h2 : ‖M‖ * ‖q - 1‖ ≤ ‖N - ‖N‖ • dir M‖ + ‖E‖ + ‖(‖M‖ - ‖N‖) • dir M‖ := by
        have h3 : ‖‖M‖ • ((star q - 1) * dir M)‖ = ‖M‖ * ‖q - 1‖ := by
          rw [norm_smul, norm_norm, norm_mul, norm_dir h0, mul_one, h1]
        rw [← h3, e2]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      rw [norm_smul, norm_dir h0, mul_one, Real.norm_eq_abs] at h2
      have h3 := mul_le_mul_of_nonneg_right hM (norm_nonneg (q - 1))
      linarith
    have c3 := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / 2 * ‖q - 1‖) c2 2
    have c4 := mul_le_mul_of_nonneg_right n2 r0
    nlinarith only [c3, c4, e1, sq_nonneg (‖N - ‖N‖ • dir M‖ - 3 * x), sq_nonneg x,
      sq_nonneg ‖q - 1‖]

/-- A pull by a frame against a quaternion, read as a pairing with the frame. -/
theorem inner_pull (X h W : ℍ) : inner ℝ X (star h * W) = inner ℝ (W * star X) h := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- The two terms of the first order at a place, for a frame `χ` and a constant `q`. -/
theorem force_identity (hχ : ‖χ‖ = 1) (J q : ℍ) :
    inner ℝ (J.im * χ) q + inner ℝ J (χ - 1) =
      inner ℝ (J.im * χ) (q - 1) - J.re * ‖χ - 1‖ ^ 2 / 2 := by
  have h1 := sq_norm_eq χ
  rw [hχ] at h1
  rw [sq_norm_sub_one, hχ]
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one, Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
  ring

/-- **(1) `sq_norm_im_le_of_linear`.** If no unit quaternion near the unit gains more than `δ`
    from a linear function, up to a term of the second order, its imaginary part is small. -/
theorem sq_norm_im_le_of_linear {B : ℍ} {K c δ : ℝ} (hB : ‖B‖ ≤ K) (c0 : 0 ≤ c)
    (h : ∀ g : ℍ, ‖g‖ = 1 → inner ℝ B (g - 1) ≤ δ + c * ‖g - 1‖ ^ 2) :
    ‖B.im‖ ^ 2 ≤ 8 * (c + K) * δ := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans hB
  have d0 : 0 ≤ δ := by
    have h1 := h 1 norm_one
    rwa [sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h1
  obtain ⟨m, hm⟩ : ∃ m, m = ‖B.im‖ := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by
    rw [hm]
    exact norm_nonneg _
  have mK : m ≤ K := by
    rw [hm]
    exact (norm_im_le B).trans hB
  rw [← hm]
  by_cases hm0 : m = 0
  · rw [hm0, zero_pow two_ne_zero]
    positivity
  · have mp : 0 < m := lt_of_le_of_ne m0 (Ne.symm hm0)
    have cK : 0 < c + K := by linarith
    -- a unit quaternion near the unit in the direction of the imaginary part
    obtain ⟨s, hs⟩ : ∃ s, s = 1 / (4 * (c + K)) := ⟨_, rfl⟩
    have s0 : 0 < s := by
      rw [hs]
      positivity
    have hsc : s * (4 * (c + K)) = 1 := by
      rw [hs]
      field_simp
    have hsm : s * m ≤ 1 / 4 := by
      have a1 := mul_le_mul_of_nonneg_left mK s0.le
      have a2 := mul_nonneg s0.le c0
      linarith only [hsc, a1, a2]
    have x1 : ‖(1 : ℍ) + s • B.im‖ ^ 2 = 1 + (s * m) ^ 2 := by
      have h1 : inner ℝ (1 : ℍ) (s • B.im) = 0 := by
        simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star,
          Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_smul,
          Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_one,
          Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, Quaternion.re_im,
          smul_eq_mul]
        ring
      rw [norm_add_sq_real, h1, norm_one, norm_smul, Real.norm_of_nonneg s0.le, ← hm]
      ring
    obtain ⟨r, hr⟩ : ∃ r, r = ‖(1 : ℍ) + s • B.im‖ := ⟨_, rfl⟩
    rw [← hr] at x1
    have r0 : 0 ≤ r := by
      rw [hr]
      exact norm_nonneg _
    have r1 : 1 ≤ r := by nlinarith only [x1, sq_nonneg (s * m), r0]
    have r2 : r ≤ 1 + (s * m) ^ 2 / 2 := by nlinarith only [x1, r1, sq_nonneg (s * m)]
    have g1 : ‖r⁻¹ • ((1 : ℍ) + s • B.im)‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg r0, ← hr, inv_mul_cancel₀ (by linarith)]
    have h2 := h _ g1
    have i1 : inner ℝ B (s • B.im) = s * m ^ 2 := by
      have h3 : inner ℝ B B.im = ‖B.im‖ ^ 2 := by
        rw [sq_norm_eq B.im]
        simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star,
          Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_im,
          Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
        ring
      rw [real_inner_smul_right, h3, hm]
    have i2 : r * inner ℝ B (r⁻¹ • ((1 : ℍ) + s • B.im) - 1) = s * m ^ 2 - (r - 1) * B.re := by
      have h3 : inner ℝ B 1 = B.re := by
        rw [Quaternion.inner_def, star_one, mul_one]
      rw [inner_sub_right, real_inner_smul_right, inner_add_right, i1, h3, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ (by linarith), one_mul]
      ring
    have i3 : ‖r⁻¹ • ((1 : ℍ) + s • B.im) - 1‖ ^ 2 ≤ (s * m) ^ 2 := by
      have h3 : (r⁻¹ • ((1 : ℍ) + s • B.im)).re = r⁻¹ := by
        simp only [Quaternion.re_smul, Quaternion.re_add, Quaternion.re_one, Quaternion.re_im,
          smul_eq_mul, mul_zero, add_zero, mul_one]
      rw [sq_norm_sub_one, g1, h3]
      have h5 : r⁻¹ * r = 1 := inv_mul_cancel₀ (by linarith)
      have h6 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ r1
      nlinarith only [h5, h6, r2, r1, sq_nonneg (s * m)]
    have b1 : B.re ≤ K :=
      ((le_abs_self _).trans (Aperanton.LeastFramesOnABox4D.abs_re_le B)).trans hB
    have h3 := mul_le_mul_of_nonneg_left h2 r0
    rw [i2] at h3
    have h5 := mul_le_mul_of_nonneg_left i3 c0
    have r3 : r ≤ 33 / 32 := by
      have a1 := pow_le_pow_left₀ (mul_nonneg s0.le m0) hsm 2
      linarith only [r2, a1]
    have h6 : (r - 1) * B.re ≤ (s * m) ^ 2 / 2 * K := by
      have a1 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ r - 1)
      have a2 := mul_le_mul_of_nonneg_right (by linarith : r - 1 ≤ (s * m) ^ 2 / 2) K0
      linarith
    have h7 : r * (δ + c * ‖r⁻¹ • ((1 : ℍ) + s • B.im) - 1‖ ^ 2) ≤
        33 / 32 * (δ + c * (s * m) ^ 2) :=
      mul_le_mul r3 (by linarith) (by positivity) (by norm_num)
    have h8 : s * m ^ 2 ≤ 33 / 32 * δ + (33 / 32 * c + K / 2) * (s * m) ^ 2 := by linarith
    have h9 : (33 / 32 * c + K / 2) * (s * m) ^ 2 ≤ 33 / 128 * (s * m ^ 2) := by
      have a1 : (33 / 32 * c + K / 2) * s ≤ 33 / 128 := by
        nlinarith only [hsc, mul_nonneg s0.le K0]
      have a2 := mul_le_mul_of_nonneg_right a1 (mul_nonneg s0.le (sq_nonneg m))
      nlinarith only [a2]
    have h10 : s * m ^ 2 ≤ 2 * δ := by linarith only [h8, h9, d0]
    have h11 := mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ 4 * (c + K))
    have h12 : 4 * (c + K) * (s * m ^ 2) = m ^ 2 := by
      have e1 : 4 * (c + K) * (s * m ^ 2) = s * (4 * (c + K)) * m ^ 2 := by ring
      rw [e1, hsc, one_mul]
    rw [h12] at h11
    linarith only [h11]

end Tangent

/-! ## Section 2. The mean of the words of a block, read in a frame -/

section Means

variable {A : Finset Pt} {W χ : Pt → ℍ} {M V q g : ℍ} {z k : Pt} {l : ℝ}

/-- **(2) `baseMean`.** The mean of a family of quaternions over a block of places. -/
def baseMean (A : Finset Pt) (W : Pt → ℍ) : ℍ := (#A : ℝ)⁻¹ • ∑ a ∈ A, W a

/-- **(2) `wordMean`.** The same mean with the words read in the frame `χ` at their places. -/
def wordMean (A : Finset Pt) (W χ : Pt → ℍ) : ℍ := baseMean A fun a ↦ star (χ a) * W a

/-- **(2) `spread`.** The mean over the block of the squared distances of a frame from `q`. -/
def spread (A : Finset Pt) (χ : Pt → ℍ) (q : ℍ) : ℝ := (#A : ℝ)⁻¹ * ∑ a ∈ A, ‖χ a - q‖ ^ 2

theorem wordMean_mul (A : Finset Pt) (W χ ζ : Pt → ℍ) :
    wordMean A W (fun a ↦ χ a * ζ a) = wordMean A (fun a ↦ star (χ a) * W a) ζ := by
  refine congrArg (baseMean A) (funext fun a ↦ ?_)
  exact (congrArg (fun x : ℍ ↦ x * W a) (star_mul (χ a) (ζ a))).trans (mul_assoc _ _ _)

theorem wordMean_one (A : Finset Pt) (W : Pt → ℍ) :
    wordMean A W (fun _ ↦ 1) = baseMean A W := by
  refine congrArg (baseMean A) (funext fun a ↦ ?_)
  exact (congrArg (fun x : ℍ ↦ x * W a) (star_one ℍ)).trans (one_mul _)

/-- A mean in a frame near a constant `q`. -/
theorem wordMean_eq (A : Finset Pt) (W χ : Pt → ℍ) (q : ℍ) :
    wordMean A W χ = star q * baseMean A W + baseMean A fun a ↦ star (χ a - q) * W a := by
  have h : ∀ a, star (χ a) * W a = star q * W a + star (χ a - q) * W a := fun a ↦ by
    rw [star_sub, sub_mul, add_sub_cancel]
  unfold wordMean baseMean
  rw [mul_smul_comm, ← smul_add, mul_sum, ← sum_add_distrib]
  exact congrArg (fun s : ℍ ↦ (#A : ℝ)⁻¹ • s) (sum_congr rfl fun a _ ↦ h a)

theorem spread_nonneg (A : Finset Pt) (χ : Pt → ℍ) (q : ℍ) : 0 ≤ spread A χ q :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem card_pos_of (hA : A.Nonempty) : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos

/-- The square of a mean is at most the mean of the squares. -/
theorem sq_norm_baseMean_le (hA : A.Nonempty) {G : Pt → ℝ} (h : ∀ a ∈ A, ‖W a‖ ≤ G a) :
    ‖baseMean A W‖ ^ 2 ≤ (#A : ℝ)⁻¹ * ∑ a ∈ A, G a ^ 2 := by
  have hc := card_pos_of hA
  have h1 : ‖baseMean A W‖ ≤ (#A : ℝ)⁻¹ * ∑ a ∈ A, G a := by
    unfold baseMean
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ h) (inv_nonneg.mpr hc.le)
  have h2 : (∑ a ∈ A, G a) ^ 2 ≤ #A * ∑ a ∈ A, G a ^ 2 := sq_sum_le_card_mul_sum_sq
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rw [mul_pow, sq ((#A : ℝ)⁻¹), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le)
  rw [inv_mul_le_iff₀ hc]
  exact h2

theorem norm_baseMean_le_one (hA : A.Nonempty) (hW : ∀ a, ‖W a‖ = 1) : ‖baseMean A W‖ ≤ 1 := by
  have hc := card_pos_of hA
  have h1 := sq_norm_baseMean_le (G := fun _ ↦ 1) hA fun a _ ↦ (hW a).le
  rw [one_pow, sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc.ne'] at h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h1

/-- What a frame near a constant leaves of a mean. -/
theorem norm_rest_le (hA : A.Nonempty) (hW : ∀ a, ‖W a‖ = 1) (χ : Pt → ℍ) (q : ℍ) :
    ‖baseMean A fun a ↦ star (χ a - q) * W a‖ ≤ √(spread A χ q) := by
  have h : ‖baseMean A fun a ↦ star (χ a - q) * W a‖ ^ 2 ≤ spread A χ q :=
    sq_norm_baseMean_le (G := fun a ↦ ‖χ a - q‖) hA fun a _ ↦ le_of_eq (by
      rw [norm_mul, norm_star, hW a, mul_one])
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- A constant near a frame has a length near one. -/
theorem abs_norm_sub_one_le (hA : A.Nonempty) (hχ : UnitFrame χ) (q : ℍ) :
    |‖q‖ - 1| ≤ √(spread A χ q) := by
  have hc := card_pos_of hA
  have h1 : (#A : ℝ) * (‖q‖ - 1) ^ 2 ≤ ∑ a ∈ A, ‖χ a - q‖ ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a _ ↦ ?_
    have h := abs_norm_sub_norm_le (χ a) q
    rw [hχ a, abs_sub_comm] at h
    rw [← sq_abs (‖q‖ - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine Real.abs_le_sqrt ?_
  unfold spread
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact h1

/-- **(2) `mul_spread_le`.** The mean of the squares over a block of `l ^ 4` places, by the fourth
    powers over the box. -/
theorem mul_spread_le (hl : 0 < l) (hA : (#A : ℝ) = l ^ 4) (hAk : A ⊆ sites k) (χ : Pt → ℍ)
    (q : ℍ) : l ^ 2 * spread A χ q ≤ √(∑ y ∈ sites k, ‖χ y - q‖ ^ 4) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ a ∈ A, ‖χ a - q‖ ^ 2 := ⟨_, rfl⟩
  have h1 : S ^ 2 ≤ #A * ∑ a ∈ A, (‖χ a - q‖ ^ 2) ^ 2 := by
    rw [hS]
    exact sq_sum_le_card_mul_sum_sq
  have h2 : ∑ a ∈ A, (‖χ a - q‖ ^ 2) ^ 2 ≤ ∑ y ∈ sites k, ‖χ y - q‖ ^ 4 := by
    refine (sum_le_sum_of_subset_of_nonneg hAk fun y _ _ ↦ sq_nonneg _).trans
      (le_of_eq (sum_congr rfl fun y _ ↦ ?_))
    ring
  have h3 : (l ^ 2 * spread A χ q) ^ 2 ≤ ∑ y ∈ sites k, ‖χ y - q‖ ^ 4 := by
    obtain ⟨t, ht⟩ : ∃ t, t = (l ^ 4)⁻¹ := ⟨_, rfl⟩
    have h : t * l ^ 4 = 1 := by
      rw [ht]
      exact inv_mul_cancel₀ (by positivity)
    have e : (l ^ 2 * spread A χ q) ^ 2 = t * S ^ 2 := by
      unfold spread
      rw [hA, ← ht, ← hS]
      linear_combination (t * S ^ 2) * h
    rw [e, ht, inv_mul_le_iff₀ (by positivity)]
    rw [hA] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact (le_abs_self _).trans (Real.abs_le_sqrt h3)

/-- A mean after one frame is turned. -/
theorem wordMean_update (hz : z ∈ A) (W : Pt → ℍ) (g : ℍ) :
    wordMean A W (Function.update (fun _ ↦ (1 : ℍ)) z g) =
      baseMean A W + (#A : ℝ)⁻¹ • (star (g - 1) * W z) := by
  have h := wordMean_eq A W (Function.update (fun _ ↦ (1 : ℍ)) z g) 1
  rw [star_one, one_mul] at h
  have e : ∑ a ∈ A, star (Function.update (fun _ ↦ (1 : ℍ)) z g a - 1) * W a =
      star (g - 1) * W z := by
    refine (sum_eq_single_of_mem z hz fun a _ ha ↦ ?_).trans ?_
    · rw [Function.update_of_ne ha, sub_self, star_zero, zero_mul]
    · rw [Function.update_self]
  rw [h]
  exact congrArg (fun s : ℍ ↦ baseMean A W + (#A : ℝ)⁻¹ • s) e

theorem wordMean_update_of_notMem (hz : z ∉ A) (W : Pt → ℍ) (g : ℍ) :
    wordMean A W (Function.update (fun _ ↦ (1 : ℍ)) z g) = baseMean A W := by
  rw [← wordMean_one]
  refine congrArg (fun s : ℍ ↦ (#A : ℝ)⁻¹ • s) (sum_congr rfl fun a ha ↦ ?_)
  have h : a ≠ z := fun h ↦ hz (h ▸ ha)
  change star (Function.update (fun _ ↦ (1 : ℍ)) z g a) * W a = star 1 * W a
  rw [Function.update_of_ne h]

/-- **(2) `noiseGrad`.** The gradient of the noise of a mean `M` against `V`. -/
def noiseGrad (M V : ℍ) : ℍ := dir M - V

theorem norm_dir_le (M : ℍ) : ‖dir M‖ ≤ 1 := by
  by_cases h : M = 0
  · unfold dir
    rw [h, smul_zero, norm_zero]
    exact zero_le_one
  · exact (norm_dir (norm_pos_iff.mpr h)).le

theorem norm_noiseGrad_le_two (hV : ‖V‖ ≤ 1) (M : ℍ) : ‖noiseGrad M V‖ ≤ 2 := by
  unfold noiseGrad
  have h1 := norm_sub_le (dir M) V
  have h2 := norm_dir_le M
  linarith

/-- The noise is not negative, also against a vector shorter than one. -/
theorem noise_nonneg_of_le (hV : ‖V‖ ≤ 1) (M : ℍ) : 0 ≤ noise M V := by
  unfold noise
  have h1 := real_inner_le_norm M V
  have h2 := mul_le_mul_of_nonneg_left hV (norm_nonneg M)
  linarith

theorem sq_norm_noiseGrad_le (hM : 1 / 2 ≤ ‖M‖) (hV : ‖V‖ ≤ 1) :
    ‖noiseGrad M V‖ ^ 2 ≤ 4 * noise M V := by
  have h0 : 0 < ‖M‖ := lt_of_lt_of_le (by norm_num) hM
  have h1 : inner ℝ M V = ‖M‖ * inner ℝ (dir M) V := by
    unfold dir
    rw [real_inner_smul_left, mul_inv_cancel_left₀ h0.ne']
  have h2 : inner ℝ (dir M) V ≤ 1 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_dir h0, one_mul]
    exact hV
  have h3 : ‖V‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hV
  unfold noiseGrad noise
  rw [norm_sub_sq_real, norm_dir h0, h1]
  nlinarith only [mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr h2), h3]

end Means

/-! ## Section 3. One site: the hub of a frame that cannot be lowered -/

section Site

variable {ι : Type*} [Fintype ι] {k z : Pt} {A : Finset Pt} {a δ : ℝ} {W : ι → Pt → ℍ}
  {V : ι → ℍ} {u v : LinkField} {χ ζ : Pt → ℍ} {g : ℍ}

/-- **(3) `frameCost`.** The energy of the frame `χ` of one coarse site, the field and all other
    frames held: the links of its box in the frame, and `a` times the noises of the coarse links at
    this site, whose words `W j` start (or end) in the block `A`. -/
def frameCost (k : Pt) (A : Finset Pt) (a : ℝ) (W : ι → Pt → ℍ) (V : ι → ℍ) (u : LinkField)
    (χ : Pt → ℍ) : ℝ :=
  boxSum k (turn χ u) + a * ∑ j, noise (wordMean A (W j) χ) (V j)

theorem turn_by_one (u : LinkField) : turn (fun _ ↦ (1 : ℍ)) u = u := by
  funext μ y
  change star (1 : ℍ) * u μ y * 1 = u μ y
  rw [star_one, one_mul, mul_one]

theorem frameCost_one (k : Pt) (A : Finset Pt) (a : ℝ) (W : ι → Pt → ℍ) (V : ι → ℍ)
    (u : LinkField) : frameCost k A a W V u (fun _ ↦ 1) =
      boxSum k u + a * ∑ j, noise (baseMean A (W j)) (V j) := by
  unfold frameCost
  rw [turn_by_one]
  exact congrArg (fun s : ℝ ↦ boxSum k u + a * s) (sum_congr rfl fun j _ ↦
    congrArg (fun m : ℍ ↦ noise m (V j)) (wordMean_one A (W j)))

/-- A frame in two steps. -/
theorem frameCost_mul (k : Pt) (A : Finset Pt) (a : ℝ) (W : ι → Pt → ℍ) (V : ι → ℍ)
    (u : LinkField) (χ ζ : Pt → ℍ) : frameCost k A a W V u (fun y ↦ χ y * ζ y) =
      frameCost k A a (fun j b ↦ star (χ b) * W j b) V (turn χ u) ζ := by
  unfold frameCost
  rw [turn_turn]
  exact congrArg (fun s : ℝ ↦ boxSum k (turn (fun y ↦ χ y * ζ y) u) + a * s)
    (sum_congr rfl fun j _ ↦ congrArg (fun m : ℍ ↦ noise m (V j)) (wordMean_mul A (W j) χ ζ))

/-- **(3) `force`.** What the noises pull at a site of the block, at the frame one. -/
def force (A : Finset Pt) (W : ι → Pt → ℍ) (V : ι → ℍ) (z : Pt) : ℍ :=
  ∑ j, W j z * star (noiseGrad (baseMean A (W j)) (V j))

theorem norm_force_le (hW : ∀ j b, ‖W j b‖ = 1) (A : Finset Pt) (V : ι → ℍ) (z : Pt) :
    ‖force A W V z‖ ≤ ∑ j, ‖noiseGrad (baseMean A (W j)) (V j)‖ :=
  norm_sum_le_of_le _ fun j _ ↦ le_of_eq (by rw [norm_mul, hW, one_mul, norm_star])

/-- The pull at a site: the force of the block, with its number; zero off the block. -/
def pullAt (A : Finset Pt) (a : ℝ) (W : ι → Pt → ℍ) (V : ι → ℍ) (z : Pt) : ℍ :=
  if z ∈ A then (a * (#A : ℝ)⁻¹) • force A W V z else 0

theorem norm_hub_le (hv : UnitLinks v) (k z : Pt) : ‖hub k v z‖ ≤ 8 := by
  have h : ∀ μ, ‖(if z μ + 1 < k μ then v μ z else 0) +
      (if 0 < z μ then star (v μ (dn z μ)) else 0)‖ ≤ 2 := fun μ ↦ by
    have h1 : ‖if z μ + 1 < k μ then v μ z else 0‖ ≤ 1 := by
      split_ifs
      · exact (hv μ z).le
      · rw [norm_zero]
        exact zero_le_one
    have h2 : ‖if 0 < z μ then star (v μ (dn z μ)) else 0‖ ≤ 1 := by
      split_ifs
      · rw [norm_star]
        exact (hv μ _).le
      · rw [norm_zero]
        exact zero_le_one
    exact (norm_add_le _ _).trans (by linarith)
  refine (norm_sum_le_of_le univ fun μ _ ↦ h μ).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The links of a box after one frame is turned. -/
theorem boxSum_update (hz : z ∈ sites k) (hg : ‖g‖ = 1) (v : LinkField) :
    boxSum k (turn (Function.update (fun _ ↦ (1 : ℍ)) z g) v) =
      boxSum k v - 2 * inner ℝ (hub k v z) (g - 1) := by
  have hχ := unitFrame_update hg z
  have e : ∀ v' : LinkField, (∀ μ y, ‖v' μ y‖ = ‖v μ y‖) →
      boxSum k v' = ∑ μ, ∑ y ∈ links k μ, (‖v μ y‖ ^ 2 + 1) -
        2 * ∑ μ, ∑ y ∈ links k μ, (v' μ y).re := by
    intro v' hv'
    unfold boxSum
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sq_norm_sub_one, hv']
  have h1 := e v fun _ _ ↦ rfl
  have h2 := e (turn (Function.update (fun _ ↦ (1 : ℍ)) z g) v) fun μ y ↦
    norm_turned (hχ y) (hχ (up y μ))
  rw [sum_re_turn_update hz, dot_eq_inner] at h2
  rw [h2, h1]
  ring

/-- The noise of one coarse link after one frame is turned. -/
theorem noise_update_le {X : Pt → ℍ} {T : ℍ} (hz : z ∈ A) (hX : ‖X z‖ = 1)
    (hM : 1 / 2 ≤ ‖baseMean A X‖) (g : ℍ) :
    noise (wordMean A X (Function.update (fun _ ↦ (1 : ℍ)) z g)) T ≤ noise (baseMean A X) T +
      ((#A : ℝ)⁻¹ * inner ℝ (X z * star (noiseGrad (baseMean A X) T)) (g - 1) +
        (#A : ℝ)⁻¹ ^ 2 * ‖g - 1‖ ^ 2) := by
  rw [wordMean_update hz]
  obtain ⟨M, hM'⟩ : ∃ M, M = baseMean A X := ⟨_, rfl⟩
  rw [← hM'] at hM ⊢
  have h0 : 0 < ‖M‖ := lt_of_lt_of_le (by norm_num) hM
  obtain ⟨E, hE⟩ : ∃ E, E = (#A : ℝ)⁻¹ • (star (g - 1) * X z) := ⟨_, rfl⟩
  have h1 := noise_eq_tangent h0 (M + E) T
  have h2 := rise_le hM E
  have h3 : inner ℝ (dir M - T) E = (#A : ℝ)⁻¹ * inner ℝ (X z * star (noiseGrad M T)) (g - 1) := by
    rw [hE, real_inner_smul_right, inner_pull]
    rfl
  have h4 : ‖E‖ ^ 2 = (#A : ℝ)⁻¹ ^ 2 * ‖g - 1‖ ^ 2 := by
    rw [hE, norm_smul, norm_mul, norm_star, hX, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← hE, h1, add_sub_cancel_left, h3]
  linarith only [h2, h4]

/-- **(3) `one_site`.** A frame that saves at most `δ` by a turn at one site has there a hub whose
    imaginary part is that of the pull of the noises, up to the square root of `δ`. -/
theorem one_site (a0 : 0 ≤ a) (hW : ∀ j b, ‖W j b‖ = 1) (hV : ∀ j, ‖V j‖ ≤ 1)
    (hM : ∀ j, 1 / 2 ≤ ‖baseMean A (W j)‖) (hv : UnitLinks v) (hz : z ∈ sites k)
    (h : ∀ χ, UnitFrame χ → frameCost k A a W V v (fun _ ↦ 1) ≤ frameCost k A a W V v χ + δ) :
    ‖((2 : ℝ) • hub k v z - pullAt A a W V z).im‖ ^ 2 ≤
      8 * (a * (Fintype.card ι * (#A : ℝ)⁻¹ ^ 2) +
        (16 + a * (#A : ℝ)⁻¹ * (2 * Fintype.card ι))) * δ := by
  have c0 : (0 : ℝ) ≤ (#A : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have m0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hF : ‖force A W V z‖ ≤ 2 * Fintype.card ι := by
    refine (norm_force_le hW A V z).trans
      ((sum_le_sum fun j _ ↦ norm_noiseGrad_le_two (hV j) _).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have hB : ‖(2 : ℝ) • hub k v z - pullAt A a W V z‖ ≤
      16 + a * (#A : ℝ)⁻¹ * (2 * Fintype.card ι) := by
    have h1 : ‖(2 : ℝ) • hub k v z‖ ≤ 16 := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [norm_hub_le hv k z]
    have h2 : ‖pullAt A a W V z‖ ≤ a * (#A : ℝ)⁻¹ * (2 * Fintype.card ι) := by
      unfold pullAt
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg a0 c0)]
        exact mul_le_mul_of_nonneg_left hF (mul_nonneg a0 c0)
      · rw [norm_zero]
        positivity
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  refine sq_norm_im_le_of_linear hB (by positivity) fun g hg ↦ ?_
  have h1 := h _ (unitFrame_update hg z)
  rw [frameCost_one] at h1
  unfold frameCost at h1
  rw [boxSum_update hz hg] at h1
  rw [inner_sub_left, real_inner_smul_left]
  by_cases hzA : z ∈ A
  · have h2 : ∑ j, noise (wordMean A (W j) (Function.update (fun _ ↦ (1 : ℍ)) z g)) (V j) ≤
        ∑ j, noise (baseMean A (W j)) (V j) + ((#A : ℝ)⁻¹ * inner ℝ (force A W V z) (g - 1) +
          Fintype.card ι * ((#A : ℝ)⁻¹ ^ 2 * ‖g - 1‖ ^ 2)) := by
      refine (sum_le_sum fun j _ ↦ noise_update_le hzA (hW j z) (hM j) g).trans (le_of_eq ?_)
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      unfold force
      rw [sum_inner]
    have h3 := mul_le_mul_of_nonneg_left h2 a0
    have e : inner ℝ (pullAt A a W V z) (g - 1) =
        a * ((#A : ℝ)⁻¹ * inner ℝ (force A W V z) (g - 1)) := by
      unfold pullAt
      rw [ite_eq_left hzA, real_inner_smul_left, mul_assoc]
    rw [e]
    have e2 : a * (Fintype.card ι * (#A : ℝ)⁻¹ ^ 2) * ‖g - 1‖ ^ 2 =
        a * (Fintype.card ι * ((#A : ℝ)⁻¹ ^ 2 * ‖g - 1‖ ^ 2)) := by ring
    rw [e2]
    rw [mul_add, mul_add] at h3
    linarith only [h1, h3]
  · have e : inner ℝ (pullAt A a W V z) (g - 1) = 0 := by
      unfold pullAt
      rw [ite_eq_right hzA, inner_zero_left]
    have h2 : ∑ j, noise (wordMean A (W j) (Function.update (fun _ ↦ (1 : ℍ)) z g)) (V j) =
        ∑ j, noise (baseMean A (W j)) (V j) := sum_congr rfl fun j _ ↦ by
      rw [wordMean_update_of_notMem hzA]
    rw [h2] at h1
    have h3 : 0 ≤ a * (Fintype.card ι * (#A : ℝ)⁻¹ ^ 2) * ‖g - 1‖ ^ 2 := by positivity
    rw [e]
    linarith only [h1, h3]

/-- **(3) `im_hub_eq`.** AT A FRAME OF LEAST COST the imaginary part of the hub is half of that of
    the pull. -/
theorem im_hub_eq (a0 : 0 ≤ a) (hW : ∀ j b, ‖W j b‖ = 1) (hV : ∀ j, ‖V j‖ ≤ 1)
    (hM : ∀ j, 1 / 2 ≤ ‖baseMean A (W j)‖) (hv : UnitLinks v) (hz : z ∈ sites k)
    (h : ∀ χ, UnitFrame χ → frameCost k A a W V v (fun _ ↦ 1) ≤ frameCost k A a W V v χ) :
    (2 : ℝ) • (hub k v z).im = (pullAt A a W V z).im := by
  have h1 := one_site (δ := 0) a0 hW hV hM hv hz fun χ hχ ↦ by
    rw [add_zero]
    exact h χ hχ
  rw [mul_zero] at h1
  have h2 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm h1 (sq_nonneg _)))
  rw [Quaternion.im_sub, Quaternion.im_smul] at h2
  exact sub_eq_zero.mp h2

end Site

/-! ## Section 4. The certificate with the noises -/

section Certificate

variable {ι : Type*} [Fintype ι] {k : Pt} {A : Finset Pt} {a a₀ l n Φ θ ψ : ℝ} {W : ι → Pt → ℍ}
  {V : ι → ℍ} {v : LinkField} {ζ J : Pt → ℍ}

/-- The imaginary parts of the hubs have the sum zero. -/
theorem sum_im_hub (k : Pt) (v : LinkField) : ∑ y ∈ sites k, (hub k v y).im = 0 := by
  have h := sum_imPart_mul_inc_eq k v fun _ ↦ 1
  have h1 : ∑ μ, ∑ y ∈ links k μ, imPart k v μ y * ((1 : ℍ) - 1) = 0 :=
    sum_eq_zero fun μ _ ↦ sum_eq_zero fun y _ ↦ by rw [sub_self, mul_zero]
  have h2 : ∑ y ∈ sites k, (∑ μ, divPart (imPart k v μ) μ y) * (1 : ℍ) =
      ∑ y ∈ sites k, (hub k v y).im :=
    sum_congr rfl fun y hy ↦ by rw [mul_one, sum_divPart_eq hy]
  have h3 : (0 : ℍ) = -∑ y ∈ sites k, (hub k v y).im :=
    h1.symm.trans (h.trans (congrArg Neg.neg h2))
  exact neg_eq_zero.mp h3.symm

/-- The pairing of the imaginary parts with the steps of a frame, a constant taken off. -/
theorem links_pairing (k : Pt) (v : LinkField) (ζ : Pt → ℍ) (q : ℍ) :
    ∑ μ, ∑ y ∈ links k μ, pairH (imPart k v μ y * (ζ (up y μ) - ζ y)) (ζ y) =
      ∑ μ, ∑ y ∈ links k μ, pairH (imPart k v μ y * (ζ (up y μ) - ζ y)) (ζ y - q) -
        ∑ y ∈ sites k, inner ℝ ((hub k v y).im * ζ y) q := by
  have h2 := sum_imPart_mul_inc_eq k v ζ
  have h3 : ∑ y ∈ sites k, (∑ μ, divPart (imPart k v μ) μ y) * ζ y =
      ∑ y ∈ sites k, (hub k v y).im * ζ y :=
    sum_congr rfl fun y hy ↦ by rw [sum_divPart_eq hy]
  rw [h3] at h2
  have h5 : ∑ μ, ∑ y ∈ links k μ, pairH (imPart k v μ y * (ζ (up y μ) - ζ y)) q =
      -∑ y ∈ sites k, inner ℝ ((hub k v y).im * ζ y) q := by
    have h6 : inner ℝ (∑ μ, ∑ y ∈ links k μ, imPart k v μ y * (ζ (up y μ) - ζ y)) q =
        inner ℝ (-∑ y ∈ sites k, (hub k v y).im * ζ y) q := by rw [h2]
    rw [inner_neg_left, sum_inner, sum_inner] at h6
    refine (sum_congr rfl fun μ _ ↦ ?_).trans h6
    exact (sum_inner (𝕜 := ℝ) (links k μ) (fun y ↦ imPart k v μ y * (ζ (up y μ) - ζ y)) q).symm
  simp only [pairH_sub_right, sum_sub_distrib]
  rw [h5]
  ring

/-- The first order of the noises, summed over the coarse links, is a pull at the sites. -/
theorem sum_tangents (A : Finset Pt) (a : ℝ) (W : ι → Pt → ℍ) (V : ι → ℍ) (ζ : Pt → ℍ) :
    a * ∑ j, inner ℝ (noiseGrad (baseMean A (W j)) (V j)) (wordMean A (W j) ζ - baseMean A (W j)) =
      ∑ y ∈ A, inner ℝ (pullAt A a W V y) (ζ y - 1) := by
  have h1 : ∀ j, inner ℝ (noiseGrad (baseMean A (W j)) (V j))
      (wordMean A (W j) ζ - baseMean A (W j)) = (#A : ℝ)⁻¹ *
        ∑ y ∈ A, inner ℝ (W j y * star (noiseGrad (baseMean A (W j)) (V j))) (ζ y - 1) := by
    intro j
    rw [wordMean_eq A (W j) ζ 1, star_one, one_mul, add_sub_cancel_left]
    have e : baseMean A (fun y ↦ star (ζ y - 1) * W j y) =
        (#A : ℝ)⁻¹ • ∑ y ∈ A, star (ζ y - 1) * W j y := rfl
    rw [e, real_inner_smul_right, inner_sum]
    exact congrArg (fun s : ℝ ↦ (#A : ℝ)⁻¹ * s) (sum_congr rfl fun y _ ↦ inner_pull _ _ _)
  rw [sum_congr rfl fun j _ ↦ h1 j, ← mul_sum, sum_comm, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  unfold pullAt force
  rw [ite_eq_left hy, real_inner_smul_left, sum_inner]

/-- One site of a pull with a small number `ψ`. -/
theorem pull_term_ge {j x q : ℍ} (hj : ‖j‖ ≤ ψ) (hx : ‖x‖ = 1) :
    -(3 / 2 * ψ * (‖x - q‖ ^ 2 + ‖q - 1‖ ^ 2)) + inner ℝ (j.im * q) (q - 1) ≤
      inner ℝ (j.im * x) q + inner ℝ j (x - 1) := by
  have h0 : 0 ≤ ψ := (norm_nonneg _).trans hj
  have h1 : inner ℝ (j.im * x) (q - 1) =
      inner ℝ (j.im * (x - q)) (q - 1) + inner ℝ (j.im * q) (q - 1) := by
    rw [← inner_add_left, ← mul_add, sub_add_cancel]
  have h2 : -(ψ * (‖x - q‖ * ‖q - 1‖)) ≤ inner ℝ (j.im * (x - q)) (q - 1) := by
    have h3 := (abs_le.mp (abs_real_inner_le_norm (j.im * (x - q)) (q - 1))).1
    rw [norm_mul, mul_assoc] at h3
    have h4 := mul_le_mul_of_nonneg_right ((norm_im_le j).trans hj)
      (mul_nonneg (norm_nonneg (x - q)) (norm_nonneg (q - 1)))
    linarith
  have h5 : ‖x - 1‖ ^ 2 ≤ 2 * (‖x - q‖ ^ 2 + ‖q - 1‖ ^ 2) := by
    have h6 := norm_sub_le_norm_sub_add_norm_sub x q 1
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    nlinarith only [h7, sq_nonneg (‖x - q‖ - ‖q - 1‖)]
  have h8 : j.re * ‖x - 1‖ ^ 2 ≤ ψ * (2 * (‖x - q‖ ^ 2 + ‖q - 1‖ ^ 2)) := by
    have h9 : j.re ≤ ψ :=
      ((le_abs_self _).trans (Aperanton.LeastFramesOnABox4D.abs_re_le j)).trans hj
    exact (mul_le_mul_of_nonneg_right h9 (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left h5 h0)
  have h10 : ψ * (‖x - q‖ * ‖q - 1‖) ≤ ψ * ((‖x - q‖ ^ 2 + ‖q - 1‖ ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖x - q‖ - ‖q - 1‖)]) h0
  rw [force_identity hx, h1]
  linarith only [h2, h8, h10]

/-- **(4) `first_order_ge`.** THE TERMS OF THE FIRST ORDER of the links and of the noises together
    are of the second order in the distances of the frame from `q` and of `q` from the unit. -/
theorem first_order_ge (a0 : 0 ≤ a) (hA : A.Nonempty) (hAk : A ⊆ sites k)
    (hW : ∀ j b, ‖W j b‖ = 1) (hΦ : ∑ j, ‖noiseGrad (baseMean A (W j)) (V j)‖ ≤ Φ)
    (H : ∀ z ∈ sites k, (2 : ℝ) • (hub k v z).im = (pullAt A a W V z).im) (hζ : UnitFrame ζ)
    (q : ℍ) :
    -(3 / 2 * (a * Φ) * (spread A ζ q + ‖q - 1‖ ^ 2)) ≤
      2 * ∑ y ∈ sites k, inner ℝ ((hub k v y).im * ζ y) q +
        a * ∑ j, inner ℝ (noiseGrad (baseMean A (W j)) (V j))
          (wordMean A (W j) ζ - baseMean A (W j)) := by
  have hc := card_pos_of hA
  have c0 : (0 : ℝ) ≤ (#A : ℝ)⁻¹ := (inv_pos.mpr hc).le
  have off : ∀ y, y ∉ A → pullAt A a W V y = 0 := fun y hy ↦ ite_eq_right hy
  have hJ : ∀ y, ‖pullAt A a W V y‖ ≤ a * (#A : ℝ)⁻¹ * Φ := fun y ↦ by
    have h := (norm_force_le hW A V y).trans hΦ
    unfold pullAt
    split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg a0 c0)]
      exact mul_le_mul_of_nonneg_left h (mul_nonneg a0 c0)
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg a0 c0) ((norm_nonneg _).trans h)
  have e1 : 2 * ∑ y ∈ sites k, inner ℝ ((hub k v y).im * ζ y) q =
      ∑ y ∈ A, inner ℝ ((pullAt A a W V y).im * ζ y) q := by
    have h : ∑ y ∈ A, inner ℝ ((pullAt A a W V y).im * ζ y) q =
        ∑ y ∈ sites k, inner ℝ ((pullAt A a W V y).im * ζ y) q :=
      sum_subset hAk fun y _ hy ↦ by
        rw [off y hy, Quaternion.im_zero, zero_mul, inner_zero_left]
    rw [h, mul_sum]
    refine sum_congr rfl fun y hy ↦ ?_
    rw [← H y hy, smul_mul_assoc, real_inner_smul_left]
  have e2 : ∑ y ∈ A, (pullAt A a W V y).im = 0 := by
    have h : ∑ y ∈ A, (pullAt A a W V y).im = ∑ y ∈ sites k, (pullAt A a W V y).im :=
      sum_subset hAk fun y _ hy ↦ by rw [off y hy, Quaternion.im_zero]
    rw [h, ← sum_congr rfl H, ← smul_sum, sum_im_hub, smul_zero]
  have e3 : ∑ y ∈ A, inner ℝ ((pullAt A a W V y).im * q) (q - 1) = 0 := by
    rw [← sum_inner, ← sum_mul, e2, zero_mul, inner_zero_left]
  have h1 := sum_le_sum fun y (_ : y ∈ A) ↦ pull_term_ge (q := q) (hJ y) (hζ y)
  rw [sum_add_distrib, e3, add_zero, sum_neg_distrib, ← mul_sum, sum_add_distrib, sum_const,
    nsmul_eq_mul, sum_add_distrib] at h1
  rw [e1, sum_tangents]
  refine le_trans (le_of_eq ?_) h1
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ y ∈ A, ‖ζ y - q‖ ^ 2 := ⟨_, rfl⟩
  have h2 : (#A : ℝ)⁻¹ * #A = 1 := inv_mul_cancel₀ hc.ne'
  unfold spread
  rw [← hS]
  linear_combination (3 / 2 * (a * Φ) * ‖q - 1‖ ^ 2) * h2

/-- **(4) `sum_rise_ge`.** A part `θ` of what the noises rise pays for the distance of the constant
    from the unit. -/
theorem sum_rise_ge (hA : A.Nonempty) (hW : ∀ j b, ‖W j b‖ = 1)
    (hM : ∀ j, 1 / 2 ≤ ‖baseMean A (W j)‖) (hζ : UnitFrame ζ) (q : ℍ) (i : ι) (θ0 : 0 ≤ θ)
    (θ1 : θ ≤ 1) : θ * (1 / 32 * ‖q - 1‖ ^ 2 - 10 * spread A ζ q) ≤
      ∑ j, rise (baseMean A (W j)) (wordMean A (W j) ζ) := by
  have hr : ∀ j, 0 ≤ rise (baseMean A (W j)) (wordMean A (W j) ζ) := fun j ↦
    rise_nonneg (lt_of_lt_of_le (by norm_num) (hM j)) _
  have h1 := rise_ge (q := q) (hM i) (norm_baseMean_le_one hA (hW i))
    (norm_rest_le hA (hW i) ζ q) (abs_norm_sub_one_le hA hζ q)
  rw [Real.sq_sqrt (spread_nonneg A ζ q), ← wordMean_eq] at h1
  have h2 : rise (baseMean A (W i)) (wordMean A (W i) ζ) ≤
      ∑ j, rise (baseMean A (W j)) (wordMean A (W j) ζ) :=
    single_le_sum (f := fun j ↦ rise (baseMean A (W j)) (wordMean A (W j) ζ))
      (fun j _ ↦ hr j) (mem_univ i)
  have h3 := hr i
  by_cases hs : 0 ≤ 1 / 32 * ‖q - 1‖ ^ 2 - 10 * spread A ζ q
  · exact ((mul_le_of_le_one_left hs θ1).trans h1).trans h2
  · have h4 := mul_le_mul_of_nonneg_left (not_le.mp hs).le θ0
    rw [mul_zero] at h4
    exact (h4.trans h3).trans h2

/-- The noises at a frame: the value at the frame one, the first order and the rise. -/
theorem sum_noise_eq (hM : ∀ j, 1 / 2 ≤ ‖baseMean A (W j)‖) (V : ι → ℍ) (ζ : Pt → ℍ) :
    ∑ j, noise (wordMean A (W j) ζ) (V j) = ∑ j, noise (baseMean A (W j)) (V j) +
      (∑ j, inner ℝ (noiseGrad (baseMean A (W j)) (V j)) (wordMean A (W j) ζ - baseMean A (W j)) +
        ∑ j, rise (baseMean A (W j)) (wordMean A (W j) ζ)) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have h := noise_eq_tangent (lt_of_lt_of_le (by norm_num) (hM j)) (wordMean A (W j) ζ) (V j)
  rw [h, add_assoc]
  rfl

/-- **(4) `noisy_certificate`.** THE CERTIFICATE. A field of small size whose hubs are held by the
    pull of the noises is in a frame of least cost, and every other frame costs at least half of
    its squared steps more. The number `a₀` is that of the noises against the frames. -/
theorem noisy_certificate (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    (hl : 0 < l) (hcard : (#A : ℝ) = l ^ 4) (hAk : A ⊆ sites k) (ha₀ : 0 ≤ a₀)
    (hW : ∀ j b, ‖W j b‖ = 1) (hM : ∀ j, 1 / 2 ≤ ‖baseMean A (W j)‖) (hv : UnitLinks v)
    (hs : size k v ≤ 1 / 13312) (i : ι)
    (hΦ : ∑ j, ‖noiseGrad (baseMean A (W j)) (V j)‖ ≤ Φ) (hΦ' : 1600000 * (1 + a₀) * Φ ≤ 1)
    (H : ∀ z ∈ sites k, (2 : ℝ) • (hub k v z).im = (pullAt A (a₀ * l ^ 2) W V z).im)
    (hζ : UnitFrame ζ) :
    frameCost k A (a₀ * l ^ 2) W V v (fun _ ↦ 1) +
        1 / 2 * ∑ μ, ∑ y ∈ links k μ, ‖ζ (up y μ) - ζ y‖ ^ 2 ≤
      frameCost k A (a₀ * l ^ 2) W V v ζ := by
  have hA : A.Nonempty := by
    rw [← card_pos]
    have h : (0 : ℝ) < #A := by
      rw [hcard]
      positivity
    exact_mod_cast h
  have a0 : 0 ≤ a₀ * l ^ 2 := by positivity
  obtain ⟨q, hq⟩ := exists_const_frame hn hk hk' ζ
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ μ, ∑ y ∈ links k μ, ‖ζ (up y μ) - ζ y‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = √(∑ y ∈ sites k, ‖ζ y - q‖ ^ 4) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ μ, √(∑ y ∈ sites k, ‖imPart k v μ y‖ ^ 4) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hY1 : Y ≤ 1 / 13312 := by
    rw [hY]
    exact (sum_sqrt_imPart_le k v).trans hs
  rw [← hX, ← hD] at hq
  -- the links
  have g3 : 2 * ∑ μ, ∑ y ∈ links k μ,
      pairH (imPart k v μ y * (ζ (up y μ) - ζ y)) (ζ y - q) ≤ D / 16 + D / 8 := by
    have h := sum_le_sum fun μ (_ : μ ∈ (univ : Finset (Fin 4))) ↦ two_mul_sum_dot_le k v ζ q μ
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← hD, ← hX, ← hY] at h
    have h1 : X * Y ≤ 104 * D * (1 / 13312) := mul_le_mul hq hY1 hY0 (by positivity)
    linarith
  have g4 : 3 / 4 * D ≤ ∑ μ, ∑ y ∈ links k μ, (v μ y).re * ‖ζ (up y μ) - ζ y‖ ^ 2 := by
    rw [hD, mul_sum]
    refine sum_le_sum fun μ _ ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right
      (re_ge_of_size hv (by linarith) hy) (sq_nonneg _)
  -- the numbers of the noises
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (33280 * (1 + a₀)) := ⟨_, rfl⟩
  have b1 : 0 < 33280 * (1 + a₀) := by positivity
  have θ0 : 0 ≤ θ := by
    rw [hθ]
    positivity
  have θe : 33280 * (1 + a₀) * θ = 1 := by
    rw [hθ]
    exact mul_one_div_cancel b1.ne'
  have θa : θ * a₀ ≤ 1 / 33280 := by nlinarith only [θe, θ0]
  have θ1 : θ ≤ 1 := by nlinarith only [θe, mul_nonneg θ0 ha₀, θ0]
  have Φ0 : 0 ≤ Φ := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans hΦ
  have Φθ : 48 * Φ ≤ θ := by
    refine le_of_mul_le_mul_left (?_ : 33280 * (1 + a₀) * (48 * Φ) ≤ 33280 * (1 + a₀) * θ) b1
    rw [θe]
    nlinarith only [hΦ', mul_nonneg ha₀ Φ0, Φ0]
  obtain ⟨t, ht⟩ : ∃ t, t = a₀ * l ^ 2 * spread A ζ q := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s, s = a₀ * l ^ 2 * ‖q - 1‖ ^ 2 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by
    rw [hs']
    positivity
  have g5 : t ≤ a₀ * (104 * D) := by
    rw [ht, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_spread_le hl hcard hAk ζ q).trans ?_) ha₀
    rw [← hX]
    exact hq
  have g1 : -(3 / 2 * Φ * (t + s)) ≤ 2 * ∑ y ∈ sites k, inner ℝ ((hub k v y).im * ζ y) q +
      a₀ * l ^ 2 * ∑ j, inner ℝ (noiseGrad (baseMean A (W j)) (V j))
        (wordMean A (W j) ζ - baseMean A (W j)) := by
    refine le_trans (le_of_eq ?_) (first_order_ge a0 hA hAk hW hΦ H hζ q)
    rw [ht, hs']
    ring
  have g2 : θ * (s / 32 - 10 * t) ≤
      a₀ * l ^ 2 * ∑ j, rise (baseMean A (W j)) (wordMean A (W j) ζ) := by
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (sum_rise_ge hA hW hM hζ q i θ0 θ1) a0)
    rw [ht, hs']
    ring
  have n1 : 0 ≤ s * (θ / 32 - 3 / 2 * Φ) := mul_nonneg s0 (by linarith)
  have n2 : t * (3 / 2 * Φ + 10 * θ) ≤ a₀ * (104 * D) * (11 * θ) :=
    mul_le_mul g5 (by linarith) (by positivity) (by positivity)
  have n3 : a₀ * (104 * D) * (11 * θ) ≤ D / 16 := by
    have h := mul_le_mul_of_nonneg_left θa hD0
    nlinarith only [h, hD0]
  -- all together
  have e2 := boxSum_turn hζ k v
  rw [links_pairing k v ζ q] at e2
  rw [frameCost_one, ← hD]
  unfold frameCost
  rw [e2, sum_noise_eq hM]
  linarith only [g1, g2, g3, g4, n1, n2, n3]

end Certificate

/-! ## Section 5. A frame of least cost that is not large is small -/

section Least

variable {ι : Type*} [Fintype ι] {k : Pt} {A : Finset Pt} {a a₀ l n Φ : ℝ} {W : ι → Pt → ℍ}
  {V : ι → ℍ} {u v : LinkField} {χ ζ χ' : Pt → ℍ} {c : ℍ}

/-- **(5) `Held`.** What is asked of the box `k`, the block `A` of `l ^ 4` sites in it, the number
    `a₀`, the words of the coarse links at the site and the field `u`, which stands in one of its
    least frames. -/
structure Held (k : Pt) (A : Finset Pt) (n l a₀ : ℝ) (W : ι → Pt → ℍ) (u : LinkField) : Prop where
  n0 : 0 < n
  lo : ∀ μ, n ≤ k μ
  hi : ∀ μ, (k μ : ℝ) ≤ 2 * n
  l0 : 0 < l
  card : (#A : ℝ) = l ^ 4
  box : (#(sites k) : ℝ) ≤ 81 * l ^ 4
  sub : A ⊆ sites k
  a0 : 0 < a₀
  words : ∀ j b, ‖W j b‖ = 1
  few : (Fintype.card ι : ℝ) ≤ 8
  unit : UnitLinks u
  least : LeastFrame k u
  small : size k u ≤ 1 / 500000
  flat : 320 * energy k u ≤ 1 / 600000
  near : ∀ j, 7 / 8 ≤ ‖baseMean A (W j)‖

/-- **(5) `LeastCost`.** No frame of the site costs less than `χ`. -/
def LeastCost (k : Pt) (A : Finset Pt) (a : ℝ) (W : ι → Pt → ℍ) (V : ι → ℍ) (u : LinkField)
    (χ : Pt → ℍ) : Prop :=
  ∀ ζ, UnitFrame ζ → frameCost k A a W V u χ ≤ frameCost k A a W V u ζ

/-- The squares of the links of a box, by its size. -/
theorem boxSum_le_size (hl : 0 < l) (hb : (#(sites k) : ℝ) ≤ 81 * l ^ 4) (v : LinkField) :
    boxSum k v ≤ 9 * l ^ 2 * size k v := by
  unfold boxSum size
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ y ∈ links k μ, ‖v μ y - 1‖ ^ 4 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  have h1 : (∑ y ∈ links k μ, ‖v μ y - 1‖ ^ 2) ^ 2 ≤ 81 * l ^ 4 * S := by
    refine (sq_sum_le_card_mul_sum_sq (s := links k μ)
      (f := fun y ↦ ‖v μ y - 1‖ ^ 2)).trans ?_
    have h2 : ∑ y ∈ links k μ, (‖v μ y - 1‖ ^ 2) ^ 2 = S := by
      rw [hS]
      exact sum_congr rfl fun y _ ↦ by ring
    have h3 : (#(links k μ) : ℝ) ≤ #(sites k) := by
      exact_mod_cast card_le_card fun y hy ↦ (mem_links.1 hy).1
    rw [h2]
    exact mul_le_mul_of_nonneg_right (h3.trans hb) hS0
  rw [← hS]
  refine le_of_sq_le_sq (h1.trans (le_of_eq ?_)) (by positivity)
  rw [mul_pow, Real.sq_sqrt hS0]
  ring

/-- The steps of a frame, by the links of a field before and after it. -/
theorem sum_steps_le_boxSum (hχ : UnitFrame χ) (k : Pt) (u : LinkField) :
    ∑ μ, ∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ ^ 2 ≤
      2 * boxSum k (turn χ u) + 2 * boxSum k u := by
  have h1 : ∀ μ y, ‖χ (up y μ) - χ y‖ ^ 2 ≤
      2 * ‖turn χ u μ y - 1‖ ^ 2 + 2 * ‖u μ y - 1‖ ^ 2 := by
    intro μ y
    have e : χ (up y μ) - χ y = χ y * (turn χ u μ y - 1) - (u μ y - 1) * χ (up y μ) := by
      have h2 : χ y * turn χ u μ y = u μ y * χ (up y μ) := by
        unfold turn
        rw [← mul_assoc, ← mul_assoc, mul_star_of_unit (hχ y), one_mul]
      rw [mul_sub, sub_mul, h2, mul_one, one_mul]
      abel
    have h3 : ‖χ (up y μ) - χ y‖ ≤ ‖turn χ u μ y - 1‖ + ‖u μ y - 1‖ := by
      rw [e]
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, hχ y, hχ (up y μ), one_mul, mul_one]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith only [h4, sq_nonneg (‖turn χ u μ y - 1‖ - ‖u μ y - 1‖)]
  unfold boxSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun y _ ↦ h1 μ y

/-- A mean in a constant frame. -/
theorem wordMean_const (A : Finset Pt) (X : Pt → ℍ) (c : ℍ) :
    wordMean A X (fun _ ↦ c) = star c * baseMean A X := by
  unfold wordMean baseMean
  rw [mul_smul_comm, mul_sum]

/-- The cost of a constant frame. -/
theorem frameCost_const (hc : ‖c‖ = 1) (k : Pt) (A : Finset Pt) (a : ℝ) (W : ι → Pt → ℍ)
    (V : ι → ℍ) (u : LinkField) : frameCost k A a W V u (fun _ ↦ c) =
      boxSum k u + a * ∑ j, noise (star c * baseMean A (W j)) (V j) := by
  have h1 : boxSum k (turn (fun _ ↦ c) u) = boxSum k u := by
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun y _ ↦ ?_
    have h3 : turn (fun _ ↦ c) u μ y - 1 = star c * (u μ y - 1) * c := by
      change star c * u μ y * c - 1 = star c * (u μ y - 1) * c
      rw [mul_sub, sub_mul, mul_one, star_mul_of_unit hc]
    rw [h3, norm_turned hc hc]
  unfold frameCost
  rw [h1]
  exact congrArg (fun s : ℝ ↦ boxSum k u + a * s) (sum_congr rfl fun j _ ↦
    congrArg (fun m : ℍ ↦ noise m (V j)) (wordMean_const A (W j) c))

/-- **(5) `half_le_wordMean`.** In a frame of small size the means keep their length. -/
theorem half_le_wordMean (h : Held k A n l a₀ W u) (hχ : UnitFrame χ)
    (hs : size k (turn χ u) ≤ 1 / 250000) (j : ι) : 1 / 2 ≤ ‖wordMean A (W j) χ‖ := by
  have hA : A.Nonempty := by
    rw [← card_pos]
    have h1 : (0 : ℝ) < #A := by
      rw [h.card]
      exact pow_pos h.l0 4
    exact_mod_cast h1
  obtain ⟨q, hq⟩ := exists_const_frame h.n0 h.lo h.hi χ
  have h1 := sum_steps_le_boxSum hχ k u
  have h1' := boxSum_le_size h.l0 h.box (turn χ u)
  have h1'' := boxSum_le_size h.l0 h.box u
  have l2 : 0 < l ^ 2 := pow_pos h.l0 2
  have h2 : l ^ 2 * spread A χ q ≤ l ^ 2 * (1 / 64) := by
    refine ((mul_spread_le h.l0 h.card h.sub χ q).trans hq).trans ?_
    have h3 : l ^ 2 * (size k (turn χ u) + size k u) ≤ l ^ 2 * (1 / 250000 + 1 / 500000) :=
      mul_le_mul_of_nonneg_left (add_le_add hs h.small) l2.le
    linarith
  have h3 : √(spread A χ q) ≤ 1 / 8 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have h4 := le_of_mul_le_mul_left h2 l2
    linarith
  have h4 := (norm_rest_le hA (h.words j) χ q).trans h3
  have h5 := (abs_le.mp ((abs_norm_sub_one_le hA hχ q).trans h3)).1
  have h6 : ‖q‖ * ‖baseMean A (W j)‖ ≤ ‖wordMean A (W j) χ‖ + 1 / 8 := by
    have h7 := norm_sub_le (wordMean A (W j) χ) (baseMean A fun a ↦ star (χ a - q) * W j a)
    rw [show wordMean A (W j) χ - baseMean A (fun a ↦ star (χ a - q) * W j a) =
      star q * baseMean A (W j) by rw [wordMean_eq A (W j) χ q, add_sub_cancel_right],
      norm_mul, norm_star] at h7
    linarith
  have h8 : 7 / 8 * (7 / 8) ≤ ‖q‖ * ‖baseMean A (W j)‖ :=
    mul_le_mul (by linarith) (h.near j) (by norm_num) (norm_nonneg _)
  linarith

/-- The gradients of the noises of a few means, by these noises. -/
theorem sum_noiseGrad_le {M : ι → ℍ} (hm : (Fintype.card ι : ℝ) ≤ 8) (hM : ∀ j, 1 / 2 ≤ ‖M j‖)
    (hV : ∀ j, ‖V j‖ ≤ 1) (hΦ : 0 ≤ Φ) (hN : 32 * ∑ j, noise (M j) (V j) ≤ Φ ^ 2) :
    ∑ j, ‖noiseGrad (M j) (V j)‖ ≤ Φ := by
  refine le_of_sq_le_sq ?_ hΦ
  have h1 : (∑ j, ‖noiseGrad (M j) (V j)‖) ^ 2 ≤
      Fintype.card ι * ∑ j, ‖noiseGrad (M j) (V j)‖ ^ 2 := by
    rw [← card_univ]
    exact sq_sum_le_card_mul_sum_sq
  have h2 : ∑ j, ‖noiseGrad (M j) (V j)‖ ^ 2 ≤ 4 * ∑ j, noise (M j) (V j) := by
    rw [mul_sum]
    exact sum_le_sum fun j _ ↦ sq_norm_noiseGrad_le (hM j) (hV j)
  have h3 : 0 ≤ ∑ j, ‖noiseGrad (M j) (V j)‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_right hm h3
  linarith

/-- A frame of least cost, read as the frame one. -/
theorem leastCost_base (hχ : UnitFrame χ) (hmin : LeastCost k A a W V u χ) (hζ : UnitFrame ζ) :
    frameCost k A a (fun j b ↦ star (χ b) * W j b) V (turn χ u) (fun _ ↦ 1) ≤
      frameCost k A a (fun j b ↦ star (χ b) * W j b) V (turn χ u) ζ := by
  have e1 := frameCost_mul k A a W V u χ fun _ ↦ 1
  have e2 := frameCost_mul k A a W V u χ ζ
  have e3 : (fun y ↦ χ y * (1 : ℍ)) = χ := funext fun y ↦ mul_one _
  rw [← e1, ← e2]
  exact (le_of_eq (congrArg (frameCost k A a W V u) e3)).trans (hmin _ (unitFrame_mul hχ hζ))

/-- **(5) `noise_of_leastCost`.** The noises at a frame of least cost are at most those at any
    constant frame. -/
theorem noise_of_leastCost (h : Held k A n l a₀ W u) (hχ : UnitFrame χ)
    (hmin : LeastCost k A (a₀ * l ^ 2) W V u χ) (hc : ‖c‖ = 1) :
    ∑ j, noise (wordMean A (W j) χ) (V j) ≤ ∑ j, noise (star c * baseMean A (W j)) (V j) := by
  have ha : 0 < a₀ * l ^ 2 := mul_pos h.a0 (pow_pos h.l0 2)
  have h1 := hmin (fun _ ↦ c) fun _ ↦ hc
  rw [frameCost_const hc] at h1
  unfold frameCost at h1
  have h2 := h.least χ hχ
  exact le_of_mul_le_mul_left (by linarith) ha

/-- What a frame of least cost and of size at most `1 / 250000` gives at the frame one. -/
theorem least_facts (h : Held k A n l a₀ W u) (hV : ∀ j, ‖V j‖ ≤ 1) (hχ : UnitFrame χ)
    (hmin : LeastCost k A (a₀ * l ^ 2) W V u χ) (hs : size k (turn χ u) ≤ 1 / 250000)
    (hΦ : 0 ≤ Φ) (hN : 32 * ∑ j, noise (wordMean A (W j) χ) (V j) ≤ Φ ^ 2) :
    (∀ j, 1 / 2 ≤ ‖baseMean A fun b ↦ star (χ b) * W j b‖) ∧
      ∑ j, ‖noiseGrad (baseMean A fun b ↦ star (χ b) * W j b) (V j)‖ ≤ Φ ∧
        ∀ z ∈ sites k, (2 : ℝ) • (hub k (turn χ u) z).im =
          (pullAt A (a₀ * l ^ 2) (fun j b ↦ star (χ b) * W j b) V z).im := by
  have h1 : ∀ j, 1 / 2 ≤ ‖baseMean A fun b ↦ star (χ b) * W j b‖ := half_le_wordMean h hχ hs
  have a0 : 0 ≤ a₀ * l ^ 2 := (mul_pos h.a0 (pow_pos h.l0 2)).le
  have hW : ∀ j b, ‖star (χ b) * W j b‖ = 1 := fun j b ↦ by
    rw [norm_mul, norm_star, hχ b, h.words j b, one_mul]
  refine ⟨h1, sum_noiseGrad_le h.few h1 hV hΦ hN, fun z hz ↦ ?_⟩
  exact im_hub_eq (W := fun j b ↦ star (χ b) * W j b) a0 hW hV h1 (unitLinks_turn h.unit hχ) hz
    fun ζ hζ ↦ leastCost_base hχ hmin hζ

/-- **(5) `size_of_leastCost`.** A FRAME OF LEAST COST THAT IS NOT LARGE IS SMALL: its size is at
    most a number times the energy of the field and the square of the gradients of the noises. -/
theorem size_of_leastCost (h : Held k A n l a₀ W u) (hV : ∀ j, ‖V j‖ ≤ 1) (hχ : UnitFrame χ)
    (hmin : LeastCost k A (a₀ * l ^ 2) W V u χ) (hs : size k (turn χ u) ≤ 1 / 250000)
    (hΦ : 0 ≤ Φ) (hN : 32 * ∑ j, noise (wordMean A (W j) χ) (V j) ≤ Φ ^ 2) :
    size k (turn χ u) ≤ 320 * (energy k u + (a₀ * Φ / 2) ^ 2) := by
  obtain ⟨_, h2, h3⟩ := least_facts h hV hχ hmin hs hΦ hN
  have hW : ∀ j b, ‖star (χ b) * W j b‖ = 1 := fun j b ↦ by
    rw [norm_mul, norm_star, hχ b, h.words j b, one_mul]
  have a0 : 0 ≤ a₀ * l ^ 2 := (mul_pos h.a0 (pow_pos h.l0 2)).le
  have l4 : 0 < l ^ 4 := pow_pos h.l0 4
  have h4 := size_le_hub h.n0 h.lo h.hi (unitLinks_turn h.unit hχ) (by linarith)
  rw [energy_turn hχ] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  -- the hubs are zero off the block
  have off : ∀ y ∈ sites k, y ∉ A → ‖(hub k (turn χ u) y).im‖ ^ 2 = 0 := fun y hy hyA ↦ by
    have h5 := h3 y hy
    unfold pullAt at h5
    rw [ite_eq_right hyA, Quaternion.im_zero] at h5
    rw [(smul_eq_zero.mp h5).resolve_left two_ne_zero, norm_zero, zero_pow two_ne_zero]
  rw [← sum_subset h.sub off]
  have on : ∀ y ∈ A, ‖(hub k (turn χ u) y).im‖ ^ 2 ≤ (a₀ * l ^ 2 * (l ^ 4)⁻¹ * Φ / 2) ^ 2 := by
    intro y hy
    have h5 := congrArg norm (h3 y (h.sub hy))
    rw [norm_smul, Real.norm_of_nonneg zero_le_two] at h5
    have h6 : ‖(pullAt A (a₀ * l ^ 2) (fun j b ↦ star (χ b) * W j b) V y).im‖ ≤
        a₀ * l ^ 2 * (l ^ 4)⁻¹ * Φ := by
      refine (norm_im_le _).trans ?_
      unfold pullAt
      rw [ite_eq_left hy, h.card, norm_smul,
        Real.norm_of_nonneg (mul_nonneg a0 (inv_nonneg.mpr l4.le))]
      exact mul_le_mul_of_nonneg_left ((norm_force_le hW A V y).trans h2)
        (mul_nonneg a0 (inv_nonneg.mpr l4.le))
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  refine (sum_le_card_nsmul A _ _ on).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, h.card]
  obtain ⟨t, ht⟩ : ∃ t, t = (l ^ 4)⁻¹ := ⟨_, rfl⟩
  have h7 : t * l ^ 4 = 1 := by
    rw [ht]
    exact inv_mul_cancel₀ l4.ne'
  rw [← ht]
  linear_combination ((a₀ * Φ / 2) ^ 2 * (t * l ^ 4 + 1)) * h7

/-- The increments of the way from one frame to another. -/
theorem way_unit (hχ : UnitFrame χ) (hχ' : UnitFrame χ') :
    UnitFrame fun y ↦ star (χ y) * χ' y :=
  unitFrame_mul (χ := fun y ↦ star (χ y)) (fun y ↦ (norm_star _).trans (hχ y)) hχ'

theorem way_eq (hχ : UnitFrame χ) (χ' : Pt → ℍ) :
    (fun y ↦ χ y * (star (χ y) * χ' y)) = χ' := funext fun y ↦ by
  rw [← mul_assoc, mul_star_of_unit (hχ y), one_mul]

/-- **(5) `steps_of_leastCost`.** From a small frame of least cost every other frame costs at least
    half of the squared steps of the way to it more. -/
theorem steps_of_leastCost (h : Held k A n l a₀ W u) (i : ι) (hV : ∀ j, ‖V j‖ ≤ 1)
    (hχ : UnitFrame χ) (hmin : LeastCost k A (a₀ * l ^ 2) W V u χ)
    (hs : size k (turn χ u) ≤ 1 / 250000) (hΦ : 0 ≤ Φ)
    (hN : 32 * ∑ j, noise (wordMean A (W j) χ) (V j) ≤ Φ ^ 2)
    (hΦ' : 1600000 * (1 + a₀) * Φ ≤ 1) (hχ' : UnitFrame χ') :
    frameCost k A (a₀ * l ^ 2) W V u χ + 1 / 2 * ∑ μ, ∑ y ∈ links k μ,
        ‖star (χ (up y μ)) * χ' (up y μ) - star (χ y) * χ' y‖ ^ 2 ≤
      frameCost k A (a₀ * l ^ 2) W V u χ' := by
  obtain ⟨h1, h2, h3⟩ := least_facts h hV hχ hmin hs hΦ hN
  have hW : ∀ j b, ‖star (χ b) * W j b‖ = 1 := fun j b ↦ by
    rw [norm_mul, norm_star, hχ b, h.words j b, one_mul]
  have h4 := noisy_certificate (W := fun j b ↦ star (χ b) * W j b) h.n0 h.lo h.hi h.l0 h.card
    h.sub h.a0.le hW h1 (unitLinks_turn h.unit hχ) (by linarith) i h2 hΦ' h3 (way_unit hχ hχ')
  have e1 := frameCost_mul k A (a₀ * l ^ 2) W V u χ fun _ ↦ 1
  have e2 := frameCost_mul k A (a₀ * l ^ 2) W V u χ fun y ↦ star (χ y) * χ' y
  have e3 : (fun y ↦ χ y * (1 : ℍ)) = χ := funext fun y ↦ mul_one _
  have e4 := e1.symm.trans (congrArg (frameCost k A (a₀ * l ^ 2) W V u) e3)
  have e5 := e2.symm.trans (congrArg (frameCost k A (a₀ * l ^ 2) W V u) (way_eq hχ χ'))
  rw [e4, e5] at h4
  exact h4

/-- **(5) `size_eq_of_leastCost`.** Two frames of least cost, one of them small, have one size. -/
theorem size_eq_of_leastCost (h : Held k A n l a₀ W u) (i : ι) (hV : ∀ j, ‖V j‖ ≤ 1)
    (hχ : UnitFrame χ) (hmin : LeastCost k A (a₀ * l ^ 2) W V u χ)
    (hs : size k (turn χ u) ≤ 1 / 250000) (hΦ : 0 ≤ Φ)
    (hN : 32 * ∑ j, noise (wordMean A (W j) χ) (V j) ≤ Φ ^ 2)
    (hΦ' : 1600000 * (1 + a₀) * Φ ≤ 1) (hχ' : UnitFrame χ')
    (hmin' : LeastCost k A (a₀ * l ^ 2) W V u χ') :
    size k (turn χ' u) = size k (turn χ u) := by
  have h1 := steps_of_leastCost h i hV hχ hmin hs hΦ hN hΦ' hχ'
  have h2 := hmin' χ hχ
  obtain ⟨q, hq⟩ := exists_const_frame h.n0 h.lo h.hi fun y ↦ star (χ y) * χ' y
  have h3 : √(∑ y ∈ sites k, ‖star (χ y) * χ' y - q‖ ^ 4) ≤ 0 := by
    refine hq.trans ?_
    linarith
  have h4 : ∑ y ∈ sites k, ‖star (χ y) * χ' y - q‖ ^ 4 ≤ 0 := Real.sqrt_eq_zero'.mp
    (le_antisymm h3 (Real.sqrt_nonneg _))
  have h5 := (sum_eq_zero_iff_of_nonneg fun y (_ : y ∈ sites k) ↦
    pow_nonneg (norm_nonneg (star (χ y) * χ' y - q)) 4).mp (le_antisymm h4
      (sum_nonneg fun y _ ↦ pow_nonneg (norm_nonneg _) 4))
  have h6 : ∀ y ∈ sites k, star (χ y) * χ' y = q := fun y hy ↦
    sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff four_ne_zero).mp (h5 y hy)))
  have h7 := size_turn_const (way_unit hχ hχ') h6 (turn χ u)
  rw [turn_turn, way_eq hχ] at h7
  exact h7

end Least

/-! ## Section 6. Along a path of coarse links -/

section Path

variable {ι : Type*} [Fintype ι] {k : Pt} {A : Finset Pt} {a₀ l n Φ : ℝ} {W : ι → Pt → ℍ}
  {V V₀ : ι → ℍ} {u : LinkField} {c : ℍ}

/-- **(6) `between`.** The coarse links on the way from `V₀` to `V`, as convex combinations: the
    noise is linear in the coarse link, so no length is asked of them. -/
def between (V₀ V : ι → ℍ) (t : unitInterval) (j : ι) : ℍ := (1 - (t : ℝ)) • V₀ j + (t : ℝ) • V j

omit [Fintype ι] in
theorem norm_between_le (h₀ : ∀ j, ‖V₀ j‖ ≤ 1) (h : ∀ j, ‖V j‖ ≤ 1) (t : unitInterval) (j : ι) :
    ‖between V₀ V t j‖ ≤ 1 := by
  have t0 : (0 : ℝ) ≤ t := t.2.1
  have t1 : (0 : ℝ) ≤ 1 - t := sub_nonneg.mpr t.2.2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg t0, Real.norm_of_nonneg t1]
  linarith [mul_le_mul_of_nonneg_left (h₀ j) t1, mul_le_mul_of_nonneg_left (h j) t0]

omit [Fintype ι] in
theorem noise_between (V₀ V : ι → ℍ) (M : ℍ) (t : unitInterval) (j : ι) :
    noise M (between V₀ V t j) = (1 - (t : ℝ)) * noise M (V₀ j) + t * noise M (V j) := by
  unfold noise between
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

theorem continuous_frameCost {X : Type*} [TopologicalSpace X] {T : X → ι → ℍ} {χ : X → Pt → ℍ}
    (hT : ∀ j, Continuous fun x ↦ T x j) (hχ : ∀ y, Continuous fun x ↦ χ x y) (k : Pt)
    (A : Finset Pt) (a : ℝ) (W : ι → Pt → ℍ) (u : LinkField) :
    Continuous fun x ↦ frameCost k A a W (T x) u (χ x) := by
  have h1 : Continuous fun x ↦ boxSum k (turn (χ x) u) :=
    continuous_boxSum (continuous_turn (F := fun _ : X ↦ u) (χ := χ)
      (fun _ _ ↦ continuous_const) hχ) k
  have h2 : ∀ j, Continuous fun x ↦ wordMean A (W j) (χ x) := fun j ↦ by
    have h3 : Continuous fun x ↦ ∑ b ∈ A, star (χ x b) * W j b :=
      continuous_finsetSum _ fun b _ ↦ ((hχ b).star).mul continuous_const
    exact h3.const_smul (#A : ℝ)⁻¹
  have h4 : ∀ j, Continuous fun x ↦ noise (wordMean A (W j) (χ x)) (T x j) := fun j ↦ by
    unfold noise
    exact (h2 j).norm.sub ((h2 j).inner (hT j))
  unfold frameCost
  exact h1.add (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ h4 j))

/-- There is a frame of least cost. -/
theorem exists_leastCost (k : Pt) (A : Finset Pt) (a : ℝ) (W : ι → Pt → ℍ) (V : ι → ℍ)
    (u : LinkField) : ∃ χ, UnitFrame χ ∧ LeastCost k A a W V u χ := by
  have hc : Continuous fun χ : Pt → ℍ ↦ frameCost k A a W V u χ :=
    continuous_frameCost (T := fun _ : Pt → ℍ ↦ V) (χ := fun χ ↦ χ) (fun _ ↦ continuous_const)
      (fun y ↦ continuous_apply y) k A a W u
  obtain ⟨χ, hχ, hm⟩ := isCompact_unitFrames.exists_isMinOn
    ⟨fun _ ↦ 1, fun _ ↦ norm_one⟩ hc.continuousOn
  exact ⟨χ, hχ, fun ζ hζ ↦ isMinOn_iff.1 hm ζ hζ⟩

/-- The parameters at which some frame of least cost has a size in a closed set are a closed
    set. -/
theorem isClosed_least (k : Pt) (A : Finset Pt) (a : ℝ) (W : ι → Pt → ℍ) (V₀ V : ι → ℍ)
    (u : LinkField) {S : Set ℝ} (hS : IsClosed S) :
    IsClosed {t : unitInterval | ∃ χ, UnitFrame χ ∧ LeastCost k A a W (between V₀ V t) u χ ∧
      size k (turn χ u) ∈ S} := by
  have hT : ∀ j, Continuous fun p : unitInterval × (Pt → ℍ) ↦ between V₀ V p.1 j := fun j ↦ by
    unfold between
    have h : Continuous fun p : unitInterval × (Pt → ℍ) ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h).smul continuous_const).add (h.smul continuous_const)
  have hχ : ∀ y, Continuous fun p : unitInterval × (Pt → ℍ) ↦ p.2 y := fun y ↦
    (continuous_apply y).comp continuous_snd
  have h2 : IsClosed {p : unitInterval × (Pt → ℍ) |
      LeastCost k A a W (between V₀ V p.1) u p.2} := by
    have e : {p : unitInterval × (Pt → ℍ) | LeastCost k A a W (between V₀ V p.1) u p.2} =
        ⋂ ζ ∈ {χ : Pt → ℍ | UnitFrame χ}, {p : unitInterval × (Pt → ℍ) |
          frameCost k A a W (between V₀ V p.1) u p.2 ≤
            frameCost k A a W (between V₀ V p.1) u ζ} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact Iff.rfl
    rw [e]
    exact isClosed_biInter fun ζ _ ↦ isClosed_le
      (continuous_frameCost (T := fun p : unitInterval × (Pt → ℍ) ↦ between V₀ V p.1)
        (χ := fun p ↦ p.2) hT hχ k A a W u)
      (continuous_frameCost (T := fun p : unitInterval × (Pt → ℍ) ↦ between V₀ V p.1)
        (χ := fun _ ↦ ζ) hT (fun _ ↦ continuous_const) k A a W u)
  have h3 : IsClosed {p : unitInterval × (Pt → ℍ) | size k (turn p.2 u) ∈ S} :=
    hS.preimage (continuous_boxSize (continuous_turn
      (F := fun _ : unitInterval × (Pt → ℍ) ↦ u) (χ := fun p ↦ p.2)
      (fun _ _ ↦ continuous_const) hχ) k)
  have h4 := ((isCompact_univ (X := unitInterval)).prod isCompact_unitFrames).inter_right
    (h2.inter h3)
  have h5 := (h4.image continuous_fst).isClosed
  refine (congrArg IsClosed ?_).mp h5
  ext t
  constructor
  · rintro ⟨⟨t', χ⟩, ⟨⟨_, h6⟩, h7, h8⟩, rfl⟩
    exact ⟨χ, h6, h7, h8⟩
  · rintro ⟨χ, h6, h7, h8⟩
    exact ⟨(t, χ), ⟨⟨Set.mem_univ _, h6⟩, h7, h8⟩, rfl⟩

/-- **(6) `exists_small_leastCost`.** If the noises are small at some constant frame, there is a
    frame of least cost of small size, and its noises are at most those. -/
theorem exists_small_leastCost (h : Held k A n l a₀ W u) (i : ι) (hV : ∀ j, ‖V j‖ ≤ 1)
    (hc : ‖c‖ = 1) (hΦ : 0 ≤ Φ)
    (hN : 32 * ∑ j, noise (star c * baseMean A (W j)) (V j) ≤ Φ ^ 2)
    (hΦ' : 1600000 * (1 + a₀) * Φ ≤ 1) :
    ∃ χ, UnitFrame χ ∧ LeastCost k A (a₀ * l ^ 2) W V u χ ∧ size k (turn χ u) ≤ 1 / 500000 ∧
      ∑ j, noise (wordMean A (W j) χ) (V j) ≤
        ∑ j, noise (star c * baseMean A (W j)) (V j) := by
  have ha : 0 < a₀ * l ^ 2 := mul_pos h.a0 (pow_pos h.l0 2)
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ι → ℍ, V₀ = fun j ↦ dir (star c * baseMean A (W j)) := ⟨_, rfl⟩
  have e₀ : ∀ j, V₀ j = dir (star c * baseMean A (W j)) := congrFun hV₀
  have b₀ : ∀ j, ‖V₀ j‖ ≤ 1 := fun j ↦ by
    rw [e₀]
    exact norm_dir_le _
  have z₀ : ∀ j, noise (star c * baseMean A (W j)) (V₀ j) = 0 := fun j ↦ by
    have m0 : 0 < ‖star c * baseMean A (W j)‖ := by
      rw [norm_mul, norm_star, hc, one_mul]
      linarith [h.near j]
    rw [e₀]
    unfold noise
    rw [real_inner_comm, inner_dir_self m0, sub_self]
  have bt := norm_between_le b₀ hV
  have nt : ∀ t : unitInterval,
      32 * ∑ j, noise (star c * baseMean A (W j)) (between V₀ V t j) ≤ Φ ^ 2 := fun t ↦ by
    have e : ∑ j, noise (star c * baseMean A (W j)) (between V₀ V t j) =
        t * ∑ j, noise (star c * baseMean A (W j)) (V j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by rw [noise_between, z₀ j, mul_zero, zero_add]
    have n0 : 0 ≤ ∑ j, noise (star c * baseMean A (W j)) (V j) :=
      sum_nonneg fun j _ ↦ noise_nonneg_of_le (hV j) _
    rw [e]
    have h1 := mul_le_of_le_one_left n0 t.2.2
    linarith
  have nχ : ∀ (t : unitInterval) (χ : Pt → ℍ), UnitFrame χ →
      LeastCost k A (a₀ * l ^ 2) W (between V₀ V t) u χ →
        32 * ∑ j, noise (wordMean A (W j) χ) (between V₀ V t j) ≤ Φ ^ 2 := fun t χ hχ hm ↦ by
    have h1 := noise_of_leastCost h hχ hm hc
    linarith [nt t]
  have sm : ∀ (t : unitInterval) (χ : Pt → ℍ), UnitFrame χ →
      LeastCost k A (a₀ * l ^ 2) W (between V₀ V t) u χ → size k (turn χ u) ≤ 1 / 250000 →
        size k (turn χ u) ≤ 1 / 500000 := fun t χ hχ hm hs ↦ by
    have h1 := size_of_leastCost h (bt t) hχ hm hs hΦ (nχ t χ hχ hm)
    have h2 : a₀ * Φ / 2 ≤ 1 / 1000000 := by nlinarith only [hΦ', hΦ, mul_nonneg h.a0.le hΦ]
    have h3 := pow_le_pow_left₀ (div_nonneg (mul_nonneg h.a0.le hΦ) zero_le_two) h2 2
    have h4 := h.flat
    linarith
  have key : ∃ χ, UnitFrame χ ∧ LeastCost k A (a₀ * l ^ 2) W (between V₀ V 1) u χ ∧
      size k (turn χ u) ∈ Set.Iic (1 / 500000 : ℝ) := by
    have c1 := isClosed_least k A (a₀ * l ^ 2) W V₀ V u (isClosed_Iic (a := (1 / 500000 : ℝ)))
    have c2 := isClosed_least k A (a₀ * l ^ 2) W V₀ V u (isClosed_Ici (a := (1 / 250000 : ℝ)))
    by_contra hno
    have cover : ∀ t : unitInterval,
        (∃ χ, UnitFrame χ ∧ LeastCost k A (a₀ * l ^ 2) W (between V₀ V t) u χ ∧
          size k (turn χ u) ∈ Set.Iic (1 / 500000 : ℝ)) ∨
        ∃ χ, UnitFrame χ ∧ LeastCost k A (a₀ * l ^ 2) W (between V₀ V t) u χ ∧
          size k (turn χ u) ∈ Set.Ici (1 / 250000 : ℝ) := by
      intro t
      obtain ⟨χ, h1, h2⟩ := exists_leastCost k A (a₀ * l ^ 2) W (between V₀ V t) u
      rcases le_total (size k (turn χ u)) (1 / 250000) with h3 | h3
      · exact Or.inl ⟨χ, h1, h2, sm t χ h1 h2 h3⟩
      · exact Or.inr ⟨χ, h1, h2, h3⟩
    have zero_mem : ∃ χ, UnitFrame χ ∧ LeastCost k A (a₀ * l ^ 2) W (between V₀ V 0) u χ ∧
        size k (turn χ u) ∈ Set.Iic (1 / 500000 : ℝ) := by
      refine ⟨fun _ ↦ c, fun _ ↦ hc, fun ζ hζ ↦ ?_, ?_⟩
      · have e : ∑ j, noise (star c * baseMean A (W j)) (between V₀ V 0 j) = 0 :=
          sum_eq_zero fun j _ ↦ by
            rw [noise_between, z₀ j, Set.Icc.coe_zero, zero_mul, mul_zero, add_zero]
        rw [frameCost_const hc, e, mul_zero, add_zero]
        unfold frameCost
        have h1 := h.least ζ hζ
        have h2 : 0 ≤ a₀ * l ^ 2 * ∑ j, noise (wordMean A (W j) ζ) (between V₀ V 0 j) :=
          mul_nonneg ha.le (sum_nonneg fun j _ ↦ noise_nonneg_of_le (bt 0 j) _)
        linarith
      · have h1 : size k (turn (fun _ ↦ c) u) = size k u :=
          size_turn_const (fun _ ↦ hc) (fun _ _ ↦ rfl) u
        exact Set.mem_Iic.mpr (h1.trans_le h.small)
    have one_mem := (cover 1).resolve_left hno
    obtain ⟨t, _, ⟨χ, a1, a2, a3⟩, χ', b1, b2, b3⟩ := isPreconnected_closed_iff.1
      (isPreconnected_univ (α := unitInterval)) _ _ c1 c2 (fun t _ ↦ cover t)
      ⟨0, Set.mem_univ _, zero_mem⟩ ⟨1, Set.mem_univ _, one_mem⟩
    have a4 := Set.mem_Iic.1 a3
    have b4 := Set.mem_Ici.1 b3
    have e := size_eq_of_leastCost h i (bt t) a1 a2 (by linarith) hΦ (nχ t χ a1 a2) hΦ' b1 b2
    linarith
  obtain ⟨χ, h1, h2, h3⟩ := key
  have e1 : between V₀ V 1 = V := funext fun j ↦ by
    unfold between
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  rw [e1] at h2
  exact ⟨χ, h1, h2, Set.mem_Iic.1 h3, noise_of_leastCost h h1 h2 hc⟩

end Path

/-! ## Section 7. The frame of a site that cannot be lowered is regular -/

section Regular

variable {ι : Type*} [Fintype ι] {k : Pt} {A : Finset Pt} {a₀ l b s τ δ : ℝ} {W : ι → Pt → ℍ}
  {V : ι → ℍ} {X : Pt → ℍ} {u : LinkField} {χ ζ : Pt → ℍ} {c T : ℍ}

/-- The size of a field in another frame. -/
theorem size_turn_le (hζ : UnitFrame ζ) (k : Pt) (v : LinkField) :
    size k (turn ζ v) ≤
      3 * (size k v + ∑ μ, ∑ y ∈ links k μ, ‖ζ (up y μ) - ζ y‖ ^ 2) := by
  unfold size
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ y ∈ links k μ, ‖v μ y - 1‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ y ∈ links k μ, ‖ζ (up y μ) - ζ y‖ ^ 2 := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by
    rw [hP]
    exact sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  have S0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∀ y, ‖turn ζ v μ y - 1‖ ≤ ‖v μ y - 1‖ + ‖ζ (up y μ) - ζ y‖ := fun y ↦ by
    have e : turn ζ v μ y - 1 = star (ζ y) * (v μ y - 1) * ζ (up y μ) +
        star (ζ y) * (ζ (up y μ) - ζ y) := by
      unfold turn
      rw [mul_sub, sub_mul, mul_one, mul_sub, star_mul_of_unit (hζ y)]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_turned (hζ y) (hζ (up y μ)), norm_mul, norm_star, hζ y, one_mul]
  have h2 : ∑ y ∈ links k μ, ‖ζ (up y μ) - ζ y‖ ^ 4 ≤ S ^ 2 := by
    have h3 : ∀ y ∈ links k μ, ‖ζ (up y μ) - ζ y‖ ^ 4 ≤ ‖ζ (up y μ) - ζ y‖ ^ 2 * S := by
      intro y hy
      have h4 : ‖ζ (up y μ) - ζ y‖ ^ 2 ≤ S := by
        rw [hS]
        exact single_le_sum (f := fun y ↦ ‖ζ (up y μ) - ζ y‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hy
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖ζ (up y μ) - ζ y‖))
      ring
    refine (sum_le_sum h3).trans (le_of_eq ?_)
    rw [← sum_mul, ← hS, sq]
  have h6 : ∑ y ∈ links k μ, ‖turn ζ v μ y - 1‖ ^ 4 ≤ 8 * (P + S ^ 2) := by
    have h7 : ∑ y ∈ links k μ, ‖turn ζ v μ y - 1‖ ^ 4 ≤
        ∑ y ∈ links k μ, 8 * (‖v μ y - 1‖ ^ 4 + ‖ζ (up y μ) - ζ y‖ ^ 4) :=
      sum_le_sum fun y _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (h1 y) 4).trans (pow_four_add_le _ _)
    rw [← mul_sum, sum_add_distrib, ← hP] at h7
    linarith
  rw [← hP, ← hS]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, h6.trans ?_⟩
  have h8 := Real.sq_sqrt P0
  nlinarith only [h8, mul_nonneg (Real.sqrt_nonneg P) S0, P0, sq_nonneg S]

/-- A unit quaternion near a frame. -/
theorem exists_unit_near (hA : A.Nonempty) (hχ : UnitFrame χ) (q : ℍ) (hs : spread A χ q ≤ s)
    (hs' : s ≤ 1 / 4) : ∃ c, ‖c‖ = 1 ∧ spread A χ c ≤ 4 * s := by
  have hc := card_pos_of hA
  have s0 : 0 ≤ s := (spread_nonneg A χ q).trans hs
  have h1 := (abs_norm_sub_one_le hA hχ q).trans (Real.sqrt_le_sqrt hs)
  have h3 : √s ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have q0 : 0 < ‖q‖ := by
    have h2 := (abs_le.mp (h1.trans h3)).1
    linarith
  refine ⟨dir q, norm_dir q0, ?_⟩
  have h4 : ‖q - dir q‖ ^ 2 ≤ s := by
    have e : q - dir q = (‖q‖ - 1) • dir q := by
      rw [sub_smul, norm_smul_dir q0, one_smul]
    rw [e, norm_smul, norm_dir q0, mul_one, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (le_of_eq (Real.sq_sqrt s0))
  have h5 : ∀ a ∈ A, ‖χ a - dir q‖ ^ 2 ≤ 2 * ‖χ a - q‖ ^ 2 + 2 * s := fun a _ ↦ by
    have h6 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub (χ a) q (dir q)) 2
    nlinarith only [h6, h4, sq_nonneg (‖χ a - q‖ - ‖q - dir q‖)]
  have h7 := sum_le_sum h5
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h7
  unfold spread at hs ⊢
  rw [inv_mul_le_iff₀ hc] at hs ⊢
  linarith

/-- **(7) `two_mul_one_sub_inner`.** The distance of a mean of unit quaternions from its coarse
    link along it is half of the mean of the squared distances. -/
theorem two_mul_one_sub_inner (hA : A.Nonempty) (hX : ∀ a, ‖X a‖ = 1) (hT : ‖T‖ = 1) :
    2 * (1 - inner ℝ (baseMean A X) T) = (#A : ℝ)⁻¹ * ∑ a ∈ A, ‖X a - T‖ ^ 2 := by
  have hn := card_pos_of hA
  have half : ∀ a, ‖X a - T‖ ^ 2 = 2 - 2 * inner ℝ (X a) T := fun a ↦ by
    rw [norm_sub_sq_real, hX a, hT]
    ring
  rw [sum_congr rfl fun a _ ↦ half a, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← sum_inner]
  unfold baseMean
  rw [real_inner_smul_left]
  linear_combination (-2) * inv_mul_cancel₀ hn.ne'

/-- A mean in a constant frame near a given one is as near to its coarse link. -/
theorem one_sub_inner_const_le (hA : A.Nonempty) (hX : ∀ a, ‖X a‖ = 1) (hT : ‖T‖ = 1)
    (hχ : UnitFrame χ) (hc : ‖c‖ = 1) :
    1 - inner ℝ (star c * baseMean A X) T ≤
      spread A χ c + 2 * (1 - inner ℝ (wordMean A X χ) T) := by
  have hn := card_pos_of hA
  have p1 : ∀ a, ‖star c * X a‖ = 1 := fun a ↦ by rw [norm_mul, norm_star, hc, hX a, one_mul]
  have p2 : ∀ a, ‖star (χ a) * X a‖ = 1 := fun a ↦ by
    rw [norm_mul, norm_star, hχ a, hX a, one_mul]
  have h1 : ∀ a ∈ A, ‖star c * X a - T‖ ^ 2 ≤
      2 * ‖χ a - c‖ ^ 2 + 2 * ‖star (χ a) * X a - T‖ ^ 2 := fun a _ ↦ by
    have p3 : ‖star c * X a - star (χ a) * X a‖ = ‖χ a - c‖ := by
      rw [← sub_mul, ← star_sub, norm_mul, norm_star, hX a, mul_one, norm_sub_rev]
    have h2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub (star c * X a) (star (χ a) * X a) T) 2
    rw [p3] at h2
    nlinarith only [h2, sq_nonneg (‖χ a - c‖ - ‖star (χ a) * X a - T‖)]
  have e : star c * baseMean A X = baseMean A fun a ↦ star c * X a :=
    (wordMean_const A X c).symm
  have e1 := two_mul_one_sub_inner hA p1 hT
  have e2 := two_mul_one_sub_inner hA p2 hT
  have e3 : wordMean A X χ = baseMean A fun a ↦ star (χ a) * X a := rfl
  rw [← e] at e1
  rw [← e3] at e2
  have h4 := mul_le_mul_of_nonneg_left (sum_le_sum h1) (inv_pos.mpr hn).le
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_add, ← e1] at h4
  unfold spread
  linarith

/-- **(7) `regular_frame`.** PROPOSITION C. Let the field in a box have a small energy, let the
    frame `χ` of the site have a small sum of its links and means near their coarse links, and let
    no other frame cost less by more than `δ`. Then the size of the field in the frame `χ` is at
    most a number times these small numbers. -/
theorem regular_frame (h0 : ∀ i, 0 < k i) (hd : ∀ i j, k i ≤ k j + 1) (hl : 0 < l)
    (hcard : (#A : ℝ) = l ^ 4) (hbox : (#(sites k) : ℝ) ≤ 81 * l ^ 4) (hAk : A ⊆ sites k)
    (ha₀ : 0 < a₀) (hW : ∀ j b, ‖W j b‖ = 1) (hm : (Fintype.card ι : ℝ) ≤ 8) (i : ι)
    (hV : ∀ j, ‖V j‖ = 1) (hu : UnitLinks u) (hE : energy k u ≤ 1 / 200000000)
    (hχ : UnitFrame χ) (hb : boxSum k (turn χ u) ≤ b * l ^ 2)
    (hτ : ∀ j, 1 - inner ℝ (wordMean A (W j) χ) (V j) ≤ τ)
    (hs : 256 * (1600000 * (1 + a₀)) ^ 2 * (1664 * b + 2 * τ) ≤ 1)
    (hlow : ∀ ζ, UnitFrame ζ → frameCost k A (a₀ * l ^ 2) W V u χ ≤
      frameCost k A (a₀ * l ^ 2) W V u ζ + δ) :
    size k (turn χ u) ≤
      960 * energy k u + 61440 * a₀ ^ 2 * (1664 * b + 2 * τ) + 6 * δ := by
  have l2 : 0 < l ^ 2 := pow_pos hl 2
  have hA : A.Nonempty := by
    rw [← card_pos]
    have h1 : (0 : ℝ) < #A := by
      rw [hcard]
      exact pow_pos hl 4
    exact_mod_cast h1
  obtain ⟨n, hn, hk, hk'⟩ := exists_side h0 hd
  obtain ⟨ρ, r1, r2, r3, _, _⟩ := exists_leastFrame_spec hu h0 hd (by linarith)
  have r4 := energy_turn r1 k u
  have r5 := unitLinks_turn hu r1
  -- the field, the words and the frame, read in a least frame of the field
  obtain ⟨u', hu'⟩ : ∃ u', u' = turn ρ u := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : ι → Pt → ℍ, W' = fun j b ↦ star (ρ b) * W j b := ⟨_, rfl⟩
  obtain ⟨χ', hχ'⟩ : ∃ χ' : Pt → ℍ, χ' = fun y ↦ star (ρ y) * χ y := ⟨_, rfl⟩
  have x1 : UnitFrame χ' := by
    rw [hχ']
    exact way_unit r1 hχ
  have x2 : (fun y ↦ ρ y * χ' y) = χ := by
    rw [hχ']
    exact way_eq r1 χ
  have x3 : turn χ' u' = turn χ u := by rw [hu', turn_turn, x2]
  rw [← hu'] at r2 r3 r4 r5
  have w1 : ∀ j b, ‖W' j b‖ = 1 := fun j b ↦ by
    rw [hW']
    exact (norm_mul _ _).trans (by rw [norm_star, r1 b, hW j b, one_mul])
  have cost : ∀ ζ, frameCost k A (a₀ * l ^ 2) W' V u' ζ =
      frameCost k A (a₀ * l ^ 2) W V u fun y ↦ ρ y * ζ y := fun ζ ↦ by
    rw [hW', hu']
    exact (frameCost_mul k A (a₀ * l ^ 2) W V u ρ ζ).symm
  have means : ∀ j, wordMean A (W' j) χ' = wordMean A (W j) χ := fun j ↦ by
    rw [hW']
    exact (wordMean_mul A (W j) ρ χ').symm.trans (congrArg (wordMean A (W j)) x2)
  -- the numbers
  have b0 : 0 ≤ b := by
    have h1 : 0 ≤ boxSum k (turn χ u) := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    refine le_of_mul_le_mul_right (?_ : 0 * l ^ 2 ≤ b * l ^ 2) l2
    rw [zero_mul]
    exact h1.trans hb
  have M1 : ∀ j, ‖baseMean A (W' j)‖ ≤ 1 := fun j ↦ norm_baseMean_le_one hA (w1 j)
  have τ0 : 0 ≤ τ := by
    refine le_trans ?_ (hτ i)
    have h1 : ‖wordMean A (W i) χ‖ ≤ 1 := norm_baseMean_le_one hA fun a ↦ by
      rw [norm_mul, norm_star, hχ a, hW i a, one_mul]
    have h2 := real_inner_le_norm (wordMean A (W i) χ) (V i)
    rw [hV i, mul_one] at h2
    linarith
  obtain ⟨m, hm'⟩ : ∃ m, m = 1664 * b + 2 * τ := ⟨_, rfl⟩
  rw [← hm'] at hs ⊢
  have m0 : 0 ≤ m := by
    rw [hm']
    positivity
  have m1 : m ≤ 1 / 256 := by
    have h1 : 1 ≤ (1600000 * (1 + a₀)) ^ 2 := one_le_pow₀ (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 m0
    linarith
  -- a constant near the frame
  obtain ⟨q, hq⟩ := exists_const_frame hn hk hk' χ'
  have d1 := sum_steps_le_boxSum x1 k u'
  have d2 := r2 χ' x1
  rw [x3] at d1 d2
  have d3 : spread A χ' q ≤ 416 * b := by
    have h1 := (mul_spread_le hl hcard hAk χ' q).trans hq
    refine le_of_mul_le_mul_left (?_ : l ^ 2 * spread A χ' q ≤ l ^ 2 * (416 * b)) l2
    linarith
  obtain ⟨c, c1, c2⟩ := exists_unit_near hA x1 q d3 (by linarith)
  have near : ∀ j, 1 - inner ℝ (star c * baseMean A (W' j)) (V j) ≤ m := fun j ↦ by
    have h1 := one_sub_inner_const_le hA (w1 j) (hV j) x1 c1
    rw [means j] at h1
    have h2 := hτ j
    linarith
  have M2 : ∀ j, ‖star c * baseMean A (W' j)‖ = ‖baseMean A (W' j)‖ := fun j ↦ by
    rw [norm_mul, norm_star, c1, one_mul]
  have held : Held k A n l a₀ W' u' :=
    { n0 := hn, lo := hk, hi := hk', l0 := hl, card := hcard, box := hbox, sub := hAk, a0 := ha₀,
      words := w1, few := hm, unit := r5, least := r2, small := by linarith,
      flat := by linarith
      near := fun j ↦ by
        have h1 := real_inner_le_norm (star c * baseMean A (W' j)) (V j)
        rw [hV j, mul_one, M2 j] at h1
        have h2 := near j
        linarith }
  -- the noises at the constant
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = 16 * √m := ⟨_, rfl⟩
  have Φ0 : 0 ≤ Φ := by
    rw [hΦ]
    positivity
  have Φ2 : Φ ^ 2 = 256 * m := by
    rw [hΦ, mul_pow, Real.sq_sqrt m0]
    norm_num
  have n1 : 32 * ∑ j, noise (star c * baseMean A (W' j)) (V j) ≤ Φ ^ 2 := by
    have h1 : ∑ j, noise (star c * baseMean A (W' j)) (V j) ≤ ∑ _j : ι, m :=
      sum_le_sum fun j _ ↦ by
        unfold noise
        have h2 := near j
        have h3 := M1 j
        rw [M2 j]
        linarith
    rw [sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hm m0
    rw [Φ2]
    linarith
  have n2 : 1600000 * (1 + a₀) * Φ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, Φ2, one_pow]
    linarith
  -- the small frame of least cost, and the way from it
  have hV1 : ∀ j, ‖V j‖ ≤ 1 := fun j ↦ (hV j).le
  obtain ⟨χ₁, y1, y2, y3, y4⟩ := exists_small_leastCost held i hV1 c1 Φ0 n1 n2
  have y5 : 32 * ∑ j, noise (wordMean A (W' j) χ₁) (V j) ≤ Φ ^ 2 := by linarith
  have y6 := steps_of_leastCost held i hV1 y1 y2 (by linarith) Φ0 y5 n2 x1
  have y7 := hlow (fun y ↦ ρ y * χ₁ y) (unitFrame_mul r1 y1)
  rw [cost χ₁, cost χ', x2] at y6
  have y9 := size_of_leastCost held hV1 y1 y2 (by linarith) Φ0 y5
  have y10 := size_turn_le (way_unit y1 x1) k (turn χ₁ u')
  rw [turn_turn, way_eq y1, x3] at y10
  have e1 : (a₀ * Φ / 2) ^ 2 = 64 * a₀ ^ 2 * m := by
    rw [div_pow, mul_pow, Φ2]
    ring
  rw [e1, r4] at y9
  linarith

end Regular

end

end Aperanton.AFrameThatCannotBeLoweredByMuchIsRegularInOneBoxOfABlockStep4D
