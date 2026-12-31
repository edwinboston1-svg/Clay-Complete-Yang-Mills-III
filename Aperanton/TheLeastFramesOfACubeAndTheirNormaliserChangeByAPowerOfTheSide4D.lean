/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AConfigurationOfABlockStepWithSmallDefectsIsRegularByTheVolumeOfSmallBalls4D
/-!
# The least frames of a cube and their normaliser change by a power of the side

Namespace `Aperanton.TheLeastFramesOfACubeAndTheirNormaliserChangeByAPowerOfTheSide4D`.

## What it binds

One framed block step of the side `L` in SU(2) on the four-dimensional torus. At every coarse site
`y` the frames of its cube carry the weight `exp (- m E (U, r))`, where `E (U, r)` is the sum of the
squares of the distances of the framed links of the cube from one, and the step divides by the
integral of this weight over the frames (`siteNorm`). `leastCorner L U y` is the least energy of the
frames over the fine field `U`. The module compares two fine fields that differ at the links of the
cube by at most `d`.

## What it proves

1. `abs_cost_sub_le`: THE COST OF A FRAME DEPENDS ON THE FIELD AS ITS SQUARED INCREMENTS. The cost
   is the energy of the links in the frame less that in the unit frame; for two fields without
   divergence on a box of sides at most `K` the two costs differ by at most `d (1 + 8 K)` times the
   squared increments of the frame.
2. `exists_const_of_least_frames`: THE LEAST FRAMES OF TWO FIELDS NEAR EACH OTHER are within
   `256 K ^ 4 d`, up to one constant unit quaternion on the right.
3. `abs_log_weight_sub_le`: two energies that differ by a small part `θ` of each give weights whose
   integrals have logarithms within `θ` times the logarithm of a lower bound of the integrals.
4. `log_siteNorm_add`, `exists_lower_weight`: the normaliser above the least energy is the integral
   of the weight of the costs above a least frame, and its logarithm is at least
   `- 3 * 10 ^ 6 L ^ 5 (1 + log M)` for a sharpness of at most `M ^ 2`.
5. `abs_log_frames_sub_le`: THE NORMALISER OF THE FRAMES OF A COARSE SITE ABOVE ITS LEAST ENERGY
   DEPENDS ON THE FIELD WITH A POWER OF THE SIDE: the logarithms over the two fields differ by at
   most `10 ^ 13 L ^ 10 (1 + log M) d`.

## The proof

The energy of the links in a frame is linear in the link field. For a field without divergence the
first variation vanishes, so a constant may be taken off the frame, and the inequality of Poincaré
on the box makes the difference of two costs a multiple of the squared increments. A frame costs at
least half of its squared increments above a least one (root 2961), so the difference of the costs
is a small part of each cost. The inequality of Gibbs turns this into the difference of the
logarithms, for the mean of an energy in its own weight is at most the logarithm of the inverse of
the integral.

## The row

In the inequality between four values of the effective weight of a level the sharpness `m` of the
frames grows with the coupling. Beside `m` times the least energy, which is compared by trial
frames, the normaliser leaves this logarithm, and here it changes over a box of fluctuations of the
size `κ ^ (-1/2) L ^ C` by a power of the side times that size: it goes into the error.

## The constants at the values the hypotheses force

With the coupling `κ = exp (X ^ 2)` and the side `L = 2 ^ J` with `J + 1 = X` the sharpness is at
most `κ`, so `log M` is at most `X ^ 2`, and for `d = κ ^ (-1/2) L ^ C` the bound is
`10 ^ 13 X ^ 2 L ^ (C + 10) κ ^ (-1/2)`, below `κ ^ (-1/4)` for a large coupling.

## The controls

For equal fields the bound is zero. The forged claim leaves out that the first field has no
divergence: then the first variation of the cost stays, and it is larger than every multiple of the
squared increments for a frame near one.

## The field it works towards

The inequality between four values of the effective weight of a level, and with it the exchange of
outsides at every level (roots 2982, 3002), which stands in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`incSum`; `incSum_nonneg`; `exists_const_near`; `sum_links_le_sites`; `sum_links_up_le_sites`;
`sum_inc_mul_le`; `NoDiv`; `noDiv_of_leastFrame`; `abs_cost_sub_le`; `cost_le`;
`half_incSum_le_cost`; `exists_unit_near`; `re_mul_comm`; `link_four_le`; `card_sites_le`;
`near_numbers`; `exists_const_of_least_frames`; `leastFrame_const`; `log_weight_sub_le`;
`abs_log_weight_sub_le`; `atPlaces`; `unitFrame_atPlaces`; `exists_atPlaces`; `siteEnergy_shifted`;
`leastCorner_eq`; `frameCostIn`; `log_siteNorm_add`; `incSum_near_le`; `exists_lower_weight`;
`normaliser_numbers`; `abs_log_frames_sub_le`.

## The domain of the statements

Boxes in four dimensions with sides between a number and twice this number for the least frames;
coarse tori with at least four sites a side, fine tori of `L` times the side, every sharpness, every
two fields whose energy in the cube is at most `10 ^ (-8)`.
-/

set_option autoImplicit false

namespace Aperanton.TheLeastFramesOfACubeAndTheirNormaliserChangeByAPowerOfTheSide4D



noncomputable section

open Finset MeasureTheory
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.LinkFieldsOnABox4D
open Aperanton.LeastFramesOnABox4D (LinkField UnitLinks UnitFrame turn LeastFrame dot dot_le
  dot_sub_right imPart imPart_of_mem im_sub_one norm_im_le sq_norm_sub_one abs_re_le turn_turn
  unitLinks_turn unitFrame_mul norm_turned star_mul_of_unit mul_star_of_unit size re_ge_of_size
  sum_sqrt_imPart_le div_eq_zero_of_leastFrame sum_dot_sub_const certificate)
open Aperanton.LeastFramesOnABox4D renaming linkSum → boxSum, linkSum_turn → boxSum_turn
open Aperanton.LeastFramesOnABox4D (energy)
open Aperanton.ExistenceOfLeastFramesOnABox4D (exists_leastFrame leastFrame_spec)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (cubeLinks
  integral_pos_cont)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (cornerEnergy)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (leastCorner)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D (smallBall
  smallBall_pos)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBox
  cubeBase boxField unitLinks_boxField near_place mem_cubeLinks cornerEnergy_box exists_family
  boxSum_congr_frame leastCorner_le_box exists_least_box)
open Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D
  (nearSet norm_sub_le_of_near near_mass_eq measurableSet_near)
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (siteEnergy siteNorm)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D (gibbsMean gibbsMean_mono
  gibbsMean_const_mul gibbsMean_self_le log_weight_ge)
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D
  (siteHaar)
open Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D (nearFine
  mem_nearFine card_nearFine_le)
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersFromAbove4D
  (continuous_siteEnergy)
open Aperanton.AConfigurationOfABlockStepWithSmallDefectsIsRegularByTheVolumeOfSmallBalls4D
  (weight_ge neg_log_smallBall_le sharp_mul_radius_le)

/-! ## Section 1. The increments of a frame and the energy of the links in it -/

section Box

variable {k : Pt} {K : ℕ} {u u' : LinkField} {χ χ' : Pt → ℍ} {d : ℝ}

/-- **THE SQUARED INCREMENTS OF A FRAME** along the links of a box. -/
def incSum (k : Pt) (χ : Pt → ℍ) : ℝ := ∑ μ, ∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ ^ 2

theorem incSum_nonneg (k : Pt) (χ : Pt → ℍ) : 0 ≤ incSum k χ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **THE INEQUALITY OF POINCARÉ ON A BOX** with sides of at most `K`. -/
theorem exists_const_near (hK : ∀ μ, k μ ≤ K) (χ : Pt → ℍ) :
    ∃ q : ℍ, ∑ y ∈ sites k, ‖χ y - q‖ ^ 2 ≤ 4 * (K : ℝ) ^ 2 * incSum k χ := by
  obtain ⟨q, hq⟩ := exists_const_sum_sq_le k χ
  refine ⟨q, hq.trans ?_⟩
  unfold incSum
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hK μ)) 2

/-- A sum over the links of a function of their first sites. -/
theorem sum_links_le_sites {f : Pt → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ μ, ∑ y ∈ links k μ, f y ≤ 4 * ∑ y ∈ sites k, f y := by
  have h1 : ∀ μ ∈ (univ : Finset (Fin 4)), ∑ y ∈ links k μ, f y ≤ ∑ y ∈ sites k, f y :=
    fun μ _ ↦ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ hf y
  have h2 := sum_le_card_nsmul _ _ _ h1
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  exact_mod_cast h2

/-- A sum over the links of a function of their second sites. -/
theorem sum_links_up_le_sites {f : Pt → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ μ, ∑ y ∈ links k μ, f (up y μ) ≤ 4 * ∑ y ∈ sites k, f y := by
  have h1 : ∀ μ ∈ (univ : Finset (Fin 4)), ∑ y ∈ links k μ, f (up y μ) ≤ ∑ y ∈ sites k, f y :=
    fun μ _ ↦ by
      rw [sum_up k μ f]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ hf y
  have h2 := sum_le_card_nsmul _ _ _ h1
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  exact_mod_cast h2

/-- The increments of a frame against its distance from a constant. -/
theorem sum_inc_mul_le (hK : ∀ μ, k μ ≤ K) {q : ℍ}
    (hq : ∑ y ∈ sites k, ‖χ y - q‖ ^ 2 ≤ 4 * (K : ℝ) ^ 2 * incSum k χ) :
    ∑ μ, ∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ * ‖χ y - q‖ ≤ 4 * K * incSum k χ := by
  have I0 := incSum_nonneg k χ
  rcases Nat.eq_zero_or_pos K with h0 | hK0
  · have h1 : ∀ μ, links k μ = ∅ := fun μ ↦ by
      refine eq_empty_of_forall_notMem fun y hy ↦ ?_
      have h2 := (mem_links.mp hy).2
      have h3 := hK μ
      omega
    rw [h0, Nat.cast_zero, mul_zero, zero_mul]
    exact le_of_eq (sum_eq_zero fun μ _ ↦ by rw [h1, sum_empty])
  have K0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have h1 : ∀ a b : ℝ, a * b ≤ 2 * K * a ^ 2 + (8 * (K : ℝ))⁻¹ * b ^ 2 := by
    intro a b
    have h2 := sq_nonneg (4 * K * a - b)
    have h3 : 2 * K * a ^ 2 + (8 * (K : ℝ))⁻¹ * b ^ 2 - a * b =
        (8 * (K : ℝ))⁻¹ * (4 * K * a - b) ^ 2 := by
      field_simp
      ring
    have h4 : 0 ≤ (8 * (K : ℝ))⁻¹ * (4 * K * a - b) ^ 2 := by positivity
    linarith only [h3, h4]
  have h2 : ∑ μ, ∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ * ‖χ y - q‖ ≤
      2 * K * incSum k χ + (8 * (K : ℝ))⁻¹ * ∑ μ, ∑ y ∈ links k μ, ‖χ y - q‖ ^ 2 := by
    unfold incSum
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun μ _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun y _ ↦ h1 _ _
  have h3 := sum_links_le_sites (k := k) (f := fun y ↦ ‖χ y - q‖ ^ 2) fun _ ↦ sq_nonneg _
  have h4 : (8 * (K : ℝ))⁻¹ * ∑ μ, ∑ y ∈ links k μ, ‖χ y - q‖ ^ 2 ≤
      (8 * (K : ℝ))⁻¹ * (4 * (4 * (K : ℝ) ^ 2 * incSum k χ)) :=
    mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hq (by norm_num)))
      (by positivity)
  have h5 : (8 * (K : ℝ))⁻¹ * (4 * (4 * (K : ℝ) ^ 2 * incSum k χ)) = 2 * K * incSum k χ := by
    field_simp
    ring
  linarith only [h2, h4, h5]

/-- A field without divergence: the first variation of the energy of its links vanishes. -/
def NoDiv (k : Pt) (u : LinkField) : Prop := ∀ z ∈ sites k, ∑ μ, divPart (imPart k u μ) μ z = 0

theorem noDiv_of_leastFrame (h : LeastFrame k u) : NoDiv k u :=
  fun _ hz ↦ div_eq_zero_of_leastFrame h hz

/-- **THE COST OF A FRAME DEPENDS ON THE FIELD AS ITS SQUARED INCREMENTS.** For two fields without
    divergence that differ at every link by at most `d`, the energies of the links in one frame,
    less those in the unit frame, differ by at most `d (1 + 8 K)` times the squared increments. -/
theorem abs_cost_sub_le (hK : ∀ μ, k μ ≤ K) (hχ : UnitFrame χ) (d0 : 0 ≤ d)
    (hd : ∀ μ, ∀ y ∈ links k μ, ‖u μ y - u' μ y‖ ≤ d) (hu : NoDiv k u) (hu' : NoDiv k u') :
    |(boxSum k (turn χ u) - boxSum k u) - (boxSum k (turn χ u') - boxSum k u')| ≤
      d * (1 + 8 * K) * incSum k χ := by
  obtain ⟨q, hq⟩ := exists_const_near hK χ
  have h1 : (boxSum k (turn χ u) - boxSum k u) - (boxSum k (turn χ u') - boxSum k u') =
      ∑ μ, ∑ y ∈ links k μ, (((u μ y).re - (u' μ y).re) * ‖χ (up y μ) - χ y‖ ^ 2 -
        2 * (dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y - q) -
          dot (imPart k u' μ y * (χ (up y μ) - χ y)) (χ y - q))) := by
    rw [boxSum_turn hχ, boxSum_turn hχ, sum_dot_sub_const hu χ q, sum_dot_sub_const hu' χ q]
    simp only [sum_sub_distrib, sub_mul, ← mul_sum]
    ring
  have h2 : ∀ μ, ∀ y ∈ links k μ, |((u μ y).re - (u' μ y).re) * ‖χ (up y μ) - χ y‖ ^ 2 -
      2 * (dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y - q) -
        dot (imPart k u' μ y * (χ (up y μ) - χ y)) (χ y - q))| ≤
      d * ‖χ (up y μ) - χ y‖ ^ 2 + 2 * d * (‖χ (up y μ) - χ y‖ * ‖χ y - q‖) := by
    intro μ y hy
    have a1 : |(u μ y).re - (u' μ y).re| ≤ d := by
      rw [← Quaternion.re_sub]
      exact (abs_re_le _).trans (hd μ y hy)
    have a2 : dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y - q) -
        dot (imPart k u' μ y * (χ (up y μ) - χ y)) (χ y - q) =
          inner ℝ ((u μ y - u' μ y).im * (χ (up y μ) - χ y)) (χ y - q) := by
      rw [imPart_of_mem hy, imPart_of_mem hy, Quaternion.im_sub, sub_mul, inner_sub_left]
      rfl
    have a3 : |dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y - q) -
        dot (imPart k u' μ y * (χ (up y μ) - χ y)) (χ y - q)| ≤
          d * (‖χ (up y μ) - χ y‖ * ‖χ y - q‖) := by
      rw [a2]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((norm_im_le _).trans (hd μ y hy)) (by positivity)
    have a4 : |((u μ y).re - (u' μ y).re) * ‖χ (up y μ) - χ y‖ ^ 2| ≤
        d * ‖χ (up y μ) - χ y‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖χ (up y μ) - χ y‖)]
      exact mul_le_mul_of_nonneg_right a1 (sq_nonneg _)
    rw [abs_le] at a3 a4 ⊢
    constructor
    · linarith only [a3.1, a3.2, a4.1, a4.2]
    · linarith only [a3.1, a3.2, a4.1, a4.2]
  have h3 := sum_inc_mul_le hK hq
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h4 : ∑ μ, |∑ y ∈ links k μ, (((u μ y).re - (u' μ y).re) * ‖χ (up y μ) - χ y‖ ^ 2 -
      2 * (dot (imPart k u μ y * (χ (up y μ) - χ y)) (χ y - q) -
        dot (imPart k u' μ y * (χ (up y μ) - χ y)) (χ y - q)))| ≤
      ∑ μ, ∑ y ∈ links k μ, (d * ‖χ (up y μ) - χ y‖ ^ 2 +
        2 * d * (‖χ (up y μ) - χ y‖ * ‖χ y - q‖)) :=
    sum_le_sum fun μ _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy ↦ h2 μ y hy)
  refine h4.trans ?_
  have h5 : ∑ μ, ∑ y ∈ links k μ, (d * ‖χ (up y μ) - χ y‖ ^ 2 +
      2 * d * (‖χ (up y μ) - χ y‖ * ‖χ y - q‖)) = d * incSum k χ +
        2 * d * ∑ μ, ∑ y ∈ links k μ, ‖χ (up y μ) - χ y‖ * ‖χ y - q‖ := by
    unfold incSum
    simp only [sum_add_distrib, ← mul_sum]
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two d0)
  linarith only [h6]

/-- **THE COST OF A FRAME** is at most `3 + 16 K` times its squared increments, for a field of unit
    quaternions without divergence. -/
theorem cost_le (hK : ∀ μ, k μ ≤ K) (hχ : UnitFrame χ) (hu : UnitLinks u) (hd : NoDiv k u) :
    boxSum k (turn χ u) - boxSum k u ≤ (3 + 16 * K) * incSum k χ := by
  obtain ⟨o, ho⟩ : ∃ o : LinkField, ∀ μ y, o μ y = 1 := ⟨fun _ _ ↦ 1, fun _ _ ↦ rfl⟩
  have h1 : NoDiv k o := by
    refine noDiv_of_leastFrame fun χ' _ ↦ ?_
    have h2 : boxSum k o = 0 := sum_eq_zero fun μ _ ↦ sum_eq_zero fun y _ ↦ by
      rw [ho, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [h2]
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : boxSum k (turn χ o) - boxSum k o = incSum k χ := by
    have h2 : boxSum k o = 0 := sum_eq_zero fun μ _ ↦ sum_eq_zero fun y _ ↦ by
      rw [ho, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [h2, sub_zero]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun y _ ↦ ?_
    have h4 : turn χ o μ y - 1 = star (χ y) * (χ (up y μ) - χ y) := by
      change star (χ y) * o μ y * χ (up y μ) - 1 = _
      rw [ho, mul_one, mul_sub, star_mul_of_unit (hχ y)]
    rw [h4, norm_mul, Quaternion.norm_star, hχ y, one_mul]
  have h5 := abs_cost_sub_le hK hχ zero_le_two (u := u) (u' := o) (fun μ y _ ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [hu μ y, ho, norm_one]
    norm_num) hd h1
  rw [h3] at h5
  have h6 := (abs_le.mp h5).2
  linarith only [h6]

end Box

/-! ## Section 2. The least frames of two fields near each other -/

section Near

variable {k : Pt} {K : ℕ} {u u' : LinkField} {χ χ' : Pt → ℍ} {d n : ℝ}

/-- Every frame costs at least half of its squared increments above a least one. -/
theorem half_incSum_le_cost (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    (hu : UnitLinks u) (hs : size k u ≤ 1 / 6656) (hl : LeastFrame k u) (hχ : UnitFrame χ) :
    1 / 2 * incSum k χ ≤ boxSum k (turn χ u) - boxSum k u := by
  have h1 := certificate hn hk hk' (fun z hz ↦ div_eq_zero_of_leastFrame hl hz)
    (fun μ y hy ↦ re_ge_of_size hu (hs.trans (by norm_num)) hy)
    ((sum_sqrt_imPart_le k u).trans hs) hχ
  unfold incSum
  linarith only [h1]

/-- A frame is near a constant unit quaternion, by its increments. -/
theorem exists_unit_near (hK : ∀ μ, k μ ≤ K) (hχ : UnitFrame χ) : ∃ q : ℍ, ‖q‖ = 1 ∧
    ∑ y ∈ sites k, ‖χ y - q‖ ^ 2 ≤ 16 * (K : ℝ) ^ 2 * incSum k χ := by
  obtain ⟨p, hp⟩ := exists_const_near hK χ
  obtain ⟨q, hq, h⟩ : ∃ q : ℍ, ‖q‖ = 1 ∧ ∀ y, ‖χ y - q‖ ≤ 2 * ‖χ y - p‖ := by
    by_cases h0 : p = 0
    · refine ⟨1, norm_one, fun y ↦ ?_⟩
      rw [h0, sub_zero, hχ y]
      refine (norm_sub_le _ _).trans ?_
      rw [hχ y, norm_one]
      norm_num
    · have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr h0
      refine ⟨(‖p‖⁻¹ : ℝ) • p, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne'], fun y ↦ ?_⟩
      have h1 : ‖p - (‖p‖⁻¹ : ℝ) • p‖ = |‖p‖ - 1| := by
        have h2 : p - (‖p‖⁻¹ : ℝ) • p = (1 - ‖p‖⁻¹ : ℝ) • p := by rw [sub_smul, one_smul]
        have h3 : (1 - ‖p‖⁻¹) * ‖p‖ = ‖p‖ - 1 := by
          rw [sub_mul, one_mul, inv_mul_cancel₀ hp0.ne']
        rw [h2, norm_smul, Real.norm_eq_abs, ← h3, abs_mul, abs_norm]
      have h4 := abs_norm_sub_norm_le (χ y) p
      rw [hχ y, abs_sub_comm] at h4
      have h5 := norm_sub_le_norm_sub_add_norm_sub (χ y) p ((‖p‖⁻¹ : ℝ) • p)
      linarith only [h1, h4, h5]
  refine ⟨q, hq, ?_⟩
  have h1 : ∑ y ∈ sites k, ‖χ y - q‖ ^ 2 ≤ 4 * ∑ y ∈ sites k, ‖χ y - p‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h y) 2
    linarith only [h2]
  linarith only [h1, hp]

theorem re_mul_comm (a b : ℍ) : (a * b).re = (b * a).re := by
  rw [Quaternion.re_mul, Quaternion.re_mul]
  ring

/-- One link in two frames and two fields: the alternating sum of the four energies is a product of
    the two differences, when the second frame is turned by a constant. -/
theorem link_four_le {a b a' b' q v v' : ℍ} (hb : ‖b‖ = 1) (ha' : ‖a'‖ = 1) (hq : ‖q‖ = 1)
    (ha : ‖a‖ = 1) (hb' : ‖b'‖ = 1) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) :
    ‖star a * v' * b - 1‖ ^ 2 - ‖star a * v * b - 1‖ ^ 2 + ‖star a' * v * b' - 1‖ ^ 2 -
      ‖star a' * v' * b' - 1‖ ^ 2 ≤ 2 * ‖v - v'‖ * (‖a - a' * q‖ + ‖b - b' * q‖) := by
  rw [sq_norm_sub_one, sq_norm_sub_one, sq_norm_sub_one, sq_norm_sub_one, norm_turned ha hb,
    norm_turned ha hb, norm_turned ha' hb', norm_turned ha' hb', hv, hv']
  have h1 : (star a' * (v - v') * b').re = (star (a' * q) * (v - v') * (b' * q)).re := by
    have h2 : star (a' * q) * (v - v') * (b' * q) = star q * (star a' * (v - v') * b' * q) := by
      rw [star_mul]
      noncomm_ring
    rw [h2, re_mul_comm (star q), mul_assoc (star a' * (v - v') * b') q (star q),
      mul_star_of_unit hq, mul_one]
  have h3 : star a * (v - v') * b - star (a' * q) * (v - v') * (b' * q) =
      star (a - a' * q) * (v - v') * b + star (a' * q) * (v - v') * (b - b' * q) := by
    rw [star_sub]
    noncomm_ring
  have h4 : (star a * (v - v') * b).re - (star (a' * q) * (v - v') * (b' * q)).re ≤
      ‖v - v'‖ * (‖a - a' * q‖ + ‖b - b' * q‖) := by
    rw [← Quaternion.re_sub, h3]
    refine (le_abs_self _).trans ((abs_re_le _).trans ((norm_add_le _ _).trans ?_))
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Quaternion.norm_star, Quaternion.norm_star, hb,
      norm_mul a' q, ha', hq]
    exact le_of_eq (by ring)
  have h5 : (star a * (v - v') * b).re = (star a * v * b).re - (star a * v' * b).re := by
    rw [mul_sub, sub_mul, Quaternion.re_sub]
  have h6 : (star a' * (v - v') * b').re = (star a' * v * b').re - (star a' * v' * b').re := by
    rw [mul_sub, sub_mul, Quaternion.re_sub]
  rw [← h1, h5, h6] at h4
  linarith only [h4]

theorem card_sites_le (hK : ∀ μ, k μ ≤ K) : (#(sites k) : ℝ) ≤ (K : ℝ) ^ 4 := by
  have h1 : #(sites k) = ∏ μ, k μ := by
    unfold sites
    rw [Fintype.card_piFinset]
    exact prod_congr rfl fun μ _ ↦ card_range _
  have h2 : ∏ μ, k μ ≤ ∏ _μ : Fin 4, K := prod_le_prod fun μ _ ↦ hK μ
  rw [prod_const, card_univ, Fintype.card_fin] at h2
  rw [h1]
  exact_mod_cast h2

/-- The numbers of the distance of two least frames. -/
theorem near_numbers {I T : ℝ} (I0 : 0 ≤ I) (h1 : I ≤ 16 * d * T)
    (h2 : T ^ 2 ≤ (K : ℝ) ^ 4 * (16 * (K : ℝ) ^ 2 * I)) :
    16 * (K : ℝ) ^ 2 * I ≤ (256 * (K : ℝ) ^ 4 * d) ^ 2 := by
  have h3 : I ^ 2 ≤ (16 * d * T) ^ 2 := pow_le_pow_left₀ I0 h1 2
  have h4 : (16 * d * T) ^ 2 ≤ 256 * d ^ 2 * ((K : ℝ) ^ 4 * (16 * (K : ℝ) ^ 2 * I)) := by
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 256 * d ^ 2)
    linarith only [h5]
  rcases I0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    positivity
  · have h6 : I * I ≤ 4096 * (K : ℝ) ^ 6 * d ^ 2 * I := by linarith only [h3, h4]
    have h7 : I ≤ 4096 * (K : ℝ) ^ 6 * d ^ 2 := le_of_mul_le_mul_right h6 h0
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 16 * (K : ℝ) ^ 2)
    linarith only [h8]

/-- **THE LEAST FRAMES OF TWO FIELDS NEAR EACH OTHER** are as near, up to one constant unit
    quaternion on the right and a power of the side of the box. -/
theorem exists_const_of_least_frames (hn : 0 < n) (hk : ∀ μ, n ≤ k μ)
    (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n) (hK : ∀ μ, k μ ≤ K) (d0 : 0 ≤ d) (hu : UnitLinks u)
    (hu' : UnitLinks u') (hχ : UnitFrame χ) (hχ' : UnitFrame χ')
    (hd : ∀ μ, ∀ y ∈ links k μ, ‖u μ y - u' μ y‖ ≤ d) (hl : LeastFrame k (turn χ u))
    (hl' : LeastFrame k (turn χ' u')) (hs : size k (turn χ u) ≤ 1 / 6656)
    (hs' : size k (turn χ' u') ≤ 1 / 6656) :
    ∃ q : ℍ, ‖q‖ = 1 ∧ ∀ y ∈ sites k, ‖χ y - χ' y * q‖ ≤ 256 * (K : ℝ) ^ 4 * d := by
  obtain ⟨s, hsd⟩ : ∃ s : Pt → ℍ, ∀ y, s y = star (χ' y) * χ y := ⟨_, fun _ ↦ rfl⟩
  have us : UnitFrame s := fun y ↦ by
    rw [hsd, norm_mul, Quaternion.norm_star, hχ y, hχ' y, one_mul]
  have us' : UnitFrame fun y ↦ star (s y) := fun y ↦ by rw [Quaternion.norm_star, us y]
  have e1 : turn s (turn χ' u') = turn χ u' := by
    rw [turn_turn]
    have h1 : (fun y ↦ χ' y * s y) = χ := funext fun y ↦ by
      rw [hsd, ← mul_assoc, mul_star_of_unit (hχ' y), one_mul]
    rw [h1]
  have e2 : turn (fun y ↦ star (s y)) (turn χ u) = turn χ' u := by
    rw [turn_turn]
    have h1 : (fun y ↦ χ y * star (s y)) = χ' := funext fun y ↦ by
      rw [hsd, star_mul, star_star, ← mul_assoc, mul_star_of_unit (hχ y), one_mul]
    rw [h1]
  have c1 := half_incSum_le_cost hn hk hk' (unitLinks_turn hu' hχ') hs' hl' us
  have c2 := half_incSum_le_cost hn hk hk' (unitLinks_turn hu hχ) hs hl us'
  have c3 : incSum k (fun y ↦ star (s y)) = incSum k s := by
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [← star_sub, Quaternion.norm_star]
  rw [e1] at c1
  rw [e2, c3] at c2
  obtain ⟨q, hq, h1⟩ := exists_unit_near hK us
  obtain ⟨f, hf⟩ : ∃ f : Pt → ℝ, ∀ y, f y = ‖χ y - χ' y * q‖ := ⟨_, fun _ ↦ rfl⟩
  have f0 : ∀ y, 0 ≤ f y := fun y ↦ by
    rw [hf]
    exact norm_nonneg _
  have fs : ∀ y, f y = ‖s y - q‖ := fun y ↦ by
    have h2 : χ y - χ' y * q = χ' y * (s y - q) := by
      rw [hsd, mul_sub, ← mul_assoc, mul_star_of_unit (hχ' y), one_mul]
    rw [hf, h2, norm_mul, hχ' y, one_mul]
  have h2 : boxSum k (turn χ u') - boxSum k (turn χ u) + boxSum k (turn χ' u) -
      boxSum k (turn χ' u') ≤ ∑ μ, ∑ y ∈ links k μ, 2 * d * (f y + f (up y μ)) := by
    have h3 : boxSum k (turn χ u') - boxSum k (turn χ u) + boxSum k (turn χ' u) -
        boxSum k (turn χ' u') = ∑ μ, ∑ y ∈ links k μ, (‖turn χ u' μ y - 1‖ ^ 2 -
          ‖turn χ u μ y - 1‖ ^ 2 + ‖turn χ' u μ y - 1‖ ^ 2 - ‖turn χ' u' μ y - 1‖ ^ 2) := by
      simp only [sum_sub_distrib, sum_add_distrib]
      rfl
    rw [h3]
    refine sum_le_sum fun μ _ ↦ sum_le_sum fun y hy ↦ ?_
    refine (link_four_le (hχ _) (hχ' _) hq (hχ _) (hχ' _) (hu μ y) (hu' μ y)).trans ?_
    rw [← hf, ← hf]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd μ y hy) zero_le_two)
      (add_nonneg (f0 _) (f0 _))
  have h3 : ∑ μ, ∑ y ∈ links k μ, 2 * d * (f y + f (up y μ)) ≤ 16 * d * ∑ y ∈ sites k, f y := by
    have h4 : ∑ μ, ∑ y ∈ links k μ, 2 * d * (f y + f (up y μ)) =
        2 * d * (∑ μ, ∑ y ∈ links k μ, f y + ∑ μ, ∑ y ∈ links k μ, f (up y μ)) := by
      simp only [← mul_sum, sum_add_distrib]
    have h5 := mul_le_mul_of_nonneg_left
      (add_le_add (sum_links_le_sites (k := k) f0) (sum_links_up_le_sites (k := k) f0))
      (mul_nonneg zero_le_two d0)
    rw [h4]
    linarith only [h5]
  have I0 := incSum_nonneg k s
  have h4 : (∑ y ∈ sites k, f y) ^ 2 ≤ (K : ℝ) ^ 4 * (16 * (K : ℝ) ^ 2 * incSum k s) := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    refine mul_le_mul (card_sites_le hK) ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    simp only [fs]
    exact h1
  have h7 : incSum k s ≤ 16 * d * ∑ y ∈ sites k, f y := by linarith only [c1, c2, h2, h3]
  have h5 := near_numbers I0 h7 h4
  refine ⟨q, hq, fun y hy ↦ ?_⟩
  rw [← hf]
  refine le_of_sq_le_sq ?_ (by positivity)
  have h6 : f y ^ 2 ≤ ∑ y ∈ sites k, ‖s y - q‖ ^ 2 := by
    rw [fs]
    exact single_le_sum (f := fun y ↦ ‖s y - q‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hy
  exact (h6.trans h1).trans h5

/-- A constant turn on the right keeps a least frame least. -/
theorem leastFrame_const {q : ℍ} (hq : ‖q‖ = 1) (h : LeastFrame k u) :
    LeastFrame k (turn (fun _ ↦ q) u) ∧ boxSum k (turn (fun _ ↦ q) u) = boxSum k u := by
  have h1 : ∀ v : LinkField, boxSum k (turn (fun _ ↦ q) v) = boxSum k v := by
    intro v
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun y _ ↦ ?_
    have h2 : turn (fun _ ↦ q) v μ y - 1 = star q * (v μ y - 1) * q := by
      change star q * v μ y * q - 1 = _
      rw [mul_sub, sub_mul, mul_one, star_mul_of_unit hq]
    rw [h2, norm_mul, norm_mul, Quaternion.norm_star, hq, one_mul, mul_one]
  refine ⟨fun χ hχ ↦ ?_, h1 u⟩
  rw [h1 u, turn_turn]
  exact h _ fun y ↦ by rw [norm_mul, hq, hχ y, one_mul]

end Near

/-! ## Section 3. The logarithm of the integral of a weight against that of a weight near it -/

section Weight

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν] {E F : S → ℝ} {θ v : ℝ}

/-- One half of the comparison of two weights. -/
theorem log_weight_sub_le (hE : Continuous E) (hF : Continuous F) (θ0 : 0 ≤ θ)
    (h1 : ∀ y, F y - E y ≤ θ * E y) (hv : 0 < v) (vE : v ≤ ∫ y, Real.exp (-E y) ∂ν) :
    Real.log (∫ y, Real.exp (-E y) ∂ν) - θ * -Real.log v ≤
      Real.log (∫ y, Real.exp (-F y) ∂ν) := by
  have h2 := log_weight_ge (ν := ν) hE hF
  have h3 : gibbsMean ν E (fun y ↦ F y - E y) ≤ gibbsMean ν E fun y ↦ θ * E y :=
    gibbsMean_mono hE (hF.sub hE) (continuous_const.mul hE) h1
  have h4 : gibbsMean ν E (fun y ↦ θ * E y) = θ * gibbsMean ν E E := gibbsMean_const_mul θ E E
  have h5 := mul_le_mul_of_nonneg_left (gibbsMean_self_le (ν := ν) hE hv vE) θ0
  have h6 : gibbsMean ν E (fun y ↦ F y - E y) ≤ θ * -Real.log v := by
    refine h3.trans ?_
    rw [h4]
    exact h5
  linarith only [h2, h6]

/-- **TWO ENERGIES THAT DIFFER BY A SMALL PART OF EACH** give weights whose integrals have
    logarithms that differ by this part of the logarithm of any lower bound of the integrals. -/
theorem abs_log_weight_sub_le (hE : Continuous E) (hF : Continuous F) (θ0 : 0 ≤ θ)
    (h1 : ∀ y, |F y - E y| ≤ θ * E y) (h2 : ∀ y, |F y - E y| ≤ θ * F y) (hv : 0 < v)
    (vE : v ≤ ∫ y, Real.exp (-E y) ∂ν) (vF : v ≤ ∫ y, Real.exp (-F y) ∂ν) :
    |Real.log (∫ y, Real.exp (-F y) ∂ν) - Real.log (∫ y, Real.exp (-E y) ∂ν)| ≤
      θ * -Real.log v := by
  have a1 := log_weight_sub_le hE hF θ0 (fun y ↦ (le_abs_self _).trans (h1 y)) hv vE
  have a2 := log_weight_sub_le hF hE θ0 (fun y ↦ by
    have h3 := (abs_le.mp (h2 y)).1
    linarith only [h3]) hv vF
  rw [abs_le]
  constructor
  · linarith only [a1]
  · linarith only [a2]

end Weight

/-! ## Section 4. The normaliser of the frames of a coarse site above its least energy -/

section Normaliser

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}
  {χ : Pt → ℍ} {U U' : Link4D Nf → SU2Group} {d m : ℝ}

/-- The frames of one family at the places of a cube. -/
def atPlaces (L : ℕ) (y : Site4D Nc) (s : Site4D Nf → SU2Group) : Pt → ℍ :=
  fun a ↦ quat (s (pt (cubeBase L y) a))

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem unitFrame_atPlaces (y : Site4D Nc) (s : Site4D Nf → SU2Group) :
    UnitFrame (atPlaces L y s) := fun _ ↦ norm_quat _

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- Every frame of the box is read off a family of group elements. -/
theorem exists_atPlaces (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (hχ : UnitFrame χ) : ∃ g : Site4D Nf → SU2Group,
      ∀ a ∈ sites (cubeBox L), atPlaces L y g a = χ a := by
  obtain ⟨r, hr⟩ := exists_family hL hNf h4 y hχ
  exact ⟨fun z ↦ r (y, z), hr⟩

/-- The energy of the frames `g s` is that of the frame `s` over the field read in `g`. -/
theorem siteEnergy_shifted (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) {g : Site4D Nf → SU2Group}
    (hg : ∀ a ∈ sites (cubeBox L), atPlaces L y g a = χ a) (s : Site4D Nf → SU2Group) :
    siteEnergy (charPlaq SU2Group su2FundRep) (cubeLinks L y) U (fun z ↦ g z * s z) =
      boxSum (cubeBox L) (turn (atPlaces L y s) (turn χ (boxField L y U))) := by
  have h1 := cornerEnergy_box hL hNf h4 y U fun p : Site4D Nc × Site4D Nf ↦ g p.2 * s p.2
  have h2 : cornerEnergy (cubeLinks L) U (fun p : Site4D Nc × Site4D Nf ↦ g p.2 * s p.2) y =
      siteEnergy (charPlaq SU2Group su2FundRep) (cubeLinks L y) U (fun z ↦ g z * s z) := rfl
  rw [← h2, h1, turn_turn]
  refine boxSum_congr_frame fun a ha ↦ ?_
  rw [← hg a ha]
  exact quat_mul _ _

/-- The energy of the links in a least frame of a cube is the least energy of the frames. -/
theorem leastCorner_eq (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) (hχ : UnitFrame χ)
    (hl : LeastFrame (cubeBox L) (turn χ (boxField L y U))) :
    leastCorner L U y = boxSum (cubeBox L) (turn χ (boxField L y U)) := by
  refine le_antisymm (leastCorner_le_box hL hNf h4 y U hχ) ?_
  obtain ⟨χ₀, h0, _, h2⟩ := exists_least_box hL hNf h4 y U
  rw [← h2]
  have h3 := hl (fun a ↦ star (χ a) * χ₀ a) fun a ↦ by
    rw [norm_mul, Quaternion.norm_star, hχ a, h0 a, one_mul]
  rw [turn_turn] at h3
  have h4' : (fun a ↦ χ a * (star (χ a) * χ₀ a)) = χ₀ := funext fun a ↦ by
    rw [← mul_assoc, mul_star_of_unit (hχ a), one_mul]
  rwa [h4'] at h3

/-- The cost of the frames `s` above the unit frame, over the field read in the frame `χ`. -/
def frameCostIn (L : ℕ) (y : Site4D Nc) (χ : Pt → ℍ) (U : Link4D Nf → SU2Group)
    (s : Site4D Nf → SU2Group) : ℝ :=
  boxSum (cubeBox L) (turn (atPlaces L y s) (turn χ (boxField L y U))) -
    boxSum (cubeBox L) (turn χ (boxField L y U))

/-- **THE NORMALISER OF THE FRAMES ABOVE THE LEAST ENERGY** is the integral of the weight of the
    costs above a least frame. -/
theorem log_siteNorm_add (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) (hχ : UnitFrame χ)
    (hl : LeastFrame (cubeBox L) (turn χ (boxField L y U))) (m : ℝ) :
    (Continuous fun s ↦ m * frameCostIn L y χ U s) ∧
      Real.log (siteNorm (charPlaq SU2Group su2FundRep) m (cubeLinks L y) U) +
        m * leastCorner L U y =
          Real.log (∫ s, Real.exp (-(m * frameCostIn L y χ U s)) ∂siteHaar Nf) := by
  obtain ⟨g, hg⟩ := exists_atPlaces hL hNf h4 y hχ
  have h1 : ∀ s, m * frameCostIn L y χ U s = m * siteEnergy (charPlaq SU2Group su2FundRep)
      (cubeLinks L y) U (fun z ↦ g z * s z) - m * leastCorner L U y := fun s ↦ by
    rw [siteEnergy_shifted hL hNf h4 y U hg, leastCorner_eq hL hNf h4 y U hχ hl, ← mul_sub]
    rfl
  have c1 : Continuous fun q : Site4D Nf → SU2Group ↦
      m * siteEnergy (charPlaq SU2Group su2FundRep) (cubeLinks L y) U q :=
    continuous_const.mul (continuous_siteEnergy _ U)
  have c2 : Continuous fun s : Site4D Nf → SU2Group ↦ fun z ↦ g z * s z :=
    continuous_pi fun z ↦ continuous_const.mul (continuous_apply z)
  have c3 : Continuous fun s : Site4D Nf → SU2Group ↦
      m * siteEnergy (charPlaq SU2Group su2FundRep) (cubeLinks L y) U (fun z ↦ g z * s z) :=
    c1.comp c2
  refine ⟨?_, ?_⟩
  · simp only [h1]
    exact c3.sub continuous_const
  · have h2 : siteNorm (charPlaq SU2Group su2FundRep) m (cubeLinks L y) U =
        ∫ s, Real.exp (-(m * siteEnergy (charPlaq SU2Group su2FundRep) (cubeLinks L y) U
          (fun z ↦ g z * s z))) ∂siteHaar Nf :=
      (integral_mul_left_eq_self (μ := siteHaar Nf) (fun q : Site4D Nf → SU2Group ↦
        Real.exp (-(m * siteEnergy (charPlaq SU2Group su2FundRep) (cubeLinks L y) U q))) g).symm
    have h3 : ∀ s, Real.exp (-(m * frameCostIn L y χ U s)) =
        Real.exp (-(m * siteEnergy (charPlaq SU2Group su2FundRep) (cubeLinks L y) U
          (fun z ↦ g z * s z))) * Real.exp (m * leastCorner L U y) := fun s ↦ by
      rw [h1, ← Real.exp_add]
      congr 1
      ring
    have h4 : 0 < ∫ s, Real.exp (-(m * siteEnergy (charPlaq SU2Group su2FundRep) (cubeLinks L y)
        U (fun z ↦ g z * s z))) ∂siteHaar Nf :=
      integral_pos_cont (Real.continuous_exp.comp c3.neg) fun _ ↦ Real.exp_pos _
    simp only [h3]
    rw [integral_mul_const, h2, Real.log_mul h4.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- The increments of frames near the unit. -/
theorem incSum_near_le {ε : ℝ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc)
    {s : Site4D Nf → SU2Group} (h : ∀ i ∈ (nearFine L y : Finset (Site4D Nf)), s i ∈ nearSet ε 1)
    (ε0 : 0 ≤ ε) : incSum (cubeBox L) (atPlaces L y s) ≤ 16 * (3 * L : ℕ) ^ 4 * ε := by
  have h1 : ∀ a ∈ sites (cubeBox L), ‖atPlaces L y s a - 1‖ ≤ √ε := fun a ha ↦ by
    have h2 := norm_sub_le_of_near (h _ (mem_nearFine.mpr (near_place hL hNf y ha)))
    rwa [quat_one] at h2
  have h3 : incSum (cubeBox L) (atPlaces L y s) ≤
      ∑ μ, ∑ a ∈ links (cubeBox L) μ, (4 * ε + 0 * a 0) := by
    refine sum_le_sum fun μ _ ↦ sum_le_sum fun a ha ↦ ?_
    have h4 := h1 a (mem_links.mp ha).1
    have h5 := h1 _ (up_mem_sites ha)
    have h6 : ‖atPlaces L y s (up a μ) - atPlaces L y s a‖ ≤ 2 * √ε := by
      have h7 := norm_sub_le (atPlaces L y s (up a μ) - 1) (atPlaces L y s a - 1)
      rw [sub_sub_sub_cancel_right] at h7
      linarith only [h4, h5, h7]
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    rw [mul_pow, Real.sq_sqrt ε0] at h8
    linarith only [h8]
  refine h3.trans ?_
  simp only [zero_mul, add_zero]
  have h9 := sum_links_le_sites (k := cubeBox L) (f := fun _ ↦ 4 * ε) fun _ ↦ by positivity
  refine h9.trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h10 := mul_le_mul_of_nonneg_right (card_sites_le (k := cubeBox L) (K := 3 * L)
    fun _ ↦ le_rfl) (by positivity : 0 ≤ 16 * ε)
  linarith only [h10]

/-- **A LOWER BOUND OF THE NORMALISER ABOVE THE LEAST ENERGY**, from the frames near the least ones:
    the logarithm is at least `- 3 * 10 ^ 6 L ^ 5 (1 + log M)` for a sharpness of at most
    `M ^ 2`. -/
theorem exists_lower_weight (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (m0 : 0 ≤ m) {M : ℕ}
    (hM : 0 < M) (hmM : m ≤ (M : ℝ) ^ 2) (y : Site4D Nc) :
    ∃ v : ℝ, 0 < v ∧ -Real.log v ≤ 3 * 10 ^ 6 * (L : ℝ) ^ 5 * (1 + Real.log M) ∧
      ∀ (U : Link4D Nf → SU2Group) (χ : Pt → ℍ), UnitFrame χ →
        LeastFrame (cubeBox L) (turn χ (boxField L y U)) →
        (Continuous fun s ↦ m * frameCostIn L y χ U s) →
          v ≤ ∫ s, Real.exp (-(m * frameCostIn L y χ U s)) ∂siteHaar Nf := by
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 32 / (M : ℝ) ^ 2 := ⟨_, rfl⟩
  have ε0 : 0 < ε := by
    rw [hε]
    have := zero_lt_one.trans_le M1
    positivity
  have hmε : m * ε ≤ 32 := by
    rw [hε]
    exact sharp_mul_radius_le hM hmM
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Site4D Nf), Q = nearFine L y := ⟨_, rfl⟩
  have hQc : (Q.card : ℝ) ≤ 81 * (L : ℝ) ^ 4 := by
    rw [hQ]
    exact card_nearFine_le hL hNf y
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 32 * ((3 + 16 * (3 * L : ℕ)) * (16 * (3 * L : ℕ) ^ 4)) := ⟨_, rfl⟩
  have b1 : 0 < smallBall ε ^ Q.card := pow_pos (smallBall_pos ε0) _
  refine ⟨Real.exp (-A) * smallBall ε ^ Q.card, mul_pos (Real.exp_pos _) b1, ?_,
    fun U χ hχ hl hc ↦ ?_⟩
  · rw [Real.log_mul (Real.exp_pos _).ne' b1.ne', Real.log_exp, Real.log_pow]
    have h3 := neg_log_smallBall_le hM
    rw [← hε] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg Q.card : (0 : ℝ) ≤ _)
    have l0 : 0 ≤ Real.log M := Real.log_nonneg M1
    have h5 := mul_le_mul_of_nonneg_right hQc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) l0)
    have h6 : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ L1 (by norm_num)
    have h7 : A ≤ 3 * 10 ^ 6 * (L : ℝ) ^ 5 := by
      rw [hA]
      push_cast
      have h8 : (0 : ℝ) ≤ (L : ℝ) ^ 5 := by positivity
      linarith only [h6, h8]
    have h9 := mul_le_mul_of_nonneg_right h6 l0
    have h10 : 0 ≤ (L : ℝ) ^ 5 * Real.log M := by positivity
    linarith only [h4, h5, h7, h9, h10]
  · have h1 : ∀ s ∈ {x : Site4D Nf → SU2Group | ∀ i ∈ Q, x i ∈ nearSet ε 1},
        m * frameCostIn L y χ U s ≤ A := fun s hs ↦ by
      rw [hQ] at hs
      have h2 := cost_le (k := cubeBox L) (K := 3 * L) (fun _ ↦ le_rfl)
        (unitFrame_atPlaces (L := L) y s) (unitLinks_turn (unitLinks_boxField L y U) hχ)
          (noDiv_of_leastFrame hl)
      have h3 := incSum_near_le hL hNf y hs ε0.le
      have h4 : frameCostIn L y χ U s ≤
          (3 + 16 * (3 * L : ℕ)) * (16 * (3 * L : ℕ) ^ 4 * ε) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      have h5 := mul_le_mul_of_nonneg_left h4 m0
      have h6 := mul_le_mul_of_nonneg_right hmε
        (by positivity : (0 : ℝ) ≤ (3 + 16 * (3 * L : ℕ)) * (16 * (3 * L : ℕ) ^ 4))
      rw [hA]
      linarith only [h5, h6]
    have h7 := weight_ge (ν := siteHaar Nf) hc (measurableSet_near Q (fun _ ↦ 1) ε) h1
    rw [near_mass_eq Q (fun _ ↦ 1) ε] at h7
    exact h7

/-- The numbers of the comparison of two normalisers. -/
theorem normaliser_numbers {L : ℕ} (hL : 0 < L) {l : ℝ} (l0 : 0 ≤ l) (d0 : 0 ≤ d) :
    2 * ((d + 2 * (256 * ((3 * L : ℕ) : ℝ) ^ 4 * d)) * (1 + 8 * (3 * L : ℕ))) *
      (3 * 10 ^ 6 * (L : ℝ) ^ 5 * (1 + l)) ≤ 10 ^ 13 * (L : ℝ) ^ 10 * (1 + l) * d := by
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : 2 * ((d + 2 * (256 * ((3 * L : ℕ) : ℝ) ^ 4 * d)) * (1 + 8 * (3 * L : ℕ))) ≤
      3 * 10 ^ 6 * (L : ℝ) ^ 5 * d := by
    push_cast
    have a1 : (1 : ℝ) ≤ (L : ℝ) ^ 5 := one_le_pow₀ L1
    have a2 : (L : ℝ) ≤ (L : ℝ) ^ 5 := le_self_pow₀ L1 (by norm_num)
    have a3 : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ L1 (by norm_num)
    have b1 := mul_le_mul_of_nonneg_right a1 d0
    have b2 := mul_le_mul_of_nonneg_right a2 d0
    have b3 := mul_le_mul_of_nonneg_right a3 d0
    have b4 : 0 ≤ (L : ℝ) ^ 5 * d := by positivity
    linarith only [b1, b2, b3, b4]
  have h2 : 0 ≤ 3 * 10 ^ 6 * (L : ℝ) ^ 5 * (1 + l) := by positivity
  refine (mul_le_mul_of_nonneg_right h1 h2).trans ?_
  have h3 : 0 ≤ (L : ℝ) ^ 10 * (1 + l) * d := by positivity
  have h4 : 3 * 10 ^ 6 * (L : ℝ) ^ 5 * d * (3 * 10 ^ 6 * (L : ℝ) ^ 5 * (1 + l)) =
      9 * 10 ^ 12 * ((L : ℝ) ^ 10 * (1 + l) * d) := by ring
  rw [h4]
  linarith only [h3]

/-- **THE NORMALISER OF THE FRAMES OF A COARSE SITE ABOVE ITS LEAST ENERGY DEPENDS ON THE FIELD WITH
    A POWER OF THE SIDE.** For two fields of small energy in the cube whose links differ by at most
    `d` there, the logarithms of the normalisers, each with the sharpness times the least energy
    added, differ by at most `10 ^ 13 L ^ 10 (1 + log M) d` for a sharpness of at most `M ^ 2`. -/
theorem abs_log_frames_sub_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (d0 : 0 ≤ d)
    (hd : ∀ e ∈ cubeLinks L y, ‖quat (U e) - quat (U' e)‖ ≤ d)
    (hE : energy (cubeBox L) (boxField L y U) ≤ 1 / 100000000)
    (hE' : energy (cubeBox L) (boxField L y U') ≤ 1 / 100000000) (m0 : 0 ≤ m) {M : ℕ}
    (hM : 0 < M) (hmM : m ≤ (M : ℝ) ^ 2) :
    |(Real.log (siteNorm (charPlaq SU2Group su2FundRep) m (cubeLinks L y) U) +
        m * leastCorner L U y) -
      (Real.log (siteNorm (charPlaq SU2Group su2FundRep) m (cubeLinks L y) U') +
        m * leastCorner L U' y)| ≤ 10 ^ 13 * (L : ℝ) ^ 10 * (1 + Real.log M) * d := by
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * L := ⟨_, rfl⟩
  have kpos : ∀ i, 0 < cubeBox L i := fun _ ↦ Nat.mul_pos (by norm_num) hL
  have kK : ∀ i, cubeBox L i ≤ K := fun _ ↦ le_of_eq hK.symm
  have n0 : (0 : ℝ) < (3 * L : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (by norm_num) hL)
  have nk : ∀ μ, ((3 * L : ℕ) : ℝ) ≤ cubeBox L μ := fun _ ↦ le_rfl
  have nk' : ∀ μ, (cubeBox L μ : ℝ) ≤ 2 * (3 * L : ℕ) := fun μ ↦ by
    have h1 : (cubeBox L μ : ℝ) = (3 * L : ℕ) := rfl
    rw [h1]
    linarith only [n0]
  have uu := unitLinks_boxField L y U
  have uu' := unitLinks_boxField L y U'
  obtain ⟨χ, hχ, hl⟩ := exists_leastFrame (cubeBox L) (boxField L y U)
  obtain ⟨χ', hχ', hl'⟩ := exists_leastFrame (cubeBox L) (boxField L y U')
  have s1 := (leastFrame_spec uu kpos (fun _ _ ↦ Nat.le_succ _) hE hχ hl).1
  have s1' := (leastFrame_spec uu' kpos (fun _ _ ↦ Nat.le_succ _) hE' hχ' hl').1
  have s2 : size (cubeBox L) (turn χ (boxField L y U)) ≤ 1 / 6656 := by linarith only [s1, hE]
  have s2' : size (cubeBox L) (turn χ' (boxField L y U')) ≤ 1 / 6656 := by
    linarith only [s1', hE']
  have hdb : ∀ μ, ∀ a ∈ links (cubeBox L) μ, ‖boxField L y U μ a - boxField L y U' μ a‖ ≤ d :=
    fun μ a ha ↦ hd _ ((mem_cubeLinks hL hNf h4 y (mem_links.mp ha).1).mpr ha)
  obtain ⟨q, hq, hn⟩ := exists_const_of_least_frames n0 nk nk' kK d0 uu uu' hχ hχ' hdb hl hl'
    s2 s2'
  -- the second frame turned by the constant
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Pt → ℍ, ∀ a, ψ a = χ' a * q := ⟨_, fun _ ↦ rfl⟩
  have uψ : UnitFrame ψ := fun a ↦ by rw [hψ, norm_mul, hχ' a, hq, one_mul]
  have tψ : turn ψ (boxField L y U') = turn (fun _ ↦ q) (turn χ' (boxField L y U')) := by
    rw [turn_turn]
    have h1 : ψ = fun a ↦ χ' a * q := funext hψ
    rw [h1]
  have lψ : LeastFrame (cubeBox L) (turn ψ (boxField L y U')) := by
    rw [tψ]
    exact (leastFrame_const hq hl').1
  have s3 : size (cubeBox L) (turn ψ (boxField L y U')) ≤ 1 / 6656 := by
    have h1 := (leastFrame_spec uu' kpos (fun _ _ ↦ Nat.le_succ _) hE' uψ lψ).1
    linarith only [h1, hE']
  simp only [← hψ] at hn
  -- the two fields in their least frames
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = d + 2 * (256 * (K : ℝ) ^ 4 * d) := ⟨_, rfl⟩
  have d₁0 : 0 ≤ d₁ := by
    rw [hd₁]
    positivity
  have near : ∀ μ, ∀ a ∈ links (cubeBox L) μ,
      ‖turn χ (boxField L y U) μ a - turn ψ (boxField L y U') μ a‖ ≤ d₁ := fun μ a ha ↦ by
    have h1 := hn a (mem_links.mp ha).1
    have h2 := hn _ (up_mem_sites ha)
    have h3 := hdb μ a ha
    have h5 : turn χ (boxField L y U) μ a - turn ψ (boxField L y U') μ a =
        star (χ a - ψ a) * boxField L y U μ a * χ (up a μ) +
          star (ψ a) * (boxField L y U μ a - boxField L y U' μ a) * χ (up a μ) +
            star (ψ a) * boxField L y U' μ a * (χ (up a μ) - ψ (up a μ)) := by
      change star (χ a) * boxField L y U μ a * χ (up a μ) -
        star (ψ a) * boxField L y U' μ a * ψ (up a μ) = _
      rw [star_sub]
      noncomm_ring
    rw [h5]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_mul, Quaternion.norm_star]
    rw [uu μ a, uu' μ a, uψ a, hχ (up a μ)]
    linarith only [h1, h2, h3, hd₁]
  -- the two costs
  obtain ⟨c1, e1⟩ := log_siteNorm_add hL hNf h4 y U hχ hl m
  obtain ⟨c2, e2⟩ := log_siteNorm_add hL hNf h4 y U' uψ lψ m
  obtain ⟨v, hv, hv1, hv2⟩ := exists_lower_weight hL hNf m0 hM hmM y
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 2 * (d₁ * (1 + 8 * K)) := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by
    rw [hθ]
    positivity
  have key : ∀ s, |m * frameCostIn L y χ U s - m * frameCostIn L y ψ U' s| ≤
      θ * (m * (1 / 2 * incSum (cubeBox L) (atPlaces L y s))) := fun s ↦ by
    have h1 := abs_cost_sub_le kK (unitFrame_atPlaces (L := L) y s) d₁0 near
      (noDiv_of_leastFrame hl) (noDiv_of_leastFrame lψ)
    rw [← mul_sub, abs_mul, abs_of_nonneg m0, hθ]
    refine (mul_le_mul_of_nonneg_left h1 m0).trans (le_of_eq ?_)
    ring
  have b1 : ∀ s, m * (1 / 2 * incSum (cubeBox L) (atPlaces L y s)) ≤ m * frameCostIn L y χ U s :=
    fun s ↦ mul_le_mul_of_nonneg_left (half_incSum_le_cost n0 nk nk' (unitLinks_turn uu hχ) s2
      hl (unitFrame_atPlaces y s)) m0
  have b2 : ∀ s, m * (1 / 2 * incSum (cubeBox L) (atPlaces L y s)) ≤ m * frameCostIn L y ψ U' s :=
    fun s ↦ mul_le_mul_of_nonneg_left (half_incSum_le_cost n0 nk nk' (unitLinks_turn uu' uψ) s3
      lψ (unitFrame_atPlaces y s)) m0
  have main := abs_log_weight_sub_le (ν := siteHaar Nf) c2 c1 θ0
    (fun s ↦ (key s).trans (mul_le_mul_of_nonneg_left (b2 s) θ0))
    (fun s ↦ (key s).trans (mul_le_mul_of_nonneg_left (b1 s) θ0)) hv (hv2 U' ψ uψ lψ c2)
      (hv2 U χ hχ hl c1)
  rw [e1, e2]
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine main.trans ((mul_le_mul_of_nonneg_left hv1 θ0).trans ?_)
  rw [hθ, hd₁, hK]
  exact normaliser_numbers hL (Real.log_nonneg M1) d0

end Normaliser

end

end Aperanton.TheLeastFramesOfACubeAndTheirNormaliserChangeByAPowerOfTheSide4D
