/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
import Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D
/-!
# The difference of two framed fields and their transitions is paid by the gains of an exchange

Namespace
`Aperanton.TheDifferenceOfTwoFramedFieldsAndTheirTransitionsIsPaidByTheGainsOfAnExchange4D`.

## What it binds

Two pairs of a fine field and frames in one block step, in the letters of a cube of the side `3 L`.
`meanGain M₁ M₂ = ‖M₁‖ ‖M₂‖ - ⟪M₁, M₂⟫` is what two means of framed lines gain when a part of one
pair is swapped into the other one, `gapDiff` the squared differences of the plaquettes,
`wordDiff A X₁ X₂` the mean squared difference of two families of words over a block `A`, and
`diffSize k v₁ v₂` the difference of two framed fields in the fourth powers. `frameCost` is the
energy of the frame of one coarse site with all else held, and a transition `ω` carries the framed
field of one coarse site to that of the next one on the sites that their cubes share.

## What it proves

1. `sq_norm_diff_le`: THE LENGTHS OF TWO MEANS. The lengths of the means of two families of unit
   quaternions differ, in the square, by at most eight times the part by which the means fall short
   of one, times the mean squared difference of the families.
2. `sum_sq_hub_sub_le`: the hubs of two frames that cannot be lowered by more than `δ` differ by the
   differences of what the noises pull, and by `δ`.
3. `transition_sq_le`: THE TRANSITIONS of the two pairs between two neighbouring cubes differ at
   every site, in the square, by at most 128 times the gain of their coarse link and
   `360000 (J + 1) ^ 2` times the differences of the framed fields in the two cubes, for the side
   `L = 2 ^ J`; and the framed lines differ by twice as much in the mean.
4. `diffSize_pair_le`: THE FRAMED FIELDS of two pairs that cannot save more than `δ` differ by at
   most 320 times the differences of their plaquettes, a number times `τ` times the differences of
   the lines and the gains, and a number times `l ^ 4 δ`.

## The proof

Two means of nearly full length whose gain is small point in nearly one direction, and by 1 their
lengths differ to the second order only; so the mean of the differences of the lines is paid by the
gain and by a small part of their mean square, which is taken to the left side. A line of a coarse
link is a line of the first field and a transition, so the mean difference of the transitions
follows, and `TwoFieldsOnOneBoxAndTheLargestDifferenceOfTheTransitionsBetweenTwoBoxes4D` bounds the
largest one. For 4 the certificate of the box is applied to the difference of the two fields, whose
divergence is the difference of the hubs.

## The row

The exchange of parts of two pairs has the squared differences of the plaquettes and the gains of
the coarse links as its gain. Here all other differences of the two pairs are paid by these two.

## The constants at the values the hypotheses force

Means of a length at least `1 - 1/1024`, and `192 (J + 1) S ≤ 1` for the root `S` of the sizes.
AGAINST THE QUANTITY IT STANDS BESIDE: the sizes are of the order of the energies near a coarse
site, so these must be small against `(log L) ^ (-2)`.

## The controls

Equal pairs: all differences and all gains are zero. The forged claim leaves the part with `δ` out
of 4: a field and its turn by a frame that is moved at one site refute it for `a₀ = 0`.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`meanGain`; `meanGain_nonneg`; `sq_norm_sub_eq`; `mean_sq_dev`; `sq_norm_diff_le`;
`sq_norm_dir_sub_le`; `wordDiff`; `wordDiff_nonneg`; `sq_norm_force_sub_le`; `sum_sq_pull_sub_le`;
`sum_sq_hub_sub_le`; `overlap`; `moved`; `overlap_self`; `overlap_of_ne`; `overlap_le`;
`ahead_mem_of_overlap`; `mem_links_of_overlap`; `midBlock_subset_overlap`; `diffSize_le_of_map`;
`diffSize_moved_le`; `diffSize_overlap_le`; `size_eq_diffSize`; `sum_four_le_diffSize`;
`norm_boxLine_sub_le`; `boxLine_one`; `mean_lineGap_le`; `transition_numbers`; `transition_sq_le`;
`boxLine_turn`; `gapDiff_turn_le`; `diffSize_pair_le`.

## The domain of the statements

Cubes of the side `3 L` with `L = 2 ^ J` in 3; boxes with sides between `n` and `2 n`, at most
`81 l ^ 4` sites and a block of `l ^ 4` of them in 4; one to eight coarse links at a site.
-/

set_option autoImplicit false

namespace Aperanton.TheDifferenceOfTwoFramedFieldsAndTheirTransitionsIsPaidByTheGainsOfAnExchange4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (noise)
open Aperanton.LinkFieldsOnABox4D (Pt sites links plaqs up mem_sites mem_links up_mem_sites)
open Aperanton.LeastFramesOnABox4D (LinkField UnitLinks UnitFrame turn size energy gap hub gap_turn
  links_of_plaq mul_star_of_unit star_mul_of_unit)
open Aperanton.TwoFieldsOnOneBoxAndTheLargestDifferenceOfTheTransitionsBetweenTwoBoxes4D (diffSize
  diffSize_nonneg diffSize_le gapDiff norm_transition_le)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBox
  midBlock mem_midBlock card_midBlock ahead boxLine)
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
  (allLinks sum_allLinks lineGap sum_sq_lineGap_le ahead_injective ahead_zero up_ahead sq_three_le)
open Aperanton.AFrameThatCannotBeLoweredByMuchIsRegularInOneBoxOfABlockStep4D
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D (norm_boxLine)

/-! ## Section 1. Two means of unit quaternions -/

section TwoMeans

variable {A : Finset Pt} {X X₁ X₂ : Pt → ℍ} {M₁ M₂ : ℍ} {ρ : ℝ}

/-- **(1) `meanGain`.** What two means gain by the difference of their directions. -/
def meanGain (M₁ M₂ : ℍ) : ℝ := ‖M₁‖ * ‖M₂‖ - inner ℝ M₁ M₂

theorem meanGain_nonneg (M₁ M₂ : ℍ) : 0 ≤ meanGain M₁ M₂ :=
  sub_nonneg.mpr (real_inner_le_norm M₁ M₂)

theorem sq_norm_sub_eq (M₁ M₂ : ℍ) :
    ‖M₁ - M₂‖ ^ 2 = (‖M₁‖ - ‖M₂‖) ^ 2 + 2 * meanGain M₁ M₂ := by
  unfold meanGain
  rw [norm_sub_sq_real]
  ring

/-- The mean of the squared distances of a family of unit quaternions from its mean. -/
theorem mean_sq_dev (hA : A.Nonempty) (hX : ∀ a, ‖X a‖ = 1) :
    ∑ a ∈ A, ‖X a - baseMean A X‖ ^ 2 = #A * (1 - ‖baseMean A X‖ ^ 2) := by
  have hn := card_pos_of hA
  obtain ⟨M, hM⟩ : ∃ M, M = baseMean A X := ⟨_, rfl⟩
  have h1 : ∑ a ∈ A, X a = (#A : ℝ) • M := by
    rw [hM]
    unfold baseMean
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have h2 : ∀ a, ‖X a - M‖ ^ 2 = (1 + ‖M‖ ^ 2) - 2 * inner ℝ (X a) M := fun a ↦ by
    rw [norm_sub_sq_real, hX a]
    ring
  rw [← hM, sum_congr rfl fun a _ ↦ h2 a, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← sum_inner, h1, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- **(1) `sq_norm_diff_le`.** The lengths of the means of two families of unit quaternions near
    their means differ in the square by the small number times the mean square of the difference. -/
theorem sq_norm_diff_le (hA : A.Nonempty) (h₁ : ∀ a, ‖X₁ a‖ = 1) (h₂ : ∀ a, ‖X₂ a‖ = 1)
    (hm₁ : 1 / 2 ≤ ‖baseMean A X₁‖) (hm₂ : 1 / 2 ≤ ‖baseMean A X₂‖)
    (r₁ : 1 - ‖baseMean A X₁‖ ≤ ρ) (r₂ : 1 - ‖baseMean A X₂‖ ≤ ρ) :
    (‖baseMean A X₁‖ - ‖baseMean A X₂‖) ^ 2 ≤
      8 * ρ * ((#A : ℝ)⁻¹ * ∑ a ∈ A, ‖X₁ a - X₂ a‖ ^ 2) := by
  have hn := card_pos_of hA
  have d₁ := mean_sq_dev hA h₁
  have d₂ := mean_sq_dev hA h₂
  have u₁ := norm_baseMean_le_one hA h₁
  have u₂ := norm_baseMean_le_one hA h₂
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = baseMean A X₁ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = baseMean A X₂ := ⟨_, rfl⟩
  have s₁ : ∑ a ∈ A, X₁ a = (#A : ℝ) • M₁ := by
    rw [hM₁]
    unfold baseMean
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have s₂ : ∑ a ∈ A, X₂ a = (#A : ℝ) • M₂ := by
    rw [hM₂]
    unfold baseMean
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [← hM₁] at d₁ u₁ hm₁ r₁ ⊢
  rw [← hM₂] at d₂ u₂ hm₂ r₂ ⊢
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ a ∈ A, ‖X₁ a - X₂ a‖ ^ 2 := ⟨_, rfl⟩
  rw [← hP]
  have P0 : 0 ≤ P := by
    rw [hP]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  -- the difference of the squares of the lengths, as a sum over the family
  have e1 : #A * (‖M₁‖ ^ 2 - ‖M₂‖ ^ 2) =
      ∑ a ∈ A, inner ℝ (X₁ a - X₂ a) ((M₁ - X₁ a) + (M₂ - X₂ a)) := by
    have h3 : ∀ a, inner ℝ (X₁ a - X₂ a) ((M₁ - X₁ a) + (M₂ - X₂ a)) =
        inner ℝ (X₁ a - X₂ a) (M₁ + M₂) := fun a ↦ by
      have h4 : (M₁ - X₁ a) + (M₂ - X₂ a) = (M₁ + M₂) - (X₁ a + X₂ a) := by abel
      have h5 : inner ℝ (X₁ a - X₂ a) (X₁ a + X₂ a) = 0 := by
        rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, h₁ a, h₂ a, real_inner_comm (X₁ a) (X₂ a)]
        ring
      rw [h4, inner_sub_right, h5, sub_zero]
    rw [sum_congr rfl fun a _ ↦ h3 a, ← sum_inner, sum_sub_distrib, s₁, s₂, ← smul_sub,
      real_inner_smul_left, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm M₁ M₂]
    ring
  have h6 : |#A * (‖M₁‖ ^ 2 - ‖M₂‖ ^ 2)| ≤
      ∑ a ∈ A, ‖X₁ a - X₂ a‖ * (‖X₁ a - M₁‖ + ‖X₂ a - M₂‖) := by
    rw [e1]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_sub_rev M₁, norm_sub_rev M₂]
  have h7 : (∑ a ∈ A, ‖X₁ a - X₂ a‖ * (‖X₁ a - M₁‖ + ‖X₂ a - M₂‖)) ^ 2 ≤
      P * (2 * (#A * (1 - ‖M₁‖ ^ 2) + #A * (1 - ‖M₂‖ ^ 2))) := by
    refine (sum_mul_sq_le_sq_mul_sq A _ _).trans ?_
    rw [← hP]
    refine mul_le_mul_of_nonneg_left ?_ P0
    rw [← d₁, ← d₂, ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun a _ ↦ by nlinarith only [sq_nonneg (‖X₁ a - M₁‖ - ‖X₂ a - M₂‖)]
  have h8 := (pow_le_pow_left₀ (abs_nonneg _) h6 2).trans h7
  rw [sq_abs] at h8
  have h9 : 2 * (#A * (1 - ‖M₁‖ ^ 2) + #A * (1 - ‖M₂‖ ^ 2)) ≤ #A * (8 * ρ) := by
    have h10 : 2 * ((1 - ‖M₁‖ ^ 2) + (1 - ‖M₂‖ ^ 2)) ≤ 8 * ρ := by
      nlinarith only [r₁, r₂, sq_nonneg (1 - ‖M₁‖), sq_nonneg (1 - ‖M₂‖)]
    have h11 := mul_le_mul_of_nonneg_left h10 hn.le
    linarith
  have h12 : (#A * (‖M₁‖ ^ 2 - ‖M₂‖ ^ 2)) ^ 2 ≤ P * (#A * (8 * ρ)) :=
    h8.trans (mul_le_mul_of_nonneg_left h9 P0)
  have h13 : (‖M₁‖ ^ 2 - ‖M₂‖ ^ 2) ^ 2 ≤ 8 * ρ * ((#A : ℝ)⁻¹ * P) := by
    have h14 : (#A : ℝ) ^ 2 * (‖M₁‖ ^ 2 - ‖M₂‖ ^ 2) ^ 2 ≤
        (#A : ℝ) ^ 2 * (8 * ρ * ((#A : ℝ)⁻¹ * P)) := by
      have h15 : (#A : ℝ) ^ 2 * (8 * ρ * ((#A : ℝ)⁻¹ * P)) =
          P * (#A * (8 * ρ)) * (#A * (#A : ℝ)⁻¹) := by ring
      rw [h15, mul_inv_cancel₀ hn.ne', mul_one, ← mul_pow]
      exact h12
    exact le_of_mul_le_mul_left h14 (pow_pos hn 2)
  refine le_trans ?_ h13
  have h16 : (‖M₁‖ ^ 2 - ‖M₂‖ ^ 2) ^ 2 = (‖M₁‖ - ‖M₂‖) ^ 2 * (‖M₁‖ + ‖M₂‖) ^ 2 := by ring
  rw [h16]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith))

/-- **(1) `sq_norm_dir_sub_le`.** The directions of two means differ by their gain. -/
theorem sq_norm_dir_sub_le (h₁ : 1 / 2 ≤ ‖M₁‖) (h₂ : 1 / 2 ≤ ‖M₂‖) :
    ‖dir M₁ - dir M₂‖ ^ 2 ≤ 8 * meanGain M₁ M₂ := by
  have p₁ : 0 < ‖M₁‖ := lt_of_lt_of_le (by norm_num) h₁
  have p₂ : 0 < ‖M₂‖ := lt_of_lt_of_le (by norm_num) h₂
  have h3 : inner ℝ M₁ M₂ = ‖M₁‖ * ‖M₂‖ * inner ℝ (dir M₁) (dir M₂) := by
    unfold dir
    rw [real_inner_smul_left, real_inner_smul_right]
    have h4 : ‖M₁‖ * ‖M₂‖ * (‖M₁‖⁻¹ * (‖M₂‖⁻¹ * inner ℝ M₁ M₂)) =
        (‖M₁‖ * ‖M₁‖⁻¹) * (‖M₂‖ * ‖M₂‖⁻¹) * inner ℝ M₁ M₂ := by ring
    rw [h4, mul_inv_cancel₀ p₁.ne', mul_inv_cancel₀ p₂.ne', one_mul, one_mul]
  have h5 : inner ℝ (dir M₁) (dir M₂) ≤ 1 := by
    refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_dir p₁, norm_dir p₂, one_mul]
  have h6 : 1 / 4 ≤ ‖M₁‖ * ‖M₂‖ := by nlinarith only [h₁, h₂]
  unfold meanGain
  rw [norm_sub_sq_real, norm_dir p₁, norm_dir p₂, h3]
  nlinarith only [mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr h5)]

end TwoMeans

/-! ## Section 2. The hubs of two frames that cannot be lowered by much -/

section TwoHubs

variable {ι : Type*} [Fintype ι] {k : Pt} {A : Finset Pt} {W₁ W₂ : ι → Pt → ℍ} {V : ι → ℍ}
  {v₁ v₂ : LinkField} {a a₀ l τ δ : ℝ}

/-- **(2) `wordDiff`.** The mean of the squared differences of two families of words. -/
def wordDiff (A : Finset Pt) (X₁ X₂ : Pt → ℍ) : ℝ := (#A : ℝ)⁻¹ * ∑ b ∈ A, ‖X₁ b - X₂ b‖ ^ 2

theorem wordDiff_nonneg (A : Finset Pt) (X₁ X₂ : Pt → ℍ) : 0 ≤ wordDiff A X₁ X₂ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The pulls of two families of words at one site. -/
theorem sq_norm_force_sub_le (hW₂ : ∀ j b, ‖W₂ j b‖ = 1) (hV : ∀ j, ‖V j‖ ≤ 1)
    (hM₁ : ∀ j, 1 / 2 ≤ ‖baseMean A (W₁ j)‖) (hM₂ : ∀ j, 1 / 2 ≤ ‖baseMean A (W₂ j)‖)
    (hτ : ∀ j, noise (baseMean A (W₁ j)) (V j) ≤ τ) (hm : (Fintype.card ι : ℝ) ≤ 8) (z : Pt) :
    ‖force A W₁ V z - force A W₂ V z‖ ^ 2 ≤ 16 * ∑ j, (4 * τ * ‖W₁ j z - W₂ j z‖ ^ 2 +
      8 * meanGain (baseMean A (W₁ j)) (baseMean A (W₂ j))) := by
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ, ∀ j, F j = ‖W₁ j z - W₂ j z‖ *
      ‖noiseGrad (baseMean A (W₁ j)) (V j)‖ +
        ‖dir (baseMean A (W₁ j)) - dir (baseMean A (W₂ j))‖ := ⟨_, fun _ ↦ rfl⟩
  have h1 : ‖force A W₁ V z - force A W₂ V z‖ ≤ ∑ j, F j := by
    unfold force
    rw [← sum_sub_distrib]
    refine norm_sum_le_of_le _ fun j _ ↦ ?_
    have h2 : W₁ j z * star (noiseGrad (baseMean A (W₁ j)) (V j)) -
        W₂ j z * star (noiseGrad (baseMean A (W₂ j)) (V j)) =
          (W₁ j z - W₂ j z) * star (noiseGrad (baseMean A (W₁ j)) (V j)) +
            W₂ j z * star (dir (baseMean A (W₁ j)) - dir (baseMean A (W₂ j))) := by
      unfold noiseGrad
      rw [star_sub, star_sub, star_sub]
      noncomm_ring
    rw [h2, hF]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_star, norm_star, hW₂, one_mul]
  have h3 : ∀ j, F j ^ 2 ≤ 2 * (4 * τ * ‖W₁ j z - W₂ j z‖ ^ 2 +
      8 * meanGain (baseMean A (W₁ j)) (baseMean A (W₂ j))) := fun j ↦ by
    have h4 := sq_norm_dir_sub_le (hM₁ j) (hM₂ j)
    have h5 := (sq_norm_noiseGrad_le (hM₁ j) (hV j)).trans
      (mul_le_mul_of_nonneg_left (hτ j) (by norm_num : (0 : ℝ) ≤ 4))
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖W₁ j z - W₂ j z‖)
    rw [hF]
    refine (add_sq_le (a := ‖W₁ j z - W₂ j z‖ * ‖noiseGrad (baseMean A (W₁ j)) (V j)‖)
      (b := ‖dir (baseMean A (W₁ j)) - dir (baseMean A (W₂ j))‖)).trans ?_
    rw [mul_pow]
    linarith only [h4, h6]
  have h7 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := F))
  rw [card_univ] at h7
  have h8 := sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) ↦ h3 j
  rw [← mul_sum] at h8
  have h9 : 0 ≤ ∑ j, F j ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine h7.trans ((mul_le_mul_of_nonneg_right hm h9).trans ?_)
  linarith only [h8]

/-- **(2) `sum_sq_pull_sub_le`.** The pulls of the noises on two frames, over all sites of the box.
    The powers of the side of the block cancel. -/
theorem sum_sq_pull_sub_le (hl : 0 < l) (hA : (#A : ℝ) = l ^ 4) (hAk : A ⊆ sites k)
    (hW₂ : ∀ j b, ‖W₂ j b‖ = 1) (hV : ∀ j, ‖V j‖ ≤ 1)
    (hM₁ : ∀ j, 1 / 2 ≤ ‖baseMean A (W₁ j)‖) (hM₂ : ∀ j, 1 / 2 ≤ ‖baseMean A (W₂ j)‖)
    (hτ : ∀ j, noise (baseMean A (W₁ j)) (V j) ≤ τ) (hm : (Fintype.card ι : ℝ) ≤ 8) :
    ∑ z ∈ sites k, ‖pullAt A (a₀ * l ^ 2) W₁ V z - pullAt A (a₀ * l ^ 2) W₂ V z‖ ^ 2 ≤
      16 * a₀ ^ 2 * ∑ j, (4 * τ * wordDiff A (W₁ j) (W₂ j) +
        8 * meanGain (baseMean A (W₁ j)) (baseMean A (W₂ j))) := by
  have l4 : 0 < l ^ 4 := pow_pos hl 4
  have hn : (0 : ℝ) < #A := by
    rw [hA]
    exact l4
  obtain ⟨c, hc⟩ : ∃ c, c = a₀ * l ^ 2 * (#A : ℝ)⁻¹ := ⟨_, rfl⟩
  have c2 : c ^ 2 * (#A : ℝ) = a₀ ^ 2 := by
    rw [hc, hA]
    have h : (a₀ * l ^ 2 * (l ^ 4)⁻¹) ^ 2 * l ^ 4 =
        a₀ ^ 2 * (l ^ 4 * (l ^ 4)⁻¹) * (l ^ 4 * (l ^ 4)⁻¹) := by ring
    rw [h, mul_inv_cancel₀ l4.ne', mul_one, mul_one]
  have h1 : ∀ z, ‖pullAt A (a₀ * l ^ 2) W₁ V z - pullAt A (a₀ * l ^ 2) W₂ V z‖ ^ 2 =
      if z ∈ A then c ^ 2 * ‖force A W₁ V z - force A W₂ V z‖ ^ 2 else 0 := fun z ↦ by
    unfold pullAt
    split_ifs with hz
    · rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hc]
    · rw [sub_zero, norm_zero]
      norm_num
  have h2 : ∑ z ∈ sites k, ‖pullAt A (a₀ * l ^ 2) W₁ V z - pullAt A (a₀ * l ^ 2) W₂ V z‖ ^ 2 =
      ∑ z ∈ A, c ^ 2 * ‖force A W₁ V z - force A W₂ V z‖ ^ 2 := by
    rw [sum_congr rfl fun z _ ↦ h1 z, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hAk]
  rw [h2, ← mul_sum]
  have h3 := sum_le_sum fun z (_ : z ∈ A) ↦ sq_norm_force_sub_le hW₂ hV hM₁ hM₂ hτ hm z
  rw [← mul_sum, sum_comm] at h3
  have h4 : ∑ j, ∑ z ∈ A, (4 * τ * ‖W₁ j z - W₂ j z‖ ^ 2 +
      8 * meanGain (baseMean A (W₁ j)) (baseMean A (W₂ j))) =
        #A * ∑ j, (4 * τ * wordDiff A (W₁ j) (W₂ j) +
          8 * meanGain (baseMean A (W₁ j)) (baseMean A (W₂ j))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold wordDiff
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have h5 : (#A : ℝ) * (4 * τ * ((#A : ℝ)⁻¹ * ∑ b ∈ A, ‖W₁ j b - W₂ j b‖ ^ 2) +
        8 * meanGain (baseMean A (W₁ j)) (baseMean A (W₂ j))) =
          (#A * (#A : ℝ)⁻¹) * (4 * τ * ∑ b ∈ A, ‖W₁ j b - W₂ j b‖ ^ 2) +
            #A * (8 * meanGain (baseMean A (W₁ j)) (baseMean A (W₂ j))) := by ring
    rw [h5, mul_inv_cancel₀ hn.ne', one_mul]
  rw [h4] at h3
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg c)).trans (le_of_eq ?_)
  rw [← c2]
  ring

/-- **(2) `sum_sq_hub_sub_le`.** THE HUBS OF TWO FRAMES that cannot be lowered by more than `δ`. -/
theorem sum_sq_hub_sub_le (hl : 0 < l) (hA : (#A : ℝ) = l ^ 4)
    (hbox : (#(sites k) : ℝ) ≤ 81 * l ^ 4) (hAk : A ⊆ sites k) (a0 : 0 ≤ a₀) (d0 : 0 ≤ δ)
    (hW₁ : ∀ j b, ‖W₁ j b‖ = 1) (hW₂ : ∀ j b, ‖W₂ j b‖ = 1) (hV : ∀ j, ‖V j‖ ≤ 1)
    (hM₁ : ∀ j, 1 / 2 ≤ ‖baseMean A (W₁ j)‖) (hM₂ : ∀ j, 1 / 2 ≤ ‖baseMean A (W₂ j)‖)
    (hτ : ∀ j, noise (baseMean A (W₁ j)) (V j) ≤ τ) (hm : (Fintype.card ι : ℝ) ≤ 8)
    (l1 : 1 ≤ l) (hv₁ : UnitLinks v₁) (hv₂ : UnitLinks v₂)
    (h₁ : ∀ χ, UnitFrame χ → frameCost k A (a₀ * l ^ 2) W₁ V v₁ (fun _ ↦ 1) ≤
      frameCost k A (a₀ * l ^ 2) W₁ V v₁ χ + δ)
    (h₂ : ∀ χ, UnitFrame χ → frameCost k A (a₀ * l ^ 2) W₂ V v₂ (fun _ ↦ 1) ≤
      frameCost k A (a₀ * l ^ 2) W₂ V v₂ χ + δ) :
    ∑ z ∈ sites k, ‖(hub k v₁ z).im - (hub k v₂ z).im‖ ^ 2 ≤
      12 * a₀ ^ 2 * ∑ j, (4 * τ * wordDiff A (W₁ j) (W₂ j) +
        8 * meanGain (baseMean A (W₁ j)) (baseMean A (W₂ j))) +
          23328 * (1 + a₀) * l ^ 4 * δ := by
  obtain ⟨E, hE⟩ : ∃ E, E = 8 * (a₀ * l ^ 2 * (Fintype.card ι * (#A : ℝ)⁻¹ ^ 2) +
      (16 + a₀ * l ^ 2 * (#A : ℝ)⁻¹ * (2 * Fintype.card ι))) * δ := ⟨_, rfl⟩
  have a1 : 0 ≤ a₀ * l ^ 2 := mul_nonneg a0 (sq_nonneg l)
  have l4 : 0 < l ^ 4 := pow_pos hl 4
  have E1 : E ≤ 192 * (1 + a₀) * δ := by
    rw [hE, hA]
    refine mul_le_mul_of_nonneg_right ?_ d0
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have p1 : l ^ 2 * (l ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one l4]
      exact pow_le_pow_right₀ l1 (by norm_num)
    have p2 : (l ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ l1)
    have p3 : 0 ≤ (l ^ 4)⁻¹ := inv_nonneg.mpr l4.le
    have p4 : 0 ≤ l ^ 2 * (l ^ 4)⁻¹ := mul_nonneg (sq_nonneg l) p3
    have p5 : l ^ 2 * (l ^ 4)⁻¹ ^ 2 ≤ 1 := by
      have h : l ^ 2 * (l ^ 4)⁻¹ ^ 2 = l ^ 2 * (l ^ 4)⁻¹ * (l ^ 4)⁻¹ := by ring
      rw [h]
      exact (mul_le_of_le_one_right p4 p2).trans p1
    have p6 : a₀ * l ^ 2 * (Fintype.card ι * (l ^ 4)⁻¹ ^ 2) ≤ 8 * a₀ := by
      have h : a₀ * l ^ 2 * (Fintype.card ι * (l ^ 4)⁻¹ ^ 2) =
          a₀ * (Fintype.card ι * (l ^ 2 * (l ^ 4)⁻¹ ^ 2)) := by ring
      rw [h, mul_comm (8 : ℝ)]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right c0 p5).trans hm) a0
    have p7 : a₀ * l ^ 2 * (l ^ 4)⁻¹ * (2 * Fintype.card ι) ≤ 16 * a₀ := by
      have h : a₀ * l ^ 2 * (l ^ 4)⁻¹ * (2 * Fintype.card ι) =
          a₀ * (2 * (Fintype.card ι * (l ^ 2 * (l ^ 4)⁻¹))) := by ring
      rw [h, mul_comm (16 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ a0
      have h2 := (mul_le_of_le_one_right c0 p1).trans hm
      linarith
    linarith
  have E0 : 0 ≤ E := by
    rw [hE]
    positivity
  obtain ⟨p₁, hp₁⟩ : ∃ p : Pt → ℍ, ∀ z, p z = pullAt A (a₀ * l ^ 2) W₁ V z := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p : Pt → ℍ, ∀ z, p z = pullAt A (a₀ * l ^ 2) W₂ V z := ⟨_, fun _ ↦ rfl⟩
  have key : ∀ z ∈ sites k, ‖(hub k v₁ z).im - (hub k v₂ z).im‖ ^ 2 ≤
      3 / 4 * ‖p₁ z - p₂ z‖ ^ 2 + 3 / 2 * E := fun z hz ↦ by
    have e₁ := one_site a1 hW₁ hV hM₁ hv₁ hz h₁
    have e₂ := one_site a1 hW₂ hV hM₂ hv₂ hz h₂
    rw [← hE, ← hp₁] at e₁
    rw [← hE, ← hp₂] at e₂
    have h3 : (2 : ℝ) • ((hub k v₁ z).im - (hub k v₂ z).im) =
        ((2 : ℝ) • hub k v₁ z - p₁ z).im - ((2 : ℝ) • hub k v₂ z - p₂ z).im +
          (p₁ z - p₂ z).im := by
      rw [Quaternion.im_sub, Quaternion.im_sub, Quaternion.im_sub, Quaternion.im_smul,
        Quaternion.im_smul, smul_sub]
      abel
    have h5 : 2 * ‖(hub k v₁ z).im - (hub k v₂ z).im‖ ≤
        ‖((2 : ℝ) • hub k v₁ z - p₁ z).im‖ + ‖((2 : ℝ) • hub k v₂ z - p₂ z).im‖ +
          ‖p₁ z - p₂ z‖ := by
      have h6 : ‖(2 : ℝ) • ((hub k v₁ z).im - (hub k v₂ z).im)‖ =
          2 * ‖(hub k v₁ z).im - (hub k v₂ z).im‖ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      rw [← h6, h3]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _)
        (Aperanton.LeastFramesOnABox4D.norm_im_le _))
    have h7 := pow_le_pow_left₀ (mul_nonneg zero_le_two (norm_nonneg _)) h5 2
    have h8 := sq_three_le ‖((2 : ℝ) • hub k v₁ z - p₁ z).im‖
      ‖((2 : ℝ) • hub k v₂ z - p₂ z).im‖ ‖p₁ z - p₂ z‖
    rw [mul_pow] at h7
    linarith only [h7, h8, e₁, e₂]
  have h9 := sum_le_sum key
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h9
  have h10 := sum_sq_pull_sub_le (a₀ := a₀) hl hA hAk hW₂ hV hM₁ hM₂ hτ hm
  have h11 : ∑ z ∈ sites k, ‖p₁ z - p₂ z‖ ^ 2 =
      ∑ z ∈ sites k, ‖pullAt A (a₀ * l ^ 2) W₁ V z - pullAt A (a₀ * l ^ 2) W₂ V z‖ ^ 2 :=
    sum_congr rfl fun z _ ↦ by rw [hp₁, hp₂]
  rw [← h11] at h10
  have h12 := mul_le_mul hbox (mul_le_mul_of_nonneg_left E1 (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (mul_nonneg (by norm_num) E0) (by positivity)
  refine h9.trans ?_
  have h13 : 81 * l ^ 4 * (3 / 2 * (192 * (1 + a₀) * δ)) = 23328 * (1 + a₀) * l ^ 4 * δ := by ring
  rw [h13] at h12
  linarith only [h10, h12]

end TwoHubs

/-! ## Section 3. The transitions between two neighbouring cubes -/

section Transitions

variable {L J : ℕ} {ν : Fin 4} {u₁ u₂ w₁ w₂ : LinkField} {ω₁ ω₂ : Pt → ℍ} {S : ℝ}

/-- **(3) `overlap`.** What the cubes of two neighbours along `ν` have in common, in the letters of
    the second one. -/
def overlap (L : ℕ) (ν : Fin 4) : Pt := Function.update (cubeBox L) ν (2 * L)

/-- **(3) `moved`.** A field on the first cube, in the letters of the second one. -/
def moved (L : ℕ) (ν : Fin 4) (u : LinkField) : LinkField := fun μ a ↦ u μ (ahead a ν L)

theorem overlap_self : overlap L ν ν = 2 * L := Function.update_self _ _ _

theorem overlap_of_ne {i : Fin 4} (h : i ≠ ν) : overlap L ν i = 3 * L :=
  Function.update_of_ne h _ _

theorem overlap_le (i : Fin 4) : overlap L ν i ≤ cubeBox L i := by
  by_cases h : i = ν
  · rw [h, overlap_self]
    change 2 * L ≤ 3 * L
    omega
  · exact (overlap_of_ne h).le

theorem ahead_mem_of_overlap {a : Pt} {μ : Fin 4} (ha : a ∈ links (overlap L ν) μ) :
    ahead a ν L ∈ links (cubeBox L) μ := by
  obtain ⟨h1, h2⟩ := mem_links.mp ha
  have h3 := mem_sites.mp h1
  have key : ∀ i n, a i + n < overlap L ν i → ahead a ν L i + n < 3 * L := fun i n h ↦ by
    by_cases hi : i = ν
    · rw [hi, overlap_self] at h
      have e : ahead a ν L i = a ν + L := by
        rw [hi]
        exact Function.update_self _ _ _
      rw [e]
      omega
    · rw [overlap_of_ne hi] at h
      have e : ahead a ν L i = a i := Function.update_of_ne hi _ _
      rw [e]
      exact h
  exact mem_links.mpr ⟨mem_sites.mpr fun i ↦ key i 0 (h3 i), key μ 1 h2⟩

theorem mem_links_of_overlap {a : Pt} {μ : Fin 4} (ha : a ∈ links (overlap L ν) μ) :
    a ∈ links (cubeBox L) μ := by
  obtain ⟨h1, h2⟩ := mem_links.mp ha
  exact mem_links.mpr ⟨mem_sites.mpr fun i ↦ (mem_sites.mp h1 i).trans_le (overlap_le i),
    h2.trans_le (overlap_le μ)⟩

theorem midBlock_subset_overlap (L : ℕ) (ν : Fin 4) : midBlock L ⊆ sites (overlap L ν) :=
  fun a ha ↦ mem_sites.mpr fun i ↦ by
    have h := (mem_midBlock.mp ha i).2
    by_cases hi : i = ν
    · rw [hi] at h ⊢
      rw [overlap_self]
      exact h
    · rw [overlap_of_ne hi]
      omega

/-- The size of a difference on a box that is carried into another box. -/
theorem diffSize_le_of_map {k k' : Pt} {u v u' v' : LinkField} {f : Pt → Pt}
    (hf : Function.Injective f) (hk : ∀ μ, ∀ a ∈ links k' μ, f a ∈ links k μ)
    (hu : ∀ μ a, u' μ a = u μ (f a)) (hv : ∀ μ a, v' μ a = v μ (f a)) :
    diffSize k' u' v' ≤ diffSize k u v := by
  unfold diffSize
  refine sum_le_sum fun μ _ ↦ Real.sqrt_le_sqrt ?_
  have h1 : ∑ a ∈ links k' μ, ‖u' μ a - v' μ a‖ ^ 4 =
      ∑ b ∈ (links k' μ).image f, ‖u μ b - v μ b‖ ^ 4 := by
    rw [sum_image fun a _ b _ h ↦ hf h]
    exact sum_congr rfl fun a _ ↦ by rw [hu, hv]
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg (fun b hb ↦ ?_) fun b _ _ ↦ pow_nonneg (norm_nonneg _) 4
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  exact hk μ a ha

theorem diffSize_moved_le (u v : LinkField) :
    diffSize (overlap L ν) (moved L ν u) (moved L ν v) ≤ diffSize (cubeBox L) u v :=
  diffSize_le_of_map (ahead_injective ν L) (fun _ _ ha ↦ ahead_mem_of_overlap ha)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

theorem diffSize_overlap_le (u v : LinkField) :
    diffSize (overlap L ν) u v ≤ diffSize (cubeBox L) u v :=
  diffSize_le_of_map (f := id) Function.injective_id (fun _ _ ha ↦ mem_links_of_overlap ha)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

theorem size_eq_diffSize (k : Pt) (u : LinkField) :
    size k u = diffSize k u fun _ _ ↦ (1 : ℍ) := rfl

/-- The fourth powers of a difference over all links of a box. -/
theorem sum_four_le_diffSize (k : Pt) (u v : LinkField) :
    ∑ i ∈ allLinks k, ‖u i.1 i.2 - v i.1 i.2‖ ^ 4 ≤ √(diffSize k u v) ^ 4 := by
  have h1 : √(diffSize k u v) ^ 4 = diffSize k u v ^ 2 := by
    have h : √(diffSize k u v) ^ 4 = (√(diffSize k u v) ^ 2) ^ 2 := by ring
    rw [h, Real.sq_sqrt (diffSize_nonneg k u v)]
  rw [h1, sum_allLinks k fun i ↦ ‖u i.1 i.2 - v i.1 i.2‖ ^ 4]
  have h2 : ∀ μ, ∑ y ∈ links k μ, ‖u μ y - v μ y‖ ^ 4 =
      √(∑ y ∈ links k μ, ‖u μ y - v μ y‖ ^ 4) ^ 2 := fun μ ↦
    (Real.sq_sqrt (sum_nonneg fun y _ ↦ pow_nonneg (norm_nonneg _) 4)).symm
  refine (le_of_eq (sum_congr rfl fun μ _ ↦ h2 μ)).trans ?_
  exact sum_sq_le_sq_sum_of_nonneg fun μ _ ↦ Real.sqrt_nonneg _

/-- Two lines differ by at most the sum of the differences of their links. -/
theorem norm_boxLine_sub_le (hu : UnitLinks u₁) (hv : UnitLinks u₂) (ν : Fin 4) (a : Pt) (n : ℕ) :
    ‖boxLine u₁ ν a n - boxLine u₂ ν a n‖ ≤
      ∑ j ∈ range n, ‖u₁ ν (ahead a ν j) - u₂ ν (ahead a ν j)‖ := by
  induction n with
  | zero =>
    change ‖(1 : ℍ) - 1‖ ≤ _
    rw [sub_self, norm_zero, range_zero, sum_empty]
  | succ n ih =>
    have h : boxLine u₁ ν a (n + 1) - boxLine u₂ ν a (n + 1) =
        (boxLine u₁ ν a n - boxLine u₂ ν a n) * u₁ ν (ahead a ν n) +
          boxLine u₂ ν a n * (u₁ ν (ahead a ν n) - u₂ ν (ahead a ν n)) := by
      change boxLine u₁ ν a n * u₁ ν (ahead a ν n) - boxLine u₂ ν a n * u₂ ν (ahead a ν n) = _
      noncomm_ring
    rw [h, sum_range_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hu, norm_boxLine hv, mul_one, one_mul]
    exact add_le_add ih le_rfl

theorem boxLine_one (ν : Fin 4) (a : Pt) (n : ℕ) : boxLine (fun _ _ ↦ (1 : ℍ)) ν a n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change boxLine (fun _ _ ↦ (1 : ℍ)) ν a n * 1 = 1
    rw [mul_one, ih]

/-- **(3) `mean_lineGap_le`.** The lines of the block, in the mean, by the size of the difference
    of the two fields: the side of the block does not enter. -/
theorem mean_lineGap_le (hL : 0 < L) (u v : LinkField) (ν : Fin 4) :
    ((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ midBlock L, lineGap L u v ν a ≤ 5 * √(diffSize (cubeBox L) u v) := by
  have l4 : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos (by exact_mod_cast hL) 4
  have h1 := sum_sq_lineGap_le (u₁ := u) (u₂ := v) ν (sum_four_le_diffSize (cubeBox L) u v)
  have h2 := sq_sum_le_card_mul_sum_sq (s := midBlock L) (f := lineGap L u v ν)
  rw [card_midBlock] at h2
  obtain ⟨d, hd⟩ : ∃ d, d = √(diffSize (cubeBox L) u v) := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by
    rw [hd]
    exact Real.sqrt_nonneg _
  rw [← hd] at h1 ⊢
  rw [inv_mul_le_iff₀ l4]
  refine le_of_sq_le_sq ?_ (mul_nonneg l4.le (mul_nonneg (by norm_num) d0))
  refine (h2.trans (mul_le_mul_of_nonneg_left h1 l4.le)).trans ?_
  have h3 : (L : ℝ) ^ 4 * ((L : ℝ) ^ 4 * (18 * d ^ 2)) = 18 * ((L : ℝ) ^ 4 * d) ^ 2 := by ring
  have h5 : ((L : ℝ) ^ 4 * (5 * d)) ^ 2 = 25 * ((L : ℝ) ^ 4 * d) ^ 2 := by ring
  rw [h3, h5]
  linarith only [sq_nonneg ((L : ℝ) ^ 4 * d)]

/-- The last numbers of the transitions. -/
theorem transition_numbers {s m d d' D D' S j g w : ℝ} (s0 : 0 ≤ s) (d0 : 0 ≤ d)
    (d1 : 0 ≤ d') (hj : 1 ≤ j) (hd : d ^ 2 = D) (hd' : d' ^ 2 = D') (hS : 192 * j * S ≤ 1)
    (h1 : s ≤ 2 * (m + (5 * d + 5 * S * s)) + 96 * j * (d + d'))
    (h2 : m ^ 2 ≤ 1 / 128 * w + 2 * g) (h3 : w ≤ 36 * D + 2 * s ^ 2) :
    s ^ 2 ≤ 128 * g + 360000 * j ^ 2 * (D + D') ∧ w ≤ 256 * g + 730000 * j ^ 2 * (D + D') := by
  have S1 : S * s ≤ 1 / 192 * s := by
    refine mul_le_mul_of_nonneg_right ?_ s0
    by_contra h
    push Not at h
    have h4 : 0 ≤ (j - 1) * S := mul_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = j * (d + d') := ⟨_, rfl⟩
  have dX : d ≤ X := by
    rw [hX]
    nlinarith only [hj, d0, d1]
  have X0 : 0 ≤ X := d0.trans dX
  have h4 : s ≤ 4 * m + 212 * X := by
    have h5 : 96 * j * (d + d') = 96 * X := by
      rw [hX]
      ring
    rw [h5] at h1
    linarith
  have h5 : s ^ 2 ≤ 32 * m ^ 2 + 89888 * X ^ 2 := by
    refine (pow_le_pow_left₀ s0 h4 2).trans ?_
    linarith only [sq_nonneg (4 * m - 212 * X)]
  have h6 : X ^ 2 ≤ 2 * (j ^ 2 * (D + D')) := by
    rw [hX, ← hd, ← hd', mul_pow]
    have h7 : (d + d') ^ 2 ≤ 2 * (d ^ 2 + d' ^ 2) := add_sq_le
    linarith only [mul_le_mul_of_nonneg_left h7 (sq_nonneg j)]
  have D0 : 0 ≤ D := by
    rw [← hd]
    exact sq_nonneg d
  have D1 : 0 ≤ D' := by
    rw [← hd']
    exact sq_nonneg d'
  have h7 : D ≤ j ^ 2 * (D + D') := by
    have h8 : 1 ≤ j ^ 2 := one_le_pow₀ hj
    have h9 := mul_le_mul_of_nonneg_right h8 (add_nonneg D0 D1)
    linarith
  have h8 : s ^ 2 ≤ 128 * g + 359570 * (j ^ 2 * (D + D')) := by
    linarith only [h2, h3, h5, h6, h7]
  have h9 : 0 ≤ j ^ 2 * (D + D') := D0.trans h7
  constructor
  · linarith only [h8, h9]
  · linarith only [h3, h8, h7, h9]

/-- **(3) `transition_sq_le`.** THE TRANSITIONS OF TWO PAIRS between two neighbouring cubes: the
    largest difference over all they have in common, and the mean difference of the lines of the
    coarse link, by the gain of the two means and by the differences of the framed fields in the
    two cubes. The number `J + 1` of the scales enters by its square. -/
theorem transition_sq_le (hL : L = 2 ^ J) (hu₁ : UnitLinks u₁) (hu₂ : UnitLinks u₂)
    (hw₁ : UnitLinks w₁) (hω₁ : UnitFrame ω₁) (hω₂ : UnitFrame ω₂)
    (e₁ : ∀ μ a, ω₁ (up a μ) = star (u₁ μ (ahead a ν L)) * ω₁ a * w₁ μ a)
    (e₂ : ∀ μ a, ω₂ (up a μ) = star (u₂ μ (ahead a ν L)) * ω₂ a * w₂ μ a)
    (S₁ : √(size (cubeBox L) u₂) ≤ S) (S₂ : √(size (cubeBox L) w₁) ≤ S)
    (hS : 192 * (J + 1) * S ≤ 1) {X₁ X₂ : Pt → ℍ} (hX₁ : ∀ a, X₁ a = boxLine u₁ ν a L * ω₁ a)
    (hX₂ : ∀ a, X₂ a = boxLine u₂ ν a L * ω₂ a)
    (r₁ : 1 - ‖baseMean (midBlock L) X₁‖ ≤ 1 / 1024)
    (r₂ : 1 - ‖baseMean (midBlock L) X₂‖ ≤ 1 / 1024) :
    (∀ a ∈ sites (overlap L ν), ‖ω₁ a - ω₂ a‖ ^ 2 ≤
      128 * meanGain (baseMean (midBlock L) X₁) (baseMean (midBlock L) X₂) +
        360000 * ((J : ℝ) + 1) ^ 2 *
          (diffSize (cubeBox L) u₁ u₂ + diffSize (cubeBox L) w₁ w₂)) ∧
      wordDiff (midBlock L) X₁ X₂ ≤
        256 * meanGain (baseMean (midBlock L) X₁) (baseMean (midBlock L) X₂) +
          730000 * ((J : ℝ) + 1) ^ 2 *
            (diffSize (cubeBox L) u₁ u₂ + diffSize (cubeBox L) w₁ w₂) := by
  have hL0 : 0 < L := by
    rw [hL]
    exact Nat.two_pow_pos J
  have l4 : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos (by exact_mod_cast hL0) 4
  have hA : (midBlock L).Nonempty := card_pos.mp (by
    have h := card_midBlock L
    rw [← h] at l4
    exact_mod_cast l4)
  have hAk := midBlock_subset_overlap L ν
  obtain ⟨d, hd⟩ : ∃ d, d = √(diffSize (cubeBox L) u₁ u₂) := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d' = √(diffSize (cubeBox L) w₁ w₂) := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by
    rw [hd]
    exact Real.sqrt_nonneg _
  have d1 : 0 ≤ d' := by
    rw [hd']
    exact Real.sqrt_nonneg _
  have q0 : d ^ 2 = diffSize (cubeBox L) u₁ u₂ := by
    rw [hd]
    exact Real.sq_sqrt (diffSize_nonneg _ _ _)
  have q1 : d' ^ 2 = diffSize (cubeBox L) w₁ w₂ := by
    rw [hd']
    exact Real.sq_sqrt (diffSize_nonneg _ _ _)
  obtain ⟨z₀, hz₀, hmax⟩ := exists_max_image (sites (overlap L ν)) (fun a ↦ ‖ω₁ a - ω₂ a‖)
    (hA.mono hAk)
  obtain ⟨s, hs⟩ : ∃ s, s = ‖ω₁ z₀ - ω₂ z₀‖ := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by
    rw [hs]
    exact norm_nonneg _
  have hmax' : ∀ a ∈ sites (overlap L ν), ‖ω₁ a - ω₂ a‖ ≤ s := fun a ha ↦ by
    rw [hs]
    exact hmax a ha
  have J1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) J]
  have uX₁ : ∀ a, ‖X₁ a‖ = 1 := fun a ↦ by
    rw [hX₁, norm_mul, norm_boxLine hu₁, hω₁, one_mul]
  have uX₂ : ∀ a, ‖X₂ a‖ = 1 := fun a ↦ by
    rw [hX₂, norm_mul, norm_boxLine hu₂, hω₂, one_mul]
  -- the largest difference by the mean one
  have h1 := norm_transition_le (k := overlap L ν) (u := moved L ν u₁) (v := moved L ν u₂)
    (u' := w₁) (v' := w₂) (ω := ω₁) (ω' := ω₂) (S := S) J
    (fun i ↦ by
      by_cases hi : i = ν
      · rw [hi, overlap_self, hL]
        exact Dvd.intro_left 2 rfl
      · rw [overlap_of_ne hi, hL]
        exact Dvd.intro_left 3 rfl)
    (fun i ↦ by
      rw [← hL]
      exact overlap_le i)
    (fun μ a ↦ hu₂ μ _) hw₁ hω₁ hω₂ (fun μ a _ ↦ e₁ μ a) (fun μ a _ ↦ e₂ μ a)
    ((Real.sqrt_le_sqrt (diffSize_moved_le u₂ fun _ _ ↦ (1 : ℍ))).trans S₁)
    ((Real.sqrt_le_sqrt (diffSize_overlap_le w₁ fun _ _ ↦ (1 : ℍ))).trans S₂) hS hA hAk hz₀
  rw [← hs] at h1
  have h2 : √(diffSize (overlap L ν) (moved L ν u₁) (moved L ν u₂)) ≤ d := by
    rw [hd]
    exact Real.sqrt_le_sqrt (diffSize_moved_le u₁ u₂)
  have h3 : √(diffSize (overlap L ν) w₁ w₂) ≤ d' := by
    rw [hd']
    exact Real.sqrt_le_sqrt (diffSize_overlap_le w₁ w₂)
  -- the mean difference by the difference of the two means of the lines
  obtain ⟨R, hR⟩ : ∃ R : Pt → ℍ, ∀ a, R a = (boxLine u₁ ν a L - boxLine u₂ ν a L) * ω₁ a +
      (boxLine u₂ ν a L - 1) * (ω₁ a - ω₂ a) := ⟨_, fun _ ↦ rfl⟩
  have h5 : ∀ a, ω₁ a - ω₂ a = X₁ a - X₂ a - R a := fun a ↦ by
    rw [hX₁, hX₂, hR]
    noncomm_ring
  have h6 : (#(midBlock L) : ℝ)⁻¹ • ∑ a ∈ midBlock L, (ω₁ a - ω₂ a) =
      baseMean (midBlock L) X₁ - baseMean (midBlock L) X₂ -
        (#(midBlock L) : ℝ)⁻¹ • ∑ a ∈ midBlock L, R a := by
    unfold baseMean
    rw [sum_congr rfl fun a _ ↦ h5 a, sum_sub_distrib, sum_sub_distrib, smul_sub, smul_sub]
  have h7 : ∀ a ∈ midBlock L, ‖R a‖ ≤ lineGap L u₁ u₂ ν a +
      lineGap L u₂ (fun _ _ ↦ (1 : ℍ)) ν a * s := fun a ha ↦ by
    have h8 := norm_boxLine_sub_le hu₂ (u₂ := fun _ _ ↦ (1 : ℍ)) (fun _ _ ↦ norm_one) ν a L
    rw [boxLine_one] at h8
    have h9 : 0 ≤ lineGap L u₂ (fun _ _ ↦ (1 : ℍ)) ν a := sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [hR]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hω₁, mul_one]
    exact add_le_add (norm_boxLine_sub_le hu₁ hu₂ ν a L)
      (mul_le_mul h8 (hmax' a (hAk ha)) (norm_nonneg _) h9)
  have h8 : ‖(#(midBlock L) : ℝ)⁻¹ • ∑ a ∈ midBlock L, R a‖ ≤ 5 * d + 5 * S * s := by
    rw [card_midBlock, norm_smul, norm_inv, Real.norm_of_nonneg l4.le]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ h7) (inv_nonneg.mpr l4.le)).trans ?_
    rw [sum_add_distrib, ← sum_mul, mul_add, ← mul_assoc]
    have h9 := mean_lineGap_le hL0 u₁ u₂ ν
    have h10 := mean_lineGap_le hL0 u₂ (fun _ _ ↦ (1 : ℍ)) ν
    rw [← hd] at h9
    have h11 := h10.trans (mul_le_mul_of_nonneg_left S₁ (by norm_num : (0 : ℝ) ≤ 5))
    exact add_le_add h9 (mul_le_mul_of_nonneg_right h11 s0)
  obtain ⟨m, hm⟩ : ∃ m, m = ‖baseMean (midBlock L) X₁ - baseMean (midBlock L) X₂‖ := ⟨_, rfl⟩
  have h9 : ‖(#(midBlock L) : ℝ)⁻¹ • ∑ a ∈ midBlock L, (ω₁ a - ω₂ a)‖ ≤
      m + (5 * d + 5 * S * s) := by
    rw [h6, hm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h8)
  have h10 : s ≤ 2 * (m + (5 * d + 5 * S * s)) + 96 * ((J : ℝ) + 1) * (d + d') := by
    have h11 := mul_le_mul_of_nonneg_left (add_le_add h2 h3)
      (by linarith : (0 : ℝ) ≤ 96 * ((J : ℝ) + 1))
    linarith
  -- the difference of the two means
  have half : ∀ {X : Pt → ℍ}, 1 - ‖baseMean (midBlock L) X‖ ≤ 1 / 1024 →
      1 / 2 ≤ ‖baseMean (midBlock L) X‖ := fun h ↦ by linarith
  have h11 := sq_norm_diff_le hA uX₁ uX₂ (half r₁) (half r₂) r₁ r₂
  have h12 : m ^ 2 ≤ 1 / 128 * wordDiff (midBlock L) X₁ X₂ +
      2 * meanGain (baseMean (midBlock L) X₁) (baseMean (midBlock L) X₂) := by
    rw [hm, sq_norm_sub_eq]
    unfold wordDiff
    linarith only [h11]
  -- the lines themselves
  have h13 : wordDiff (midBlock L) X₁ X₂ ≤ 36 * diffSize (cubeBox L) u₁ u₂ + 2 * s ^ 2 := by
    have h14 := sum_sq_lineGap_le (u₁ := u₁) (u₂ := u₂) ν
      (sum_four_le_diffSize (cubeBox L) u₁ u₂)
    rw [← hd, q0] at h14
    have h15 : ∀ a ∈ midBlock L, ‖X₁ a - X₂ a‖ ^ 2 ≤ 2 * lineGap L u₁ u₂ ν a ^ 2 + 2 * s ^ 2 :=
      fun a ha ↦ by
        have h16 : X₁ a - X₂ a = (boxLine u₁ ν a L - boxLine u₂ ν a L) * ω₁ a +
            boxLine u₂ ν a L * (ω₁ a - ω₂ a) := by
          rw [hX₁, hX₂]
          noncomm_ring
        have h17 : ‖X₁ a - X₂ a‖ ≤ lineGap L u₁ u₂ ν a + s := by
          rw [h16]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, hω₁, norm_boxLine hu₂, mul_one, one_mul]
          exact add_le_add (norm_boxLine_sub_le hu₁ hu₂ ν a L) (hmax' a (hAk ha))
        refine (pow_le_pow_left₀ (norm_nonneg _) h17 2).trans ?_
        linarith only [sq_nonneg (lineGap L u₁ u₂ ν a - s)]
    unfold wordDiff
    rw [card_midBlock, inv_mul_le_iff₀ l4]
    refine (sum_le_sum h15).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_midBlock, ← mul_sum]
    linarith only [h14]
  obtain ⟨p1, p2⟩ := transition_numbers s0 d0 d1 J1 q0 q1 hS h10 h12 h13
  exact ⟨fun a ha ↦ (pow_le_pow_left₀ (norm_nonneg _) (hmax' a ha) 2).trans p1, p2⟩

end Transitions

/-! ## Section 4. Two framed fields on one cube -/

section TwoFramed

variable {ι : Type*} [Fintype ι] {k : Pt} {A : Finset Pt} {W₁ W₂ : ι → Pt → ℍ} {V : ι → ℍ}
  {u u₁ u₂ v₁ v₂ : LinkField} {χ χ₁ χ₂ : Pt → ℍ} {a₀ l n τ δ T : ℝ}

/-- The line of a turned field: the turns between the links cancel. -/
theorem boxLine_turn (hχ : UnitFrame χ) (u : LinkField) (ν : Fin 4) (a : Pt) (m : ℕ) :
    boxLine (turn χ u) ν a m = star (χ a) * boxLine u ν a m * χ (ahead a ν m) := by
  induction m with
  | zero =>
    change (1 : ℍ) = star (χ a) * 1 * χ (ahead a ν 0)
    rw [ahead_zero, mul_one, star_mul_of_unit (hχ a)]
  | succ m ih =>
    change boxLine (turn χ u) ν a m * (star (χ (ahead a ν m)) * u ν (ahead a ν m) *
      χ (up (ahead a ν m) ν)) = star (χ a) * (boxLine u ν a m * u ν (ahead a ν m)) *
        χ (ahead a ν (m + 1))
    rw [ih, up_ahead]
    calc star (χ a) * boxLine u ν a m * χ (ahead a ν m) *
          (star (χ (ahead a ν m)) * u ν (ahead a ν m) * χ (ahead a ν (m + 1))) =
        star (χ a) * boxLine u ν a m * (χ (ahead a ν m) * star (χ (ahead a ν m))) *
          u ν (ahead a ν m) * χ (ahead a ν (m + 1)) := by simp only [mul_assoc]
      _ = star (χ a) * (boxLine u ν a m * u ν (ahead a ν m)) * χ (ahead a ν (m + 1)) := by
        rw [mul_star_of_unit (hχ _), mul_one]
        simp only [mul_assoc]

/-- **(4) `gapDiff_turn_le`.** The gaps of two framed fields differ by those of the fields and by
    the differences of the frames times the energy of one of them. -/
theorem gapDiff_turn_le (hχ₁ : UnitFrame χ₁) (hχ₂ : UnitFrame χ₂)
    (hT : ∀ z ∈ sites k, ‖χ₁ z - χ₂ z‖ ≤ T) (u₁ u₂ : LinkField) :
    gapDiff k (turn χ₁ u₁) (turn χ₂ u₂) ≤ 2 * gapDiff k u₁ u₂ + 8 * T ^ 2 * energy k u₂ := by
  have key : ∀ a b, ∀ y ∈ plaqs k a b, ‖gap (turn χ₁ u₁) a b y - gap (turn χ₂ u₂) a b y‖ ^ 2 ≤
      2 * ‖gap u₁ a b y - gap u₂ a b y‖ ^ 2 + 8 * T ^ 2 * ‖gap u₂ a b y‖ ^ 2 := by
    intro a b y hy
    by_cases hab : a = b
    · have h0 : ∀ v : LinkField, gap v a b y = 0 := fun v ↦ by
        rw [hab]
        exact sub_self _
      rw [h0, h0, h0, h0, sub_zero, norm_zero]
      norm_num
    · obtain ⟨m1, m2, _, _⟩ := links_of_plaq hab hy
      have t1 := hT y (mem_links.mp m1).1
      have t2 := hT _ (up_mem_sites m2)
      have T0 : 0 ≤ T := (norm_nonneg _).trans t1
      rw [gap_turn hχ₁, gap_turn hχ₂]
      obtain ⟨g₁, hg₁⟩ : ∃ g, g = gap u₁ a b y := ⟨_, rfl⟩
      obtain ⟨g₂, hg₂⟩ : ∃ g, g = gap u₂ a b y := ⟨_, rfl⟩
      rw [← hg₁, ← hg₂]
      have h1 : star (χ₁ y) * g₁ * χ₁ (up (up y a) b) - star (χ₂ y) * g₂ * χ₂ (up (up y a) b) =
          star (χ₁ y) * (g₁ - g₂) * χ₁ (up (up y a) b) +
            star (χ₁ y - χ₂ y) * g₂ * χ₁ (up (up y a) b) +
              star (χ₂ y) * g₂ * (χ₁ (up (up y a) b) - χ₂ (up (up y a) b)) := by
        rw [star_sub]
        noncomm_ring
      have h2 : ‖star (χ₁ y) * g₁ * χ₁ (up (up y a) b) -
          star (χ₂ y) * g₂ * χ₂ (up (up y a) b)‖ ≤ ‖g₁ - g₂‖ + 2 * T * ‖g₂‖ := by
        rw [h1]
        refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star,
          norm_star, hχ₁, hχ₁, hχ₂, one_mul, one_mul, mul_one, mul_one]
        have h3 := mul_le_mul_of_nonneg_right t1 (norm_nonneg g₂)
        have h5 := mul_le_mul_of_nonneg_left t2 (norm_nonneg g₂)
        linarith only [h3, h5]
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      linarith only [sq_nonneg (‖g₁ - g₂‖ - 2 * T * ‖g₂‖)]
  unfold gapDiff energy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun y hy ↦ key a b y hy

/-- **(4) `diffSize_pair_le`.** THE DIFFERENCE OF TWO FRAMED FIELDS ON ONE CUBE whose frames cannot
    be lowered by more than `δ`: it is paid by the differences of the gaps and by what the noises
    of the coarse links at this site gain. -/
theorem diffSize_pair_le (hn : 0 < n) (hk : ∀ μ, n ≤ k μ) (hk' : ∀ μ, (k μ : ℝ) ≤ 2 * n)
    (hl : 0 < l) (hA : (#A : ℝ) = l ^ 4)
    (hbox : (#(sites k) : ℝ) ≤ 81 * l ^ 4) (hAk : A ⊆ sites k) (a0 : 0 ≤ a₀) (d0 : 0 ≤ δ)
    (hW₁ : ∀ j b, ‖W₁ j b‖ = 1) (hW₂ : ∀ j b, ‖W₂ j b‖ = 1) (hV : ∀ j, ‖V j‖ ≤ 1)
    (hM₁ : ∀ j, 1 / 2 ≤ ‖baseMean A (W₁ j)‖) (hM₂ : ∀ j, 1 / 2 ≤ ‖baseMean A (W₂ j)‖)
    (hτ : ∀ j, noise (baseMean A (W₁ j)) (V j) ≤ τ) (hm : (Fintype.card ι : ℝ) ≤ 8)
    (l1 : 1 ≤ l) (hv₁ : UnitLinks v₁) (hv₂ : UnitLinks v₂)
    (hs : size k v₁ + size k v₂ ≤ 1 / 2560)
    (h₁ : ∀ χ, UnitFrame χ → frameCost k A (a₀ * l ^ 2) W₁ V v₁ (fun _ ↦ 1) ≤
      frameCost k A (a₀ * l ^ 2) W₁ V v₁ χ + δ)
    (h₂ : ∀ χ, UnitFrame χ → frameCost k A (a₀ * l ^ 2) W₂ V v₂ (fun _ ↦ 1) ≤
      frameCost k A (a₀ * l ^ 2) W₂ V v₂ χ + δ) :
    diffSize k v₁ v₂ ≤ 320 * gapDiff k v₁ v₂ +
      3840 * a₀ ^ 2 * ∑ j, (4 * τ * wordDiff A (W₁ j) (W₂ j) +
        8 * meanGain (baseMean A (W₁ j)) (baseMean A (W₂ j))) +
          7464960 * (1 + a₀) * l ^ 4 * δ := by
  have h3 := diffSize_le hn hk hk' hv₁ hv₂ hs
  have h4 := sum_sq_hub_sub_le hl hA hbox hAk a0 d0 hW₁ hW₂ hV hM₁ hM₂ hτ hm l1 hv₁ hv₂ h₁ h₂
  linarith only [h3, h4]

end TwoFramed

end

end Aperanton.TheDifferenceOfTwoFramedFieldsAndTheirTransitionsIsPaidByTheGainsOfAnExchange4D
