/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
/-!
# Two pairs that cannot save in a window exchange parts, and the walls cost little

Namespace `Aperanton.TwoPairsThatCannotSaveInAWindowExchangePartsAndTheWallsCostLittle4D`.

## What it binds

One block step of the side `L` in SU(2) with frames on a torus of four dimensions, and two pairs
`(U₁, r₁)`, `(U₂, r₂)` of a fine field and frames over one coarse field `V`. `Win i j` is the set of
the places `c` with `i ≤ c μ ≤ j` along every axis, read from a coarse site `y₀`;
`CannotSave α₁ α₂ L y₀ m δ U r V` says that no change of the links and frames inside the window of
`m` coarse sites a side lowers its energy by more than `δ`. `far a b` is the number of steps from
the place `a` to `b`, and `decay κ L = 1 - κ / (32 L)`. The parts that are exchanged fall by this
factor for each fine step away from a centre: `finePart` for the links from a fine site,
`coarsePart` for the frames of a coarse site; at the centre they are one half, and outside the
window zero.

## What it proves

1. `siteEnergy_le_add`: A SMALL CHANGE COSTS LITTLE. If the links near a coarse site and the frames
   of the site and of its next neighbours change by at most `x`, the energy there grows by at most
   `(256 + 24 α₁ + 5184 α₂) L ^ 4 x`.
2. `slow_of_win`: THE PARTS ARE SLOW. In the cube of every coarse site of the inner window all parts
   differ from the part `f` of the site by at most `κ f (1 - f)`, and by at most `κ / L` times
   `f (1 - f)` from one fine site to the next.
3. `exchange_in_window`: THE EXCHANGE IN A WINDOW. Two pairs that cannot save more than `δ` exchange
   the parts around a centre at a distance `R` from the wall. If at every coarse site of the inner
   window the energies of the two new pairs fall below those of the old ones by `G - E`, then the
   sum of `G` is at most the sum of `E` plus `2 δ` plus
   `2 m ^ 4 (256 + 24 α₁ + 5184 α₂) L ^ 4 4 decay ^ (L R)`.

## The proof

The two new pairs agree with the old ones outside the window, so neither pair of old and new can
save more than `δ`; the two bounds are added. Near the wall the parts are at most
`decay ^ (L R) / 2`, so there the first item bounds the change of the energy. Inside, the hypothesis
on `G` and `E` is used.

## The row

`SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D` has the exchange at
one coarse site with any slow parts. This module has the parts of a window, their slowness, and the
sum over the window with its walls.

## The constants at the values the hypotheses force

`κ ≤ 1 / 2`. AGAINST THE QUANTITY IT STANDS BESIDE: the wall costs `m ^ 4 L ^ 4 exp (- κ R / 32)` up
to a number, and one coarse site of energy one would cost one; so a distance `R` of the order of
`log (m L) / κ` makes the wall smaller than any site.

## The controls

Equal pairs: nothing is exchanged, `G = E` is allowed and both sums are equal. The forged claim
leaves `2 δ` out of 3: two pairs far from the least one refute it, since a part of one swapped into
the other lowers the sum of their energies.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`norm_part_sub_le`; `norm_swapped_sub_le`; `sq_norm_le_add`; `norm_mul_sub_mul_le`; `noise_le_add`;
`boxSum_le_add`; `blockPlaq_le_add`; `norm_stepMean_sub_le`; `cornerEnergy_le_add`;
`siteEnergy_le_add`; `far`; `far_le_add`; `far_comm`; `far_le`; `le_far`; `far_up`;
`abs_pow_sub_le`; `decay`; `decay_facts`; `placePart`; `placePart_of_mem`; `placePart_bounds`;
`abs_placePart_sub_le`; `abs_placePart_step_le`; `le_two_mul_weight`; `placePart_small`;
`mul_pred_add`; `block_val_add`; `window_place`; `finePart`; `coarsePart`; `finePart_place`;
`coarsePart_pt`; `coarsePart_shift`; `mem_support`; `mem_support_coarse`; `slow_of_win`;
`of_placePart_ne`; `window_numbers`; `finePart_outside`; `coarsePart_outside`; `sum_le_swapped`;
`far_of_wall`; `rim_parts`; `norm_swapped_sub_le_eight`; `rim_energy_le`; `card_win_one`;
`exchange_in_window`.

## The domain of the statements

Every torus with `Nf = L Nc`, windows of `m` coarse sites a side with `m + 4 ≤ Nc`, every side `L`,
every coarse field, every two pairs that cannot save more than `δ` in the window.
-/

set_option autoImplicit false

namespace Aperanton.TwoPairsThatCannotSaveInAWindowExchangePartsAndTheWallsCostLittle4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  shift_pt rel rel_pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf
  NearBlock cubeLinks blockWeight)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave)
open Aperanton.LinkFieldsOnABox4D (Pt sites links up mem_sites mem_links up_mem_sites up_self
  up_of_ne)
open Aperanton.LeastFramesOnABox4D (LinkField UnitLinks UnitFrame turn energy gap
  unitLinks_turn)
open Aperanton.LeastFramesOnABox4D renaming linkSum → boxSum
open Aperanton.TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D (part chord
  norm_chord_le one_sub_norm_chord_le norm_unit_sub weight_nonneg)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D (Within prev
  norm_boxLine)
open Aperanton.TheDifferenceOfTwoFramedFieldsAndTheirTransitionsIsPaidByTheGainsOfAnExchange4D
  (norm_boxLine_sub_le meanGain)
open Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D

/-! ## Section 1. A small change of a pair near one coarse site -/

section Small

variable {η x : ℝ}

/-- A point with a small part of another one swapped in stays near. -/
theorem norm_part_sub_le {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 4) :
    ‖part η p q - p‖ ≤ 4 * η := by
  have h2 : ‖chord η p q - p‖ ≤ 2 * η := by
    have h3 : chord η p q - p = -(η • (p - q)) := by
      unfold chord
      abel
    have h5 : ‖p - q‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hp, hq]; norm_num)
    rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg h0, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left h5 h0
  have h3 : 1 - ‖chord η p q‖ ≤ 2 * η := by
    have h5 := norm_sub_norm_le p (chord η p q)
    rw [hp, norm_sub_rev] at h5
    exact h5.trans h2
  have h5 : 0 < ‖chord η p q‖ := by linarith
  have h6 : ‖part η p q - chord η p q‖ = 1 - ‖chord η p q‖ :=
    norm_unit_sub h5 (norm_chord_le hp hq h0 (by linarith))
  have h7 : part η p q - p = part η p q - chord η p q + (chord η p q - p) := by abel
  rw [h7]
  exact (norm_add_le _ _).trans (by linarith)

theorem norm_swapped_sub_le (g₁ g₂ : SU2Group) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 4) :
    ‖quat (swapped η g₁ g₂) - quat g₁‖ ≤ 4 * η := by
  unfold swapped
  split_ifs with h
  · rw [h.choose_spec]
    exact norm_part_sub_le (norm_quat _) (norm_quat _) h0 h1
  · rw [sub_self, norm_zero]
    linarith

/-- The square of a length after a small change of a short vector. -/
theorem sq_norm_le_add {p q : ℍ} (hp : ‖p‖ ≤ 2) (hq : ‖q‖ ≤ 2) (h : ‖q - p‖ ≤ x) :
    ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 + 4 * x := by
  have h1 := (norm_sub_norm_le q p).trans h
  have h2 : 0 ≤ ‖q‖ + ‖p‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have h3 : 0 ≤ x := (norm_nonneg _).trans h
  nlinarith only [mul_le_mul_of_nonneg_left h1 h2, mul_nonneg h3 (sub_nonneg.mpr hp),
    mul_nonneg h3 (sub_nonneg.mpr hq)]

theorem norm_mul_sub_mul_le {a a' b b' : ℍ} {s t : ℝ} (ha' : ‖a'‖ = 1) (hb : ‖b‖ = 1)
    (h : ‖a' - a‖ ≤ s) (h' : ‖b' - b‖ ≤ t) : ‖a' * b' - a * b‖ ≤ s + t := by
  have h1 : a' * b' - a * b = (a' - a) * b + a' * (b' - b) := by noncomm_ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, ha', hb, mul_one, one_mul]
  exact add_le_add h h'

theorem noise_le_add {M M' q : ℍ} (hq : ‖q‖ = 1) (h : ‖M' - M‖ ≤ x) :
    noise M' q ≤ noise M q + 2 * x := by
  have h1 := (norm_sub_norm_le M' M).trans h
  have h2 : -inner ℝ M' q + inner ℝ M q ≤ x := by
    have h3 : -inner ℝ M' q + inner ℝ M q = inner ℝ (M - M') q := by
      rw [inner_sub_left]
      ring
    rw [h3]
    refine (real_inner_le_norm _ _).trans ?_
    rw [hq, mul_one, norm_sub_rev]
    exact h
  unfold noise
  linarith

/-- The links of a box of two turned fields that are near one another. -/
theorem boxSum_le_add {k : Pt} {v v' : LinkField} (hv : UnitLinks v) (hv' : UnitLinks v')
    (h : ∀ μ, ∀ a ∈ links k μ, ‖v' μ a - v μ a‖ ≤ x) :
    boxSum k v' ≤ boxSum k v + 4 * x * #(allLinks k) := by
  have h1 : ∀ μ, ∀ a ∈ links k μ, ‖v' μ a - 1‖ ^ 2 ≤ ‖v μ a - 1‖ ^ 2 + 4 * x := fun μ a ha ↦
    sq_norm_le_add ((norm_sub_le _ _).trans (by rw [hv, norm_one]; norm_num))
      ((norm_sub_le _ _).trans (by rw [hv', norm_one]; norm_num))
      (by rw [sub_sub_sub_cancel_right]; exact h μ a ha)
  have h2 := sum_le_sum fun μ (_ : μ ∈ (univ : Finset (Fin 4))) ↦ sum_le_sum (h1 μ)
  have h3 : ∑ μ, ∑ a ∈ links k μ, (‖v μ a - 1‖ ^ 2 + 4 * x) =
      boxSum k v + 4 * x * #(allLinks k) := by
    have h5 := sum_allLinks k fun _ ↦ (4 * x : ℝ)
    rw [sum_const, nsmul_eq_mul, mul_comm] at h5
    rw [h5]
    unfold boxSum
    rw [← sum_add_distrib]
    exact sum_congr rfl fun μ _ ↦ sum_add_distrib
  exact h2.trans (le_of_eq h3)

end Small

section Change

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ} {α₁ α₂ x : ℝ}
  {U U' : Link4D Nf → SU2Group} {r r' : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group} {y : Site4D Nc}

/-- The plaquettes of a block after a small change of the field. -/
theorem blockPlaq_le_add (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hU : ∀ z μ, NearBlock L y z → ‖quat (U' (z, μ)) - quat (U (z, μ))‖ ≤ x) :
    blockPlaq L U' y ≤ blockPlaq L U y + 256 * (L : ℝ) ^ 4 * x := by
  have near : ∀ μ, ∀ a ∈ sites (cubeBox L), ‖boxField L y U' μ a - boxField L y U μ a‖ ≤ x :=
    fun μ a ha ↦ hU _ μ (near_place hL hNf y ha)
  have u := unitLinks_boxField L y U
  have u' := unitLinks_boxField L y U'
  have two : ∀ {v : LinkField}, UnitLinks v → ∀ a b p, ‖gap v a b p‖ ≤ 2 := fun {v} hv a b p ↦ by
    unfold gap
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, hv, hv, hv, hv]
    norm_num
  have h1 : ∀ p ∈ midBlock L, ∀ a b, ‖gap (boxField L y U') a b p‖ ^ 2 ≤
      ‖gap (boxField L y U) a b p‖ ^ 2 + 16 * x := fun p hp a b ↦ by
    have hs := mid_mem_sites hp
    have hu : ∀ i, up p i ∈ sites (cubeBox L) := fun i ↦ mem_sites.mpr fun μ ↦ by
      have h2 := (mem_midBlock.mp hp μ).2
      change up p i μ < 3 * L
      by_cases hμ : μ = i
      · rw [hμ, up_self]
        rw [hμ] at h2
        omega
      · rw [up_of_ne _ hμ]
        omega
    have h3 : ‖gap (boxField L y U') a b p - gap (boxField L y U) a b p‖ ≤ 4 * x := by
      have h5 := norm_mul_sub_mul_le (u' a p) (u b (up p a)) (near a p hs) (near b _ (hu a))
      have h6 := norm_mul_sub_mul_le (u' b p) (u a (up p b)) (near b p hs) (near a _ (hu b))
      have h7 : gap (boxField L y U') a b p - gap (boxField L y U) a b p =
          (boxField L y U' a p * boxField L y U' b (up p a) -
            boxField L y U a p * boxField L y U b (up p a)) -
          (boxField L y U' b p * boxField L y U' a (up p b) -
            boxField L y U b p * boxField L y U a (up p b)) := by
        unfold gap
        abel
      rw [h7]
      exact (norm_sub_le _ _).trans (by linarith)
    have h5 := sq_norm_le_add (two u a b p) (two u' a b p) h3
    linarith
  rw [blockPlaq_box hL hNf h4, blockPlaq_box hL hNf h4]
  refine (sum_le_sum fun p hp ↦ sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ h1 p hp a b).trans
    (le_of_eq ?_)
  have h2 : ∀ p : Pt, ∑ a, ∑ b, (‖gap (boxField L y U) a b p‖ ^ 2 + 16 * x) =
      ∑ a, ∑ b, ‖gap (boxField L y U) a b p‖ ^ 2 + 256 * x := fun p ↦ by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  rw [sum_congr rfl fun p _ ↦ h2 p, sum_add_distrib, sum_const, nsmul_eq_mul, card_midBlock]
  ring

/-- The mean of a coarse link after a small change of the field and of the frames. -/
theorem norm_stepMean_sub_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hU : ∀ z μ, NearBlock L y z → ‖quat (U' (z, μ)) - quat (U (z, μ))‖ ≤ x)
    (hr : ∀ z, NearBlock L y z → ‖quat (r' (y, z)) - quat (r (y, z))‖ ≤ x) {ν : Fin 4}
    (hr' : ∀ z, NearBlock L y z →
      ‖quat (r' (shiftSite4D y ν, z)) - quat (r (shiftSite4D y ν, z))‖ ≤ x) :
    ‖stepMean L (blockWeight L) U' r' (y, ν) - stepMean L (blockWeight L) U r (y, ν)‖ ≤
      ((L : ℝ) + 2) * x := by
  have u := unitLinks_boxField L y U
  have u' := unitLinks_boxField L y U'
  rw [stepMean_box hL hNf h4, stepMean_box hL hNf h4]
  unfold boxMean
  rw [← smul_sub, ← sum_sub_distrib]
  refine norm_mean_le hL (G := fun _ ↦ ((L : ℝ) + 2) * x) (fun a ha ↦ ?_) (le_of_eq (by
    rw [sum_const, nsmul_eq_mul, card_midBlock]))
  have hs := mid_mem_sites ha
  have ho : ahead a ν L ∈ sites (cubeBox L) := mem_sites.mpr fun μ ↦ by
    have h2 := (mem_midBlock.mp ha μ).2
    change ahead a ν L μ < 3 * L
    by_cases hμ : μ = ν
    · have e : ahead a ν L μ = a ν + L := by
        rw [hμ]
        exact Function.update_self _ _ _
      rw [hμ] at h2
      rw [e]
      omega
    · have e : ahead a ν L μ = a μ := Function.update_of_ne hμ _ _
      rw [e]
      omega
  have h1 : ‖boxLine (boxField L y U') ν a L - boxLine (boxField L y U) ν a L‖ ≤ L * x := by
    refine (norm_boxLine_sub_le u' u ν a L).trans ?_
    have h2 := sum_le_sum fun j (hj : j ∈ range L) ↦
      hU (pt (cubeBase L y) (ahead a ν j)) ν (near_place hL hNf y (mem_links.mp
        (ahead_mem_links (μ := ν) ha (Nat.succ_le_of_lt (mem_range.mp hj)))).1)
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    exact h2
  have h2 : ‖star (boxFrame L y r' y a) - star (boxFrame L y r y a)‖ ≤ x := by
    rw [← star_sub, norm_star]
    exact hr _ (near_place hL hNf y hs)
  have n1 : ‖star (boxFrame L y r' y a)‖ = 1 :=
    (norm_star _).trans (unitFrame_boxFrame L y r' y a)
  have h3 := norm_mul_sub_mul_le n1 (norm_boxLine u ν a L) h2 h1
  have n2 : ‖star (boxFrame L y r' y a) * boxLine (boxField L y U') ν a L‖ = 1 := by
    rw [norm_mul, n1, norm_boxLine u', one_mul]
  have h5 := norm_mul_sub_mul_le n2 (unitFrame_boxFrame L y r (shiftSite4D y ν) (ahead a ν L)) h3
    (hr' _ (near_place hL hNf y ho))
  refine h5.trans (le_of_eq ?_)
  ring

/-- The energy of the frames of a coarse site after a small change of the field and of these
    frames. -/
theorem cornerEnergy_le_add (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {s : ℝ} (hU : ∀ z μ, NearBlock L y z → ‖quat (U' (z, μ)) - quat (U (z, μ))‖ ≤ x)
    (hr : ∀ z, NearBlock L y z → ‖quat (r' (y, z)) - quat (r (y, z))‖ ≤ s) :
    cornerEnergy (cubeLinks L) U' r' y ≤ cornerEnergy (cubeLinks L) U r y +
      1296 * (L : ℝ) ^ 4 * (x + 2 * s) := by
  have x0 : 0 ≤ x + 2 * s := by
    have h1 := (norm_nonneg _).trans (hU _ 0 (near_place hL hNf y (a := fun _ ↦ 0)
      (mem_sites.mpr fun _ ↦ by change 0 < 3 * L; omega)))
    have h2 := (norm_nonneg _).trans (hr _ (near_place hL hNf y (a := fun _ ↦ 0)
      (mem_sites.mpr fun _ ↦ by change 0 < 3 * L; omega)))
    linarith
  rw [cornerEnergy_box hL hNf h4, cornerEnergy_box hL hNf h4]
  have h1 := boxSum_le_add (k := cubeBox L) (x := x + 2 * s)
    (unitLinks_turn (unitLinks_boxField L y U) (unitFrame_boxFrame L y r y))
    (unitLinks_turn (unitLinks_boxField L y U') (unitFrame_boxFrame L y r' y)) fun μ a ha ↦ by
      have hs := (mem_links.mp ha).1
      have h2 : ‖star (boxFrame L y r' y a) - star (boxFrame L y r y a)‖ ≤ s := by
        rw [← star_sub, norm_star]
        exact hr _ (near_place hL hNf y hs)
      have n1 : ‖star (boxFrame L y r' y a)‖ = 1 :=
        (norm_star _).trans (unitFrame_boxFrame L y r' y a)
      have h3 := norm_mul_sub_mul_le n1 (unitLinks_boxField L y U μ a) h2
        (hU _ μ (near_place hL hNf y hs))
      have n2 : ‖star (boxFrame L y r' y a) * boxField L y U' μ a‖ = 1 := by
        rw [norm_mul, n1, unitLinks_boxField L y U' μ a, one_mul]
      have h5 := norm_mul_sub_mul_le n2 (unitFrame_boxFrame L y r y (up a μ)) h3
        (hr _ (near_place hL hNf y (up_mem_sites ha)))
      refine h5.trans (le_of_eq ?_)
      ring
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_left (card_allLinks_le L)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) x0)
  linarith

/-- **(1) `siteEnergy_le_add`.** A SMALL CHANGE OF A PAIR near a coarse site raises its energy there
    by at most a number times `L ^ 4` and the size of the change. -/
theorem siteEnergy_le_add (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ)
    (hU : ∀ z μ, NearBlock L y z → ‖quat (U' (z, μ)) - quat (U (z, μ))‖ ≤ x)
    (hr : ∀ z, NearBlock L y z → ‖quat (r' (y, z)) - quat (r (y, z))‖ ≤ x)
    (hr' : ∀ ν z, NearBlock L y z →
      ‖quat (r' (shiftSite4D y ν, z)) - quat (r (shiftSite4D y ν, z))‖ ≤ x) :
    siteEnergy α₁ α₂ L U' r' V y ≤ siteEnergy α₁ α₂ L U r V y +
      (256 + 24 * α₁ + 5184 * α₂) * ((L : ℝ) ^ 4 * x) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL1
  have x0 : 0 ≤ x := (norm_nonneg _).trans (hr _ (near_place hL hNf y (a := fun _ ↦ 0)
    (mem_sites.mpr fun _ ↦ by change 0 < 3 * L; omega)))
  have l4 : (L : ℝ) ≤ (L : ℝ) ^ 4 := le_self_pow₀ hL1 (by norm_num)
  have l2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have h3 := blockPlaq_le_add hL hNf h4 hU
  -- the noises
  have h5 : siteNoise L U' r' V y ≤ siteNoise L U r V y + 24 * ((L : ℝ) ^ 4 * x) := by
    have h6 : ∀ ν, noise (stepMean L (blockWeight L) U' r' (y, ν)) (quat (V (y, ν))) ≤
        noise (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν))) +
          6 * ((L : ℝ) ^ 4 * x) := fun ν ↦ by
      have h7 := noise_le_add (norm_quat (V (y, ν)))
        (norm_stepMean_sub_le hL hNf h4 hU hr (hr' ν))
      have h8 : (L : ℝ) + 2 ≤ 3 * (L : ℝ) ^ 4 := by linarith
      have h9 := mul_le_mul_of_nonneg_right h8 x0
      linarith
    refine (sum_le_sum fun ν _ ↦ h6 ν).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold siteNoise
    push_cast
    ring
  -- the frames
  have h6 := cornerEnergy_le_add (s := x) hL hNf h4 hU hr
  have h7 : leastCorner L U y ≤ leastCorner L U' y + 1296 * (L : ℝ) ^ 4 * x := by
    unfold leastCorner
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun r₀ ↦ ?_
    rw [sub_le_iff_le_add]
    refine (leastCorner_le L U r₀ y).trans ?_
    have h8 := cornerEnergy_le_add (U := U') (U' := U) (r := r₀) (r' := r₀) (x := x) (s := 0) hL
      hNf h4 (fun z μ hz ↦ by rw [norm_sub_rev]; exact hU z μ hz) fun z _ ↦ by
        rw [sub_self, norm_zero]
    rw [mul_zero, add_zero] at h8
    exact h8
  have h8 : frameExcess L U' r' y / (L : ℝ) ^ 2 ≤ frameExcess L U r y / (L : ℝ) ^ 2 +
      5184 * ((L : ℝ) ^ 4 * x) := by
    have p2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos hL' 2
    have h9 : frameExcess L U' r' y ≤ frameExcess L U r y + 5184 * (L : ℝ) ^ 4 * x := by
      unfold frameExcess
      linarith
    have h10 : 5184 * (L : ℝ) ^ 4 * x = 5184 * ((L : ℝ) ^ 2 * x) * (L : ℝ) ^ 2 := by ring
    rw [h10] at h9
    have h11 := div_le_div_of_nonneg_right h9 p2.le
    rw [add_div, mul_div_assoc, div_self p2.ne', mul_one] at h11
    have h12 := mul_le_mul_of_nonneg_right l2 x0
    linarith
  have h9 := mul_le_mul_of_nonneg_left h5 h₁
  have h10 := mul_le_mul_of_nonneg_left h8 h₂
  unfold siteEnergy
  linarith

end Change

/-! ## Section 2. The parts that are swapped -/

section Parts

/-- **(2) `far`.** The distance of two places, summed over the axes. -/
def far (a b : Pt) : ℕ := ∑ i, ((a i - b i) + (b i - a i))

theorem far_le_add (a b c : Pt) : far a c ≤ far a b + far b c := by
  unfold far
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ by omega

theorem far_comm (a b : Pt) : far a b = far b a :=
  sum_congr rfl fun _ _ ↦ Nat.add_comm _ _

theorem far_le {a b : Pt} {n : ℕ} (h : ∀ i, a i ≤ b i + n ∧ b i ≤ a i + n) : far a b ≤ 4 * n := by
  have h1 : far a b ≤ ∑ _i : Fin 4, n := sum_le_sum fun i _ ↦ by
    have h2 := h i
    omega
  rwa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1

theorem le_far (a b : Pt) (i : Fin 4) : (a i - b i) + (b i - a i) ≤ far a b :=
  single_le_sum (f := fun i ↦ (a i - b i) + (b i - a i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

theorem far_up (a : Pt) (μ : Fin 4) : far (up a μ) a ≤ 1 := by
  have h : ∀ i, (up a μ i - a i) + (a i - up a μ i) = if i = μ then 1 else 0 := fun i ↦ by
    by_cases hi : i = μ
    · rw [hi, up_self, ite_eq_left rfl]
      omega
    · rw [up_of_ne _ hi]
      simp only [hi, ↓reduceIte]
      omega
  unfold far
  rw [sum_congr rfl fun i _ ↦ h i, sum_ite_eq' univ μ fun _ ↦ 1]
  simp only [mem_univ, ↓reduceIte, le_refl]

/-- Powers of a number just below one: the exponents may move by a few steps. -/
theorem abs_pow_sub_le {q ε : ℝ} {d d' n : ℕ} (q0 : 0 < q) (q1 : q ≤ 1) (h : 1 - ε ≤ q ^ n)
    (hε : ε ≤ 1 / 2) (h₁ : d ≤ d' + n) (h₂ : d' ≤ d + n) : |q ^ d' - q ^ d| ≤ 2 * ε * q ^ d := by
  have p1 : 0 < q ^ d := pow_pos q0 d
  have p2 : 0 < q ^ d' := pow_pos q0 d'
  have p3 : q ^ n ≤ 1 := pow_le_one₀ q0.le q1
  have h3 : q ^ d * q ^ n ≤ q ^ d' := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one q0.le q1 h₂
  have h4 : q ^ d' * q ^ n ≤ q ^ d := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one q0.le q1 h₁
  have h5 := mul_le_mul_of_nonneg_left h p1.le
  have h6 := mul_le_mul_of_nonneg_left h p2.le
  have ε0 : 0 ≤ ε := by linarith
  have h7 := mul_le_mul_of_nonneg_left hε p2.le
  have h8 : q ^ d' ≤ 2 * q ^ d := by linarith
  have h9 := mul_le_mul_of_nonneg_left h8 ε0
  have h10 := mul_nonneg ε0 p1.le
  rw [abs_le]
  constructor <;> linarith

/-- The number of one step: `1 - κ / (32 L)`. -/
def decay (κ : ℝ) (L : ℕ) : ℝ := 1 - κ / (32 * L)

theorem decay_facts {κ : ℝ} {L : ℕ} (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) :
    0 < decay κ L ∧ decay κ L ≤ 1 ∧ 1 - κ / 4 ≤ decay κ L ^ (8 * L) ∧
      1 - κ / (32 * L) ≤ decay κ L ^ 1 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have x0 : 0 < κ / (32 * L) := div_pos k0 (by linarith)
  have x1 : κ / (32 * L) ≤ 1 / 32 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  unfold decay
  refine ⟨by linarith, by linarith, ?_, by rw [pow_one]⟩
  have h := one_add_mul_le_pow (a := -(κ / (32 * L))) (by linarith) (8 * L)
  have e : 1 + ((8 * L : ℕ) : ℝ) * -(κ / (32 * L)) = 1 - κ / 4 := by
    have h1 : (L : ℝ) ≠ 0 := by linarith
    have h2 : ((8 * L : ℕ) : ℝ) * (κ / (32 * L)) = κ / 4 * (L / L) := by
      push_cast
      ring
    rw [mul_neg, h2, div_self h1, mul_one]
    ring
  rw [e, ← sub_eq_add_neg] at h
  exact h

/-- **(2) `placePart`.** The part that is swapped at a fine place: half of the power of the decay at
    the distance from `b₀`, inside the blocks of the window; zero outside. -/
def placePart (κ : ℝ) (L m : ℕ) (b₀ a : Pt) : ℝ :=
  if ∀ μ, 4 * L ≤ a μ ∧ a μ < (m - 3) * L then 1 / 2 * decay κ L ^ far a b₀ else 0

variable {κ : ℝ} {L m : ℕ} {b₀ a a' : Pt}

theorem placePart_of_mem (h : ∀ μ, 4 * L ≤ a μ ∧ a μ < (m - 3) * L) :
    placePart κ L m b₀ a = 1 / 2 * decay κ L ^ far a b₀ := by
  unfold placePart
  exact ite_eq_left h

theorem placePart_bounds (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (a : Pt) :
    0 ≤ placePart κ L m b₀ a ∧ placePart κ L m b₀ a ≤ 1 / 2 := by
  obtain ⟨q0, q1, -, -⟩ := decay_facts k0 k1 hL
  have p1 : 0 < decay κ L ^ far a b₀ := pow_pos q0 _
  have p2 : decay κ L ^ far a b₀ ≤ 1 := pow_le_one₀ q0.le q1
  unfold placePart
  split_ifs
  · constructor <;> linarith
  · constructor <;> norm_num

/-- Two places of the window at most eight blocks apart. -/
theorem abs_placePart_sub_le (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L)
    (h : ∀ μ, 4 * L ≤ a μ ∧ a μ < (m - 3) * L) (h' : ∀ μ, 4 * L ≤ a' μ ∧ a' μ < (m - 3) * L)
    (hf : far a' a ≤ 8 * L) :
    |placePart κ L m b₀ a' - placePart κ L m b₀ a| ≤ κ / 2 * placePart κ L m b₀ a := by
  obtain ⟨q0, q1, h8, -⟩ := decay_facts k0 k1 hL
  have h1 := far_le_add a a' b₀
  have h2 := far_le_add a' a b₀
  rw [far_comm a a'] at h1
  have h3 := abs_pow_sub_le (d := far a b₀) (d' := far a' b₀) q0 q1 h8 (by linarith) (by omega)
    (by omega)
  rw [placePart_of_mem h, placePart_of_mem h']
  have h4 : 1 / 2 * decay κ L ^ far a' b₀ - 1 / 2 * decay κ L ^ far a b₀ =
      1 / 2 * (decay κ L ^ far a' b₀ - decay κ L ^ far a b₀) := by ring
  rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- One step of the fine lattice. -/
theorem abs_placePart_step_le (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L)
    (h : ∀ μ, 4 * L ≤ a μ ∧ a μ < (m - 3) * L) {μ : Fin 4}
    (h' : ∀ i, 4 * L ≤ up a μ i ∧ up a μ i < (m - 3) * L) :
    |placePart κ L m b₀ (up a μ) - placePart κ L m b₀ a| ≤
      κ / (16 * L) * placePart κ L m b₀ a := by
  obtain ⟨q0, q1, -, h8⟩ := decay_facts k0 k1 hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have x1 : κ / (32 * L) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h1 := far_le_add a (up a μ) b₀
  have h2 := far_le_add (up a μ) a b₀
  have h5 := far_up a μ
  rw [far_comm a (up a μ)] at h1
  have h3 := abs_pow_sub_le (d := far a b₀) (d' := far (up a μ) b₀) q0 q1 h8 x1 (by omega)
    (by omega)
  rw [placePart_of_mem h, placePart_of_mem h']
  have h4 : 1 / 2 * decay κ L ^ far (up a μ) b₀ - 1 / 2 * decay κ L ^ far a b₀ =
      1 / 2 * (decay κ L ^ far (up a μ) b₀ - decay κ L ^ far a b₀) := by ring
  rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h6 : κ / (16 * L) * (1 / 2 * decay κ L ^ far a b₀) =
      1 / 2 * (2 * (κ / (32 * L)) * decay κ L ^ far a b₀) := by ring
  rw [h6]
  exact mul_le_mul_of_nonneg_left h3 (by norm_num)

/-- A part at most one half is at most twice its weight. -/
theorem le_two_mul_weight {f : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1 / 2) : f ≤ 2 * (f * (1 - f)) := by
  nlinarith only [mul_nonneg f0 (sub_nonneg.mpr f1)]

/-- **(2) `placePart_small`.** Far from `b₀` the part is small. -/
theorem placePart_small (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) {n : ℕ} (h : n ≤ far a b₀) :
    placePart κ L m b₀ a ≤ 1 / 2 * decay κ L ^ n := by
  obtain ⟨q0, q1, -, -⟩ := decay_facts k0 k1 hL
  unfold placePart
  split_ifs
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q0.le q1 h) (by norm_num)
  · have := pow_pos q0 n
    positivity

end Parts

/-! ## Section 3. The parts on the two lattices -/

section Torus

variable {Nf Nc : Fin 4 → ℕ} {L m : ℕ} {κ : ℝ} {y₀ : Site4D Nc} {b₀ b c : Pt}

theorem mul_pred_add {n : ℕ} (h : 1 ≤ n) : L * (n - 1) + L = L * n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]

theorem block_val_add {N n : ℕ} [NeZero n] (hN : N = L * n) (x : ZMod n) (k : ℕ) :
    ((L * (x + (k : ZMod n)).val : ℕ) : ZMod N) = ((L * x.val + L * k : ℕ) : ZMod N) := by
  subst hN
  have h1 : (((x + (k : ZMod n)).val : ℕ) : ZMod n) = ((x.val + k : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h2 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h1).mul_left' L
  rw [mul_add] at h2
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2

/-- **(3) `window_place`.** A place of the cube of a coarse site of the window, counted from the
    first corner of the window. -/
theorem window_place [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    (hc : ∀ μ, 1 ≤ c μ) (b : Pt) : (pt (cubeBase L (pt y₀ c)) b : Site4D Nf) =
      pt (blockBase L y₀) fun μ ↦ L * (c μ - 1) + b μ := funext fun μ ↦ by
  change ((L * (y₀ μ + ((c μ : ℕ) : ZMod (Nc μ)) - 1).val : ℕ) : ZMod (Nf μ)) +
      ((b μ : ℕ) : ZMod (Nf μ)) = ((L * (y₀ μ).val : ℕ) : ZMod (Nf μ)) +
        ((L * (c μ - 1) + b μ : ℕ) : ZMod (Nf μ))
  have e1 : y₀ μ + ((c μ : ℕ) : ZMod (Nc μ)) - 1 = y₀ μ + ((c μ - 1 : ℕ) : ZMod (Nc μ)) := by
    rw [Nat.cast_sub (hc μ), Nat.cast_one]
    ring
  rw [e1, block_val_add (hNf μ), Nat.cast_add, Nat.cast_add (L * (c μ - 1))]
  ring

/-- **(3) `finePart`.** The part that is swapped at a fine site. -/
def finePart (κ : ℝ) (L m : ℕ) (y₀ : Site4D Nc) (b₀ : Pt) (z : Site4D Nf) : ℝ :=
  placePart κ L m b₀ (rel (blockBase L y₀) z)

/-- **(3) `coarsePart`.** The part that is swapped for the frames of a coarse site. -/
def coarsePart (κ : ℝ) (L m : ℕ) (y₀ : Site4D Nc) (b₀ : Pt) (y : Site4D Nc) : ℝ :=
  placePart κ L m b₀ fun μ ↦ L * rel y₀ y μ

theorem finePart_place [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 2 ≤ Nc μ) (hb : b ∈ sites (cubeBox L)) :
    finePart κ L m y₀ b₀ (pt (cubeBase L (pt y₀ c)) b : Site4D Nf) =
      placePart κ L m b₀ fun μ ↦ L * (c μ - 1) + b μ := by
  unfold finePart
  rw [window_place hNf y₀ hc, rel_pt]
  intro μ
  have h1 : b μ < 3 * L := mem_sites.mp hb μ
  have h2 := mul_pred_add (L := L) (hc μ)
  have h3 := Nat.mul_le_mul_left L (hc' μ)
  rw [hNf μ]
  rw [Nat.mul_add] at h3
  omega

theorem coarsePart_pt (y₀ : Site4D Nc) (hc : ∀ μ, c μ < Nc μ) :
    coarsePart κ L m y₀ b₀ (pt y₀ c) = placePart κ L m b₀ fun μ ↦ L * c μ := by
  unfold coarsePart
  rw [rel_pt y₀ hc]

theorem coarsePart_shift (y₀ : Site4D Nc) (hc : ∀ μ, c μ + 1 < Nc μ) (ν : Fin 4) :
    coarsePart κ L m y₀ b₀ (shiftSite4D (pt y₀ c) ν) = placePart κ L m b₀ fun μ ↦ L * up c ν μ := by
  have h : shiftSite4D (pt y₀ c) ν = pt y₀ (up c ν) := shift_pt _ _ _
  rw [h, coarsePart_pt]
  intro μ
  have h1 := hc μ
  by_cases hμ : μ = ν
  · rw [hμ, up_self]
    rw [hμ] at h1
    exact h1
  · rw [up_of_ne _ hμ]
    omega

/-- The places of a cube in the middle of the window lie in the support. -/
theorem mem_support (hc : c ∈ Win 5 (m - 5)) (hb : b ∈ sites (cubeBox L)) (μ : Fin 4) :
    4 * L ≤ L * (c μ - 1) + b μ ∧ L * (c μ - 1) + b μ < (m - 3) * L := by
  obtain ⟨h1, h2⟩ := mem_win.mp hc μ
  have h3 : b μ < 3 * L := mem_sites.mp hb μ
  have h5 := Nat.mul_le_mul_left L (show 4 ≤ c μ - 1 by omega)
  have h6 := Nat.mul_le_mul_left L (show c μ - 1 + 3 ≤ m - 3 by omega)
  rw [Nat.mul_add] at h6
  rw [Nat.mul_comm (m - 3) L]
  omega

theorem mem_support_coarse (hL : 0 < L) (hc : ∀ μ, 4 ≤ c μ ∧ c μ < m - 3) (μ : Fin 4) :
    4 * L ≤ L * c μ ∧ L * c μ < (m - 3) * L := by
  obtain ⟨h1, h2⟩ := hc μ
  have h3 := Nat.mul_le_mul_left L h1
  have h5 := Nat.mul_lt_mul_of_pos_left h2 hL
  rw [Nat.mul_comm (m - 3) L]
  omega

/-- **(3) `slow_of_win`.** THE PARTS ARE SLOW: at a coarse site in the middle of the window they
    change by the small part `κ` of the weight over the cube, and by `κ / L` of it at one step. -/
theorem slow_of_win [∀ μ, NeZero (Nc μ)] (k0 : 0 < κ) (k1 : κ ≤ 1 / 2) (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) (hm : ∀ μ, m + 4 ≤ Nc μ) (y₀ : Site4D Nc) (b₀ : Pt)
    (hc : c ∈ Win 5 (m - 5)) :
    Slow L κ (coarsePart κ L m y₀ b₀ (pt y₀ c))
      (fun ν ↦ coarsePart κ L m y₀ b₀ (shiftSite4D (pt y₀ c) ν))
      fun a ↦ finePart κ L m y₀ b₀ (pt (cubeBase L (pt y₀ c)) a : Site4D Nf) := by
  have k2 : κ ≤ 1 := by linarith
  have hc1 := mem_win.mp hc
  have c1 : ∀ μ, 1 ≤ c μ := fun μ ↦ by have h1 := hc1 μ; omega
  have c2 : ∀ μ, c μ + 2 ≤ Nc μ := fun μ ↦ by have h1 := hc1 μ; have h2 := hm μ; omega
  have e1 : coarsePart κ L m y₀ b₀ (pt y₀ c) = placePart κ L m b₀ fun μ ↦ L * c μ :=
    coarsePart_pt y₀ fun μ ↦ by have h1 := c2 μ; omega
  have e2 : ∀ ν, coarsePart κ L m y₀ b₀ (shiftSite4D (pt y₀ c) ν) =
      placePart κ L m b₀ fun μ ↦ L * up c ν μ := fun ν ↦
    coarsePart_shift y₀ (fun μ ↦ by have h1 := c2 μ; omega) ν
  have s1 : ∀ μ, 4 * L ≤ L * c μ ∧ L * c μ < (m - 3) * L := mem_support_coarse hL fun μ ↦ by
    have h1 := hc1 μ
    omega
  obtain ⟨f, hf⟩ : ∃ f, f = placePart κ L m b₀ fun μ ↦ L * c μ := ⟨_, rfl⟩
  have b1 := placePart_bounds (m := m) (b₀ := b₀) k0 k2 hL fun μ ↦ L * c μ
  rw [← hf] at b1
  have w1 := le_two_mul_weight b1.1 b1.2
  have half : ∀ {x : ℝ}, x ≤ κ / 2 * f → x ≤ κ * (f * (1 - f)) := fun {x} hx ↦ by
    have h1 := mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ κ / 2)
    linarith
  have fnear : ∀ a ∈ sites (cubeBox L), |placePart κ L m b₀ (fun μ ↦ L * (c μ - 1) + a μ) - f| ≤
      κ / 2 * f := fun a ha ↦ by
    rw [hf]
    refine abs_placePart_sub_le k0 k2 hL s1 (mem_support hc ha) ?_
    refine (far_le (n := 2 * L) fun i ↦ ?_).trans (by omega)
    have h1 : a i < 3 * L := mem_sites.mp ha i
    have h2 := mul_pred_add (L := L) (c1 i)
    change L * (c i - 1) + a i ≤ L * c i + 2 * L ∧ L * c i ≤ L * (c i - 1) + a i + 2 * L
    omega
  have hpl : ∀ a ∈ sites (cubeBox L),
      finePart κ L m y₀ b₀ (pt (cubeBase L (pt y₀ c)) a : Site4D Nf) =
        placePart κ L m b₀ fun μ ↦ L * (c μ - 1) + a μ := fun a ha ↦
    finePart_place hNf y₀ c1 c2 ha
  have hnext : ∀ ν, |coarsePart κ L m y₀ b₀ (shiftSite4D (pt y₀ c) ν) - f| ≤
      κ * (f * (1 - f)) := fun ν ↦ by
    rw [e2 ν]
    refine half ?_
    rw [hf]
    refine abs_placePart_sub_le k0 k2 hL s1 (mem_support_coarse hL fun μ ↦ ?_) ?_
    · have h1 := hc1 μ
      by_cases hμ : μ = ν
      · rw [hμ, up_self]
        rw [hμ] at h1
        omega
      · rw [up_of_ne _ hμ]
        omega
    · refine (far_le (n := 2 * L) fun i ↦ ?_).trans (by omega)
      by_cases hi : i = ν
      · rw [hi, up_self, Nat.mul_add, Nat.mul_one]
        omega
      · rw [up_of_ne _ hi]
        omega
  have hnear : ∀ a ∈ sites (cubeBox L),
      |finePart κ L m y₀ b₀ (pt (cubeBase L (pt y₀ c)) a : Site4D Nf) - f| ≤
        κ * (f * (1 - f)) := fun a ha ↦ by
    rw [hpl a ha]
    exact half (fnear a ha)
  have hstep : ∀ μ, ∀ a ∈ links (cubeBox L) μ,
      |finePart κ L m y₀ b₀ (pt (cubeBase L (pt y₀ c)) (up a μ) : Site4D Nf) -
        finePart κ L m y₀ b₀ (pt (cubeBase L (pt y₀ c)) a : Site4D Nf)| ≤
          κ / L * (f * (1 - f)) := fun μ a ha ↦ by
    have hs := (mem_links.mp ha).1
    have hu := up_mem_sites ha
    rw [hpl a hs, hpl _ hu]
    have e3 : (fun i ↦ L * (c i - 1) + up a μ i) = up (fun i ↦ L * (c i - 1) + a i) μ := by
      funext i
      by_cases hi : i = μ
      · rw [hi, up_self, up_self, Nat.add_assoc]
      · rw [up_of_ne _ hi, up_of_ne _ hi]
    have h1 : ∀ i, 4 * L ≤ up (fun i ↦ L * (c i - 1) + a i) μ i ∧
        up (fun i ↦ L * (c i - 1) + a i) μ i < (m - 3) * L := fun i ↦ by
      rw [← e3]
      exact mem_support hc hu i
    rw [e3]
    refine (abs_placePart_step_le k0 k2 hL (mem_support hc hs) h1).trans ?_
    have h2 := (abs_le.mp (fnear a hs)).2
    have hL1 : (0 : ℝ) < L := by exact_mod_cast hL
    have h3 : placePart κ L m b₀ (fun μ ↦ L * (c μ - 1) + a μ) ≤ 4 * (f * (1 - f)) := by
      have h5 := mul_le_mul_of_nonneg_right k2 b1.1
      linarith
    have h5 : 0 ≤ κ / (16 * L) := div_nonneg k0.le (by linarith)
    refine (mul_le_mul_of_nonneg_left h3 h5).trans ?_
    have h6 : κ / (16 * L) * (4 * (f * (1 - f))) = 1 / 4 * (κ / L * (f * (1 - f))) := by ring
    rw [h6]
    have h7 : 0 ≤ κ / L * (f * (1 - f)) :=
      mul_nonneg (div_nonneg k0.le hL1.le) (weight_nonneg b1.1 (by linarith [b1.2]))
    linarith
  rw [e1, ← hf]
  exact {
    k0 := k0.le
    k1 := k1
    f0 := b1.1
    f1 := by linarith [b1.2]
    g0 := fun ν ↦ (placePart_bounds k0 k2 hL _).1
    g1 := fun ν ↦ (placePart_bounds k0 k2 hL _).2.trans (by norm_num)
    e0 := fun a ↦ (placePart_bounds k0 k2 hL _).1
    e1 := fun a ↦ (placePart_bounds k0 k2 hL _).2.trans (by norm_num)
    next := hnext
    near := hnear
    step := hstep }

end Torus

/-! ## Section 4. The two swapped pairs in a window -/

section Window

variable {Nf Nc : Fin 4 → ℕ} {L m : ℕ} {κ : ℝ} {y₀ : Site4D Nc} {b₀ a c c₀ : Pt}

/-- A part that is not zero belongs to a place of the blocks of the window. -/
theorem of_placePart_ne (h : placePart κ L m b₀ a ≠ 0) (μ : Fin 4) :
    4 * L ≤ a μ ∧ a μ < (m - 3) * L := by
  unfold placePart at h
  split_ifs at h with h1
  · exact h1 μ
  · exact absurd rfl h

theorem window_numbers (n : ℕ) (h : 4 ≤ n) (h' : n < m - 3) : 2 ≤ n ∧ n ≤ m - 1 := by omega

/-- Outside the blocks of the window no link is changed. -/
theorem finePart_outside [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) {z : Site4D Nf}
    (hz : ∀ c ∈ Win 2 (m - 1), (coarseOf L z : Site4D Nc) ≠ pt y₀ c) :
    finePart κ L m y₀ b₀ z = 0 := by
  by_contra h
  have h1 := of_placePart_ne h
  have h2 : (coarseOf L z : Site4D Nc) = pt y₀ fun μ ↦ rel (blockBase L y₀) z μ / L :=
    funext fun μ ↦ by
      have h3 := coarseOf_pt hL hNf y₀ (rel (blockBase L y₀) z) μ
      rw [pt_rel] at h3
      exact h3
  refine hz (fun μ ↦ rel (blockBase L y₀) z μ / L) (mem_win.mpr fun μ ↦ ?_) h2
  exact window_numbers _ ((Nat.le_div_iff_mul_le hL).mpr (h1 μ).1)
    ((Nat.div_lt_iff_lt_mul hL).mpr (h1 μ).2)

/-- Outside the window no frame is changed. -/
theorem coarsePart_outside [∀ μ, NeZero (Nc μ)] {y : Site4D Nc}
    (hy : ∀ c ∈ Win 2 (m - 1), y ≠ pt y₀ c) : coarsePart κ L m y₀ b₀ y = 0 := by
  by_contra h
  have h1 := of_placePart_ne h
  refine hy (rel y₀ y) (mem_win.mpr fun μ ↦ ?_) (pt_rel y₀ y).symm
  obtain ⟨h3, h5⟩ := h1 μ
  change 4 * L ≤ L * rel y₀ y μ at h3
  change L * rel y₀ y μ < (m - 3) * L at h5
  rw [Nat.mul_comm L] at h3 h5
  have h6 : rel y₀ y μ < m - 3 := Nat.lt_of_mul_lt_mul_right h5
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.mul_zero, Nat.mul_zero] at h5
    exact lt_irrefl 0 h5
  exact window_numbers _ (Nat.le_of_mul_le_mul_right h3 hL) h6

/-- **(4) `sum_le_swapped`.** TWO PAIRS THAT CANNOT SAVE in a window cannot save together when they
    exchange parts. -/
theorem sum_le_swapped [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {α₁ α₂ δ : ℝ} (hL : 0 < L)
    (hNf : ∀ μ, Nf μ = L * Nc μ) {U₁ U₂ : Link4D Nf → SU2Group}
    {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}
    (h₁ : CannotSave α₁ α₂ L y₀ m δ U₁ r₁ V) (h₂ : CannotSave α₁ α₂ L y₀ m δ U₂ r₂ V) :
    ∑ c ∈ Win 1 m, (siteEnergy α₁ α₂ L U₁ r₁ V (pt y₀ c) +
        siteEnergy α₁ α₂ L U₂ r₂ V (pt y₀ c)) ≤
      ∑ c ∈ Win 1 m, (siteEnergy α₁ α₂ L (swapField (finePart κ L m y₀ b₀) U₁ U₂)
          (swapFrames (coarsePart κ L m y₀ b₀) r₁ r₂) V (pt y₀ c) +
        siteEnergy α₁ α₂ L (swapField (finePart κ L m y₀ b₀) U₂ U₁)
          (swapFrames (coarsePart κ L m y₀ b₀) r₂ r₁) V (pt y₀ c)) + 2 * δ := by
  have one : ∀ {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group},
      CannotSave α₁ α₂ L y₀ m δ U r V → ∀ (U' : Link4D Nf → SU2Group)
        (r' : Site4D Nc × Site4D Nf → SU2Group),
          ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L U r V (pt y₀ c) ≤
            ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L (swapField (finePart κ L m y₀ b₀) U U')
              (swapFrames (coarsePart κ L m y₀ b₀) r r') V (pt y₀ c) + δ := fun h U' r' ↦
    h _ _ (fun _ _ hz ↦ swapField_of_zero (finePart_outside hL hNf hz)) fun _ hy _ ↦
      swapFrames_of_zero (coarsePart_outside hy)
  have h3 := one h₁ U₂ r₂
  have h5 := one h₂ U₁ r₁
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [h3, h5]

/-- A place near a wall of the window is far from a place deep in it. -/
theorem far_of_wall {R : ℕ} (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) {μ : Fin 4}
    (h : a μ ≤ L * 7 ∨ L * (m - 7) ≤ a μ) : L * R ≤ far a fun i ↦ L * c₀ i := by
  refine le_trans ?_ (le_far _ _ μ)
  obtain ⟨h1, h2⟩ := mem_win.mp hc₀ μ
  change L * R ≤ (a μ - L * c₀ μ) + (L * c₀ μ - a μ)
  rcases h with h | h
  · have h3 := Nat.mul_le_mul_left L h1
    rw [Nat.mul_add] at h3
    omega
  · have h3 := Nat.mul_le_mul_left L (show c₀ μ + R ≤ m - 7 by omega)
    rw [Nat.mul_add] at h3
    omega

/-- **(4) `rim_parts`.** Near the walls of the window the parts are small. -/
theorem rim_parts [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (k0 : 0 < κ) (k1 : κ ≤ 1)
    (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hm : ∀ μ, m + 4 ≤ Nc μ) {R : ℕ}
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (hc : c ∈ Win 1 m) (hc' : c ∉ Win 6 (m - 6)) :
    (∀ z : Site4D Nf, NearBlock L (pt y₀ c) z →
      finePart κ L m y₀ (fun i ↦ L * c₀ i) z ≤ 1 / 2 * decay κ L ^ (L * R)) ∧
      coarsePart κ L m y₀ (fun i ↦ L * c₀ i) (pt y₀ c) ≤ 1 / 2 * decay κ L ^ (L * R) ∧
        ∀ ν, coarsePart κ L m y₀ (fun i ↦ L * c₀ i) (shiftSite4D (pt y₀ c) ν) ≤
          1 / 2 * decay κ L ^ (L * R) := by
  have hc1 := mem_win.mp hc
  obtain ⟨μ, hμ⟩ : ∃ μ, c μ ≤ 5 ∨ m - 5 ≤ c μ := by
    by_contra h
    push Not at h
    refine hc' (mem_win.mpr fun μ ↦ ?_)
    have h1 := h μ
    omega
  have c1 : ∀ i, 1 ≤ c i := fun i ↦ (hc1 i).1
  have c2 : ∀ i, c i + 2 ≤ Nc i := fun i ↦ by
    have h1 := (hc1 i).2
    have h2 := hm i
    omega
  have c3 : ∀ i, c i < Nc i := fun i ↦ by
    have h1 := c2 i
    omega
  have c4 : ∀ i, c i + 1 < Nc i := fun i ↦ by
    have h1 := c2 i
    omega
  refine ⟨fun z hz ↦ ?_, ?_, fun ν ↦ ?_⟩
  · obtain ⟨b, hb, rfl⟩ := exists_place hL hNf (pt y₀ c) hz
    rw [finePart_place hNf y₀ c1 c2 hb]
    refine placePart_small k0 k1 hL (far_of_wall hc₀ (μ := μ) ?_)
    have h1 : b μ < 3 * L := mem_sites.mp hb μ
    change L * (c μ - 1) + b μ ≤ L * 7 ∨ L * (m - 7) ≤ L * (c μ - 1) + b μ
    rcases hμ with h | h
    · left
      have h2 := Nat.mul_le_mul_left L (show c μ - 1 ≤ 4 by omega)
      omega
    · right
      have h2 := Nat.mul_le_mul_left L (show m - 7 ≤ c μ - 1 by omega)
      omega
  · rw [coarsePart_pt y₀ c3]
    refine placePart_small k0 k1 hL (far_of_wall hc₀ (μ := μ) ?_)
    rcases hμ with h | h
    · exact Or.inl (Nat.mul_le_mul_left L (by omega))
    · exact Or.inr (Nat.mul_le_mul_left L (by omega))
  · rw [coarsePart_shift y₀ c4]
    refine placePart_small k0 k1 hL (far_of_wall hc₀ (μ := μ) ?_)
    have h1 : c μ ≤ up c ν μ ∧ up c ν μ ≤ c μ + 1 := by
      by_cases h2 : μ = ν
      · rw [h2, up_self]
        omega
      · rw [up_of_ne _ h2]
        omega
    rcases hμ with h | h
    · exact Or.inl (Nat.mul_le_mul_left L (by omega))
    · exact Or.inr (Nat.mul_le_mul_left L (by omega))

/-- A part of another group element swapped in, for every part. -/
theorem norm_swapped_sub_le_eight {η : ℝ} (g₁ g₂ : SU2Group) (h0 : 0 ≤ η) :
    ‖quat (swapped η g₁ g₂) - quat g₁‖ ≤ 8 * η := by
  by_cases h : η ≤ 1 / 4
  · exact (norm_swapped_sub_le g₁ g₂ h0 h).trans (by linarith)
  · push Not at h
    refine (norm_sub_le _ _).trans ?_
    rw [norm_quat, norm_quat]
    linarith

/-- **(4) `rim_energy_le`.** Near the walls of the window a swapped pair has nearly the energy of
    the old one. -/
theorem rim_energy_le [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁)
    (h₂ : 0 ≤ α₂) (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hm : ∀ μ, m + 4 ≤ Nc μ) {R : ℕ} (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (hc : c ∈ Win 1 m)
    (hc' : c ∉ Win 6 (m - 6)) (U U' : Link4D Nf → SU2Group)
    (r r' : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) :
    siteEnergy α₁ α₂ L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U U')
        (swapFrames (coarsePart κ L m y₀ fun i ↦ L * c₀ i) r r') V (pt y₀ c) ≤
      siteEnergy α₁ α₂ L U r V (pt y₀ c) +
        (256 + 24 * α₁ + 5184 * α₂) * ((L : ℝ) ^ 4 * (4 * decay κ L ^ (L * R))) := by
  obtain ⟨p1, p2, p3⟩ := rim_parts (y₀ := y₀) k0 k1 hL hNf hm hc₀ hc hc'
  have small : ∀ {η : ℝ} (g₁ g₂ : SU2Group), 0 ≤ η → η ≤ 1 / 2 * decay κ L ^ (L * R) →
      ‖quat (swapped η g₁ g₂) - quat g₁‖ ≤ 4 * decay κ L ^ (L * R) := fun g₁ g₂ h0 h1 ↦
    (norm_swapped_sub_le_eight g₁ g₂ h0).trans (by linarith)
  exact siteEnergy_le_add h₁ h₂ hL hNf (fun μ ↦ (Nat.le_add_left 4 m).trans (hm μ))
    (fun z μ hz ↦ small _ _ (placePart_bounds k0 k1 hL _).1 (p1 z hz))
    (fun z _ ↦ small _ _ (placePart_bounds k0 k1 hL _).1 p2)
    fun ν z _ ↦ small _ _ (placePart_bounds k0 k1 hL _).1 (p3 ν)

theorem card_win_one (m : ℕ) : (#(Win 1 m) : ℝ) = (m : ℝ) ^ 4 := by
  unfold Win
  rw [Fintype.card_piFinset, prod_const, Nat.card_Icc, card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, Nat.cast_pow]

/-- **(4) `exchange_in_window`.** THE EXCHANGE IN A WINDOW. If at every coarse site in the middle of
    the window the swapped pairs gain `G c` up to an error `E c`, the gains add up to at most the
    errors, twice what the pairs can save, and what the walls cost. -/
theorem exchange_in_window [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {α₁ α₂ δ : ℝ} (h₁ : 0 ≤ α₁)
    (h₂ : 0 ≤ α₂) (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hm : ∀ μ, m + 4 ≤ Nc μ) {R : ℕ} (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R))
    {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
    {V : Link4D Nc → SU2Group} (s₁ : CannotSave α₁ α₂ L y₀ m δ U₁ r₁ V)
    (s₂ : CannotSave α₁ α₂ L y₀ m δ U₂ r₂ V) {G E : Pt → ℝ}
    (hin : ∀ c ∈ Win 6 (m - 6),
      siteEnergy α₁ α₂ L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₁ U₂)
          (swapFrames (coarsePart κ L m y₀ fun i ↦ L * c₀ i) r₁ r₂) V (pt y₀ c) +
        siteEnergy α₁ α₂ L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₂ U₁)
          (swapFrames (coarsePart κ L m y₀ fun i ↦ L * c₀ i) r₂ r₁) V (pt y₀ c) + G c ≤
      siteEnergy α₁ α₂ L U₁ r₁ V (pt y₀ c) + siteEnergy α₁ α₂ L U₂ r₂ V (pt y₀ c) + E c) :
    ∑ c ∈ Win 6 (m - 6), G c ≤ ∑ c ∈ Win 6 (m - 6), E c + 2 * δ +
      2 * (m : ℝ) ^ 4 *
        ((256 + 24 * α₁ + 5184 * α₂) * ((L : ℝ) ^ 4 * (4 * decay κ L ^ (L * R)))) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = (256 + 24 * α₁ + 5184 * α₂) *
      ((L : ℝ) ^ 4 * (4 * decay κ L ^ (L * R))) := ⟨_, rfl⟩
  have q0 := (decay_facts k0 k1 hL).1
  have X0 : 0 ≤ X := by
    rw [hX]
    positivity
  have hsub : Win 6 (m - 6) ⊆ Win 1 m := fun c hc ↦ mem_win.mpr fun μ ↦ by
    have h1 := mem_win.mp hc μ
    omega
  have key := sum_le_swapped (κ := κ) (b₀ := fun i ↦ L * c₀ i) hL hNf s₁ s₂
  have h3 : ∀ c ∈ Win 1 m,
      siteEnergy α₁ α₂ L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₁ U₂)
          (swapFrames (coarsePart κ L m y₀ fun i ↦ L * c₀ i) r₁ r₂) V (pt y₀ c) +
        siteEnergy α₁ α₂ L (swapField (finePart κ L m y₀ fun i ↦ L * c₀ i) U₂ U₁)
          (swapFrames (coarsePart κ L m y₀ fun i ↦ L * c₀ i) r₂ r₁) V (pt y₀ c) ≤
      siteEnergy α₁ α₂ L U₁ r₁ V (pt y₀ c) + siteEnergy α₁ α₂ L U₂ r₂ V (pt y₀ c) +
        ((if c ∈ Win 6 (m - 6) then E c - G c else 0) + 2 * X) := fun c hc ↦ by
    by_cases hc' : c ∈ Win 6 (m - 6)
    · simp only [hc', ↓reduceIte]
      have h5 := hin c hc'
      linarith only [h5, X0]
    · simp only [hc', ↓reduceIte]
      have h5 := rim_energy_le (y₀ := y₀) h₁ h₂ k0 k1 hL hNf hm hc₀ hc hc' U₁ U₂ r₁ r₂ V
      have h6 := rim_energy_le (y₀ := y₀) h₁ h₂ k0 k1 hL hNf hm hc₀ hc hc' U₂ U₁ r₂ r₁ V
      rw [← hX] at h5 h6
      linarith only [h5, h6]
  have h5 := sum_le_sum h3
  have h6 : ∑ c ∈ Win 1 m, (if c ∈ Win 6 (m - 6) then E c - G c else 0) =
      ∑ c ∈ Win 6 (m - 6), E c - ∑ c ∈ Win 6 (m - 6), G c := by
    rw [sum_ite_mem, inter_eq_right.mpr hsub, sum_sub_distrib]
  rw [sum_add_distrib (f := fun c ↦ siteEnergy α₁ α₂ L U₁ r₁ V (pt y₀ c) +
    siteEnergy α₁ α₂ L U₂ r₂ V (pt y₀ c)), sum_add_distrib (f := fun c ↦
      if c ∈ Win 6 (m - 6) then E c - G c else 0), h6, sum_const, nsmul_eq_mul, card_win_one] at h5
  rw [← hX]
  linarith only [key, h5]

end Window

end

end Aperanton.TwoPairsThatCannotSaveInAWindowExchangePartsAndTheWallsCostLittle4D
