/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPairsThatCannotSaveInAWindowExchangePartsAndTheWallsCostLittle4D
/-!
# The exchange of two near pairs at the coarse sites of a window of a block step

Namespace `Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D`.

## What it binds

One block step of the side `L = 2 ^ J` in SU(2) with frames on a torus of four dimensions, a window
of `m` coarse sites a side, and two pairs `(U₁, r₁)`, `(U₂, r₂)` of a fine field and frames over one
coarse field `V`. `Calm` says of a pair that it cannot save more than `δ` in the window, that its
energies at the coarse sites there are at most `e`, and that its framed fields have a size of at
most `σ`. `Pairs` collects two calm pairs and the smallness of `e` and `σ`. `siteGain` is the sum of
the gains of the means of the four coarse links from a site, `stepBound` is 128 times this gain plus
`360000 (J + 1) ^ 2` times the differences of the framed fields at the site and its next neighbours,
and `swapWeight` is the weight `f (1 - f)` of the part `f` that is exchanged there.

## What it proves

1. `sum_weight_nearSum_le`: A SUM WITH THE WEIGHT OF THE EXCHANGE of the sums over neighbours up to
   `n ≤ 2` steps is at most `(2 n + 1) ^ 4` times three times the sum itself and what the wall of
   the window adds. `swapWeight_beside`, `swapWeight_rim`, `swapWeight_centre` have the weight of
   neighbours, near the wall and at the centre, where it is one quarter.
2. `nearPair_at`: THE TWO PAIRS ARE NEAR one another at every coarse site where the sum of
   `stepBound` over the neighbours is at most `s ^ 2`, in the size `s`.
3. `fieldDiff_at`: THE DIFFERENCE OF THE FRAMED FIELDS at a coarse site is at most a number times
   the differences of the plaquettes and the gains of the means near the site, plus `e s ^ 2`, plus
   a number times `e (J + 1) ^ 2` times these differences near the site, plus a number times
   `L ^ 6 δ`.
4. `exchange_at`: THE EXCHANGE AT ONE COARSE SITE. With the parts of a window the energies of the
   two new pairs add up to at most those of the old ones, less half of the weight times the
   differences of the plaquettes and `α₁` times the gain, plus `10368 + 24000 α₁ + 600000 α₂` times
   the weight, `(500 s) ^ 2` and a small number.

## The proof

The passages between the frames of the two pairs at neighbours are bounded by the gain of the link
between them, so the closeness at a site is a sum over its neighbours. All smallness that the
exchange at one site asks (plaquettes, noises, frames, the energies of the new fields in the cube)
comes from the energies in the window; the last one is read from the same exchange of the plaquettes
in the 81 blocks near the site. Where links are exchanged the two pairs are near, so the parts of
two links are never far apart.

## The row

`SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D` has the exchange for
given closeness and given parts. This module supplies its hypotheses at every coarse site of a
window from the energies alone, with the local closeness in the error.

## The constants at the values the hypotheses force

`81 e ≤ 1 / 200000000`, `192 (J + 1) σ ^ (1/2) ≤ 1`. AGAINST THE QUANTITY IT STANDS BESIDE: the
error of 4 has the closeness in the third order, and the closeness is a number times the logarithm
of `L` times the differences that are paid; so it is absorbed as soon as `e` is below a power of
`1 / (J + 1)`.

## The controls

Equal pairs: every difference and every gain is zero and 4 is an equality of zeros beside equal
energies. The forged claim leaves the wall out of 1: a function that lives at one coarse site just
outside the inner window refutes it.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`Beside`; `win_mono`; `within_win`; `nearSum_pt`; `card_inner_le`; `sum_weight_nearSum_le`;
`swapWeight`; `swapWeight_nonneg`; `swapWeight_le`; `swapWeight_beside`; `swapWeight_rim`;
`swapWeight_centre`; `up_mem_win`; `dn_mem_win`; `le_sub_four`; `slipNumber`; `Calm`; `calm_near`;
`calm_inner`; `calm_norm`; `link_mem_cube`; `exists_win_of_part`; `sq_norm_sub_le_two`;
`meanGain_le`; `sqrt_le_three`; `diffSize_le_sizes`; `blockGap_le`; `Pairs`; `pairs_side`;
`pairs_four`; `pairs_noise`; `siteGain`; `stepBound`; `siteGain_nonneg`; `linkGain_le_siteGain`;
`step_le_stepBound`; `stepBound_nonneg`; `fieldDiff_le_stepBound`; `steps_at`; `nearPair_at`;
`fieldDiff_at_le`; `siteGain_at_le`; `blockGap_at_le`; `stepBound_at_le`; `sum_nearSites_eq`;
`noise_part_numbers`; `fieldDiff_at`; `partNumber`; `ahead_mem_cube`; `weight_le_quarter`;
`block_numbers`; `links_box_near`; `framed_box_near`; `parts_or_near`; `swapped_energy_le`;
`parts_at`; `exchange_at`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L = 2 ^ J`, windows of `m` coarse sites a side with `m + 4 ≤ Nc`,
every coarse field, and two pairs in one gauge with the bounds of `Pairs`.
-/

set_option autoImplicit false

namespace Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  shift_pt rel)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks blockWeight)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave)
open Aperanton.LinkFieldsOnABox4D (Pt sites links up dn mem_sites mem_links up_self up_of_ne
  dn_self dn_of_ne)
open Aperanton.LeastFramesOnABox4D (LinkField turn size energy)
open Aperanton.TwoPairsOfFieldsAndFramesWithPartsSwappedTheAlgebraOfTheirEnergies4D (weight_nonneg)
open Aperanton.TwoFieldsOnOneBoxAndTheLargestDifferenceOfTheTransitionsBetweenTwoBoxes4D (diffSize)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D
open Aperanton.TheDifferenceOfTwoFramedFieldsAndTheirTransitionsIsPaidByTheGainsOfAnExchange4D
open Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
open Aperanton.TwoPairsThatCannotSaveInAWindowExchangePartsAndTheWallsCostLittle4D

/-! ## Section 1. The coarse sites near a site of a window -/

section Sites

variable {Nc : Fin 4 → ℕ} {y₀ : Site4D Nc} {c c' : Pt} {m : ℕ}

/-- Two places at most `n` steps apart along every axis. -/
def Beside (n : ℕ) (c c' : Pt) : Prop := ∀ μ, c' μ ≤ c μ + n ∧ c μ ≤ c' μ + n

theorem win_mono {i i' j j' : ℕ} (hi : i' ≤ i) (hj : j ≤ j') (hc : c ∈ Win i j) :
    c ∈ Win i' j' := mem_win.mpr fun μ ↦
  ⟨hi.trans (mem_win.mp hc μ).1, (mem_win.mp hc μ).2.trans hj⟩

/-- **(1) `within_win`.** The coarse sites near a site of a window are sites of a wider window. -/
theorem within_win {i j n : ℕ} (hn : n ≤ i) (hc : c ∈ Win i j) {y' : Site4D Nc}
    (h : Within n (pt y₀ c) y') :
    ∃ c' ∈ Win (i - n) (j + n), y' = pt y₀ c' ∧ Beside n c c' := by
  obtain ⟨t, ht, e⟩ := h
  have hc' := mem_win.mp hc
  refine ⟨fun μ ↦ c μ + t μ - n, mem_win.mpr fun μ ↦ ?_, funext fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h1 := hc' μ
    have h2 := ht μ
    change i - n ≤ c μ + t μ - n ∧ c μ + t μ - n ≤ j + n
    omega
  · have h1 := hc' μ
    have h2 : y' μ + (n : ZMod (Nc μ)) =
        y₀ μ + ((c μ : ℕ) : ZMod (Nc μ)) + ((t μ : ℕ) : ZMod (Nc μ)) := e μ
    change y' μ = y₀ μ + ((c μ + t μ - n : ℕ) : ZMod (Nc μ))
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    linear_combination h2
  · have h1 := hc' μ
    have h2 := ht μ
    change c μ + t μ - n ≤ c μ + n ∧ c μ ≤ c μ + t μ - n + n
    omega

/-- The sum over the sites near a site of a window, in the letters of the window. -/
theorem nearSum_pt {n : ℕ} (F : Site4D Nc → ℝ) (hc : ∀ μ, n ≤ c μ) :
    nearSum n F (pt y₀ c) = ∑ a ∈ Fintype.piFinset fun _ : Fin 4 ↦ range (2 * n + 1),
      F (pt y₀ fun μ ↦ c μ + a μ - n) := by
  refine sum_congr rfl fun a _ ↦ congrArg F (funext fun μ ↦ ?_)
  change y₀ μ + ((c μ : ℕ) : ZMod (Nc μ)) - (n : ZMod (Nc μ)) + ((a μ : ℕ) : ZMod (Nc μ)) =
    y₀ μ + ((c μ + a μ - n : ℕ) : ZMod (Nc μ))
  have h := hc μ
  rw [Nat.cast_sub (by omega), Nat.cast_add]
  ring

theorem card_inner_le (m : ℕ) : (#(Win 6 (m - 6)) : ℝ) ≤ (m : ℝ) ^ 4 := by
  rw [← card_win_one m]
  exact_mod_cast card_le_card fun c hc ↦ win_mono (by norm_num) (Nat.sub_le m 6) hc

/-- **(1) `sum_weight_nearSum_le`.** A WEIGHTED SUM OF THE SUMS OVER THE NEIGHBOURS. The weight
    changes by a factor of at most three between neighbours inside the window and is at most `η`
    near its wall. -/
theorem sum_weight_nearSum_le {n : ℕ} (hn : n ≤ 2) {w : Pt → ℝ} {F : Site4D Nc → ℝ} {η F₁ : ℝ}
    (w0 : ∀ c, 0 ≤ w c) (F0 : ∀ y, 0 ≤ F y) (η0 : 0 ≤ η) (F₁0 : 0 ≤ F₁)
    (hF : ∀ c ∈ Win 4 (m - 4), F (pt y₀ c) ≤ F₁)
    (hw : ∀ c ∈ Win 6 (m - 6), ∀ c' ∈ Win 6 (m - 6), Beside 2 c c' → w c ≤ 3 * w c')
    (hη : ∀ c ∈ Win 6 (m - 6), ∀ c' ∉ Win 6 (m - 6), Beside 2 c c' → w c ≤ η) :
    ∑ c ∈ Win 6 (m - 6), w c * nearSum n F (pt y₀ c) ≤ (2 * (n : ℝ) + 1) ^ 4 *
      (3 * ∑ c ∈ Win 6 (m - 6), w c * F (pt y₀ c) + (m : ℝ) ^ 4 * (η * F₁)) := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : Pt → Pt → Pt, ∀ a c μ, φ a c μ = c μ + a μ - n := ⟨_, fun _ _ _ ↦ rfl⟩
  have low : ∀ c ∈ Win 6 (m - 6), ∀ μ, 6 ≤ c μ ∧ c μ ≤ m - 6 := fun c hc ↦ mem_win.mp hc
  have hηF := mul_nonneg η0 F₁0
  have one : ∀ a ∈ Fintype.piFinset (fun _ : Fin 4 ↦ range (2 * n + 1)),
      ∑ c ∈ Win 6 (m - 6), w c * F (pt y₀ (φ a c)) ≤
        3 * ∑ c ∈ Win 6 (m - 6), w c * F (pt y₀ c) + (m : ℝ) ^ 4 * (η * F₁) := fun a ha ↦ by
    have ha' : ∀ μ, a μ ≤ 2 * n := fun μ ↦
      Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp ha μ))
    have bes : ∀ c ∈ Win 6 (m - 6), Beside 2 c (φ a c) := fun c hc μ ↦ by
      have h1 := low c hc μ
      have h2 := ha' μ
      rw [hφ]
      omega
    have h1 : ∀ c ∈ Win 6 (m - 6), w c * F (pt y₀ (φ a c)) ≤
        (if φ a c ∈ Win 6 (m - 6) then 3 * (w (φ a c) * F (pt y₀ (φ a c))) else 0) +
          η * F₁ := fun c hc ↦ by
      by_cases h : φ a c ∈ Win 6 (m - 6)
      · simp only [h, ↓reduceIte]
        have h2 := mul_le_mul_of_nonneg_right (hw c hc _ h (bes c hc)) (F0 (pt y₀ (φ a c)))
        linarith only [h2, hηF]
      · simp only [h, ↓reduceIte, zero_add]
        refine mul_le_mul (hη c hc _ h (bes c hc)) (hF _ (mem_win.mpr fun μ ↦ ?_)) (F0 _) η0
        have h2 := low c hc μ
        have h3 := ha' μ
        rw [hφ]
        omega
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (card_inner_le m) hηF)
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have inj : Set.InjOn (φ a) ((Win 6 (m - 6)).filter fun c ↦ φ a c ∈ Win 6 (m - 6) : Set Pt) :=
      fun c hc c' hc' h ↦ funext fun μ ↦ by
        have h2 := low c (mem_filter.mp (mem_coe.mp hc)).1 μ
        have h3 := low c' (mem_filter.mp (mem_coe.mp hc')).1 μ
        have h5 := congrFun h μ
        rw [hφ, hφ] at h5
        omega
    refine le_trans (le_of_eq (sum_image (f := fun c ↦ w c * F (pt y₀ c)) inj).symm) ?_
    refine sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun c _ _ ↦ mul_nonneg (w0 c) (F0 _)
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hc').2
  have h2 : ∑ c ∈ Win 6 (m - 6), w c * nearSum n F (pt y₀ c) =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 4 ↦ range (2 * n + 1)),
        ∑ c ∈ Win 6 (m - 6), w c * F (pt y₀ (φ a c)) := by
    rw [sum_comm]
    refine sum_congr rfl fun c hc ↦ ?_
    have h3 : ∀ μ, n ≤ c μ := fun μ ↦ by
      have h5 := low c hc μ
      omega
    rw [nearSum_pt F h3, mul_sum]
    exact sum_congr rfl fun a _ ↦ congrArg (fun x : Pt ↦ w c * F (pt y₀ x))
      (funext fun μ ↦ (hφ a c μ).symm)
  rw [h2]
  refine (sum_le_sum one).trans (le_of_eq ?_)
  rw [sum_const, Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

end Sites

/-! ## Section 2. The weight of the exchange -/

section Weight

variable {Nc : Fin 4 → ℕ} {L m R : ℕ} {κ : ℝ} {y₀ : Site4D Nc} {b₀ c c' c₀ : Pt}

/-- **(2) `swapWeight`.** The weight `f (1 - f)` of the part `f` that the frames of a coarse site
    exchange. -/
def swapWeight (κ : ℝ) (L m : ℕ) (y₀ : Site4D Nc) (b₀ c : Pt) : ℝ :=
  coarsePart κ L m y₀ b₀ (pt y₀ c) * (1 - coarsePart κ L m y₀ b₀ (pt y₀ c))

theorem swapWeight_nonneg (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (c : Pt) :
    0 ≤ swapWeight κ L m y₀ b₀ c :=
  weight_nonneg (placePart_bounds k0 k1 hL _).1
    ((placePart_bounds k0 k1 hL _).2.trans (by norm_num))

theorem swapWeight_le (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (c : Pt) :
    swapWeight κ L m y₀ b₀ c ≤ coarsePart κ L m y₀ b₀ (pt y₀ c) := by
  have h := (placePart_bounds (m := m) (b₀ := b₀) k0 k1 hL fun μ ↦ L * rel y₀ (pt y₀ c) μ).1
  exact mul_le_of_le_one_right h (sub_le_self 1 h)

/-- **(2) `swapWeight_beside`.** The weights of neighbours in the window. -/
theorem swapWeight_beside (k0 : 0 < κ) (k1 : κ ≤ 1 / 2) (hL : 0 < L) (hm : ∀ μ, m + 4 ≤ Nc μ)
    (hc : c ∈ Win 6 (m - 6)) (hc' : c' ∈ Win 6 (m - 6)) (h : Beside 2 c c') :
    swapWeight κ L m y₀ b₀ c ≤ 3 * swapWeight κ L m y₀ b₀ c' := by
  have k2 : κ ≤ 1 := k1.trans (by norm_num)
  have h1 := mem_win.mp hc
  have h2 := mem_win.mp hc'
  have s1 : ∀ μ, 4 * L ≤ L * c μ ∧ L * c μ < (m - 3) * L := mem_support_coarse hL fun μ ↦ by
    have h3 := h1 μ
    omega
  have s2 : ∀ μ, 4 * L ≤ L * c' μ ∧ L * c' μ < (m - 3) * L := mem_support_coarse hL fun μ ↦ by
    have h3 := h2 μ
    omega
  have hf : far (fun μ ↦ L * c' μ) (fun μ ↦ L * c μ) ≤ 8 * L := by
    refine (far_le (n := 2 * L) fun i ↦ ?_).trans (by omega)
    obtain ⟨h3, h5⟩ := h i
    have h6 := Nat.mul_le_mul_left L h3
    have h7 := Nat.mul_le_mul_left L h5
    rw [Nat.mul_add] at h6 h7
    change L * c' i ≤ L * c i + 2 * L ∧ L * c i ≤ L * c' i + 2 * L
    omega
  have h3 := abs_placePart_sub_le (b₀ := b₀) k0 k2 hL s1 s2 hf
  have e1 : coarsePart κ L m y₀ b₀ (pt y₀ c) = placePart κ L m b₀ fun μ ↦ L * c μ :=
    coarsePart_pt y₀ fun μ ↦ by
      have h5 := h1 μ
      have h6 := hm μ
      omega
  have e2 : coarsePart κ L m y₀ b₀ (pt y₀ c') = placePart κ L m b₀ fun μ ↦ L * c' μ :=
    coarsePart_pt y₀ fun μ ↦ by
      have h5 := h2 μ
      have h6 := hm μ
      omega
  have b1 := placePart_bounds (m := m) (b₀ := b₀) k0 k2 hL fun μ ↦ L * c μ
  have b2 := placePart_bounds (m := m) (b₀ := b₀) k0 k2 hL fun μ ↦ L * c' μ
  have h5 := swapWeight_le (m := m) (y₀ := y₀) (b₀ := b₀) k0 k2 hL c
  have h6 := le_two_mul_weight b2.1 b2.2
  rw [e1] at h5
  have h7 : swapWeight κ L m y₀ b₀ c' = placePart κ L m b₀ (fun μ ↦ L * c' μ) *
      (1 - placePart κ L m b₀ fun μ ↦ L * c' μ) := by
    unfold swapWeight
    rw [e2]
  rw [h7]
  have h8 := (abs_le.mp h3).1
  have h9 := mul_le_mul_of_nonneg_right k1 b1.1
  linarith only [h5, h6, h8, h9, b2.1]

/-- **(2) `swapWeight_rim`.** The weight near the wall of the window. -/
theorem swapWeight_rim (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (hm : ∀ μ, m + 4 ≤ Nc μ)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (hc : c ∈ Win 6 (m - 6)) (hc' : c' ∉ Win 6 (m - 6))
    (h : Beside 2 c c') :
    swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c ≤ 1 / 2 * decay κ L ^ (L * R) := by
  have h1 := mem_win.mp hc
  obtain ⟨μ, hμ⟩ : ∃ μ, c μ ≤ 7 ∨ m - 7 ≤ c μ := by
    by_contra hn
    refine hc' (mem_win.mpr fun μ ↦ ?_)
    have h2 := h μ
    have h3 := not_or.mp (not_exists.mp hn μ)
    omega
  have h2 : L * R ≤ far (fun i ↦ L * c i) fun i ↦ L * c₀ i :=
    far_of_wall hc₀ (hμ.imp (Nat.mul_le_mul_left L) (Nat.mul_le_mul_left L))
  have h3 : ∀ μ, c μ < Nc μ := fun μ ↦ by
    have h5 := h1 μ
    have h6 := hm μ
    omega
  refine (swapWeight_le k0 k1 hL c).trans ?_
  rw [coarsePart_pt y₀ h3]
  exact placePart_small k0 k1 hL h2

/-- **(2) `swapWeight_centre`.** The weight at the centre of the exchange. -/
theorem swapWeight_centre (hL : 0 < L) (hm : ∀ μ, m + 4 ≤ Nc μ)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) :
    swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c₀ = 1 / 4 := by
  have h1 := mem_win.mp hc₀
  have e1 : far (fun i ↦ L * c₀ i) (fun i ↦ L * c₀ i) = 0 :=
    sum_eq_zero fun i _ ↦ by rw [Nat.sub_self, Nat.add_zero]
  have h3 : ∀ μ, c₀ μ < Nc μ := fun μ ↦ by
    have h5 := h1 μ
    have h6 := hm μ
    omega
  have h5 : ∀ μ, 4 * L ≤ L * c₀ μ ∧ L * c₀ μ < (m - 3) * L := mem_support_coarse hL fun μ ↦ by
    have h6 := h1 μ
    omega
  unfold swapWeight
  rw [coarsePart_pt y₀ h3, placePart_of_mem h5, e1, pow_zero]
  norm_num

end Weight

/-! ## Section 3. One pair at the coarse sites of a window -/

section Steps

variable {Nc : Fin 4 → ℕ} {c : Pt} {i j : ℕ}

theorem up_mem_win (hc : c ∈ Win i j) (ν : Fin 4) : up c ν ∈ Win i (j + 1) :=
  mem_win.mpr fun μ ↦ by
    have h := mem_win.mp hc μ
    by_cases hμ : μ = ν
    · rw [hμ, up_self]
      rw [hμ] at h
      omega
    · rw [up_of_ne _ hμ]
      omega

theorem dn_mem_win (hc : c ∈ Win i j) (ν : Fin 4) : dn c ν ∈ Win (i - 1) j :=
  mem_win.mpr fun μ ↦ by
    have h := mem_win.mp hc μ
    by_cases hμ : μ = ν
    · rw [hμ, dn_self]
      rw [hμ] at h
      omega
    · rw [dn_of_ne _ hμ]
      omega

theorem le_sub_four {n m : ℕ} (h : n < m - 3) : n ≤ m - 4 := by omega

end Steps

section OnePair

variable {Nf Nc : Fin 4 → ℕ} {L m : ℕ} {y₀ : Site4D Nc} {b₀ c : Pt} {α₁ α₂ δ e σ κ : ℝ}
  {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)]

/-- The number in front of the energy in the distance of a mean from its coarse link. -/
def slipNumber (α₁ α₂ : ℝ) : ℝ := 1 / α₁ + 132 * (87480 + 1 / α₂)

/-- **(3) `Calm`.** A PAIR THAT CANNOT SAVE IN A WINDOW, with energies of at most `e` at the coarse
    sites there and framed fields of a size of at most `σ`. -/
structure Calm (α₁ α₂ : ℝ) (L m : ℕ) (y₀ : Site4D Nc) (δ e σ : ℝ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) : Prop where
  save : CannotSave α₁ α₂ L y₀ m δ U r V
  low : ∀ c ∈ Win 0 (m + 1), siteEnergy α₁ α₂ L U r V (pt y₀ c) ≤ e
  tame : ∀ c ∈ Win 2 (m - 1), size (cubeBox L) (framedField L U r (pt y₀ c)) ≤ σ

/-- The energies at the coarse sites one step from a site of the window. -/
theorem calm_near (h : Calm α₁ α₂ L m y₀ δ e σ U r V) {i j : ℕ} (hi : 1 ≤ i) (hj : j ≤ m)
    (hc : c ∈ Win i j) (y' : Site4D Nc) (hy' : Within 1 (pt y₀ c) y') :
    siteEnergy α₁ α₂ L U r V y' ≤ e := by
  obtain ⟨c', hc', rfl, -⟩ := within_win hi hc hy'
  exact h.low c' (win_mono (Nat.zero_le _) (Nat.add_le_add_right hj 1) hc')

variable [∀ μ, NeZero (Nc μ)]

/-- **(3) `calm_inner`.** The means of a calm pair are near their coarse links. -/
theorem calm_inner (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (he : 81 * e ≤ 1 / 200000000) (h : Calm α₁ α₂ L m y₀ δ e σ U r V)
    (hc : c ∈ Win 2 (m - 1)) (ν : Fin 4) :
    1 - inner ℝ (stepMean L (blockWeight L) U r (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))) ≤
      slipNumber α₁ α₂ * e := by
  have hL' : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (by exact_mod_cast hL) 2
  have n1 := calm_near h one_le_two (Nat.sub_le m 1) hc
  have e1 : shiftSite4D (pt y₀ c) ν = pt y₀ (up c ν) := shift_pt _ _ _
  have hu : up c ν ∈ Win 2 (m - 1 + 1) := up_mem_win hc ν
  have hj : m - 1 + 1 ≤ m := by
    have h3 := mem_win.mp hc 0
    omega
  have n2 := calm_near h one_le_two hj hu
  rw [← e1] at n2
  have h3 := one_sub_inner_le (U := U) (r := r) (V := V) hL hNf h4 (pt y₀ c) ν
  have h5 := corner_le_of_near h₁ h₂ hL hNf h4 he n1
  have h6 := corner_le_of_near h₁ h₂ hL hNf h4 he n2
  have h7 := (parts_le h₁ h₂ hL (n1 _ (within_self 1 _))).2.1 ν
  have h8 := mul_le_mul_of_nonneg_left (add_le_add h5 h6)
    (div_nonneg (by norm_num) hL'.le : 0 ≤ 66 / (L : ℝ) ^ 2)
  have h9 : 66 / (L : ℝ) ^ 2 * ((87480 + 1 / α₂) * e * (L : ℝ) ^ 2 +
      (87480 + 1 / α₂) * e * (L : ℝ) ^ 2) =
        132 * (87480 + 1 / α₂) * e * ((L : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
  rw [h9, div_self hL'.ne', mul_one] at h8
  have h10 : slipNumber α₁ α₂ * e = e / α₁ + 132 * (87480 + 1 / α₂) * e := by
    unfold slipNumber
    ring
  rw [h10]
  exact h3.trans (add_le_add h7 h8)

theorem calm_norm (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (he : 81 * e ≤ 1 / 200000000) (h : Calm α₁ α₂ L m y₀ δ e σ U r V)
    (hc : c ∈ Win 2 (m - 1)) (ν : Fin 4) :
    1 - ‖stepMean L (blockWeight L) U r (pt y₀ c, ν)‖ ≤ slipNumber α₁ α₂ * e := by
  have h1 := calm_inner h₁ h₂ hL hNf h4 he h hc ν
  have h2 := real_inner_le_norm (stepMean L (blockWeight L) U r (pt y₀ c, ν))
    (quat (V (pt y₀ c, ν)))
  rw [norm_quat, mul_one] at h2
  linarith only [h1, h2]

/-- A link from a site of a block belongs to the cube of its coarse site. -/
theorem link_mem_cube (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {y : Site4D Nc} {z : Site4D Nf} (hz : (coarseOf L z : Site4D Nc) = y) (μ : Fin 4) :
    ((z, μ) : Link4D Nf) ∈ cubeLinks L y := by
  have hn : NearBlock L y z := ⟨fun _ ↦ 1, fun i ↦ by
    rw [hz]
    change y i + 1 = y i + ((1 : ℕ) : ZMod (Nc i))
    rw [Nat.cast_one]⟩
  obtain ⟨a, ha, rfl⟩ := exists_place hL hNf y hn
  refine (mem_cubeLinks hL hNf h4 y ha).mpr ?_
  have hmid : a ∈ midBlock L := mem_midBlock.mpr fun i ↦ by
    have h1 := coarse_place hL hNf y a i
    rw [hz] at h1
    have h2 : ((a i / L : ℕ) : ZMod (Nc i)) = ((1 : ℕ) : ZMod (Nc i)) := by
      rw [Nat.cast_one]
      linear_combination -h1
    have h3 : a i / L < 3 := (Nat.div_lt_iff_lt_mul hL).mpr (mem_sites.mp ha i)
    have h5 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
    have h6 := h4 i
    have h7 : a i / L = 1 := by
      rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le h3 ((by norm_num : 3 ≤ 4).trans h6)),
        Nat.mod_eq_of_lt (lt_of_lt_of_le (by norm_num : 1 < 4) h6)] at h5
    have h8 := (Nat.le_div_iff_mul_le hL).mp h7.ge
    have h9 := (Nat.div_lt_iff_lt_mul hL).mp (h7.trans_lt one_lt_two)
    rw [one_mul] at h8
    exact ⟨h8, h9⟩
  have h1 := ahead_mem_links hmid (ν := 0) (μ := μ) (j := 0) hL
  rwa [ahead_zero] at h1

/-- A fine site where links are exchanged lies in a block of the window. -/
theorem exists_win_of_part (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {z : Site4D Nf}
    (h : finePart κ L m y₀ b₀ z ≠ 0) :
    ∃ c ∈ Win 4 (m - 4), (coarseOf L z : Site4D Nc) = pt y₀ c := by
  have h1 := of_placePart_ne h
  have h2 : (coarseOf L z : Site4D Nc) = pt y₀ fun μ ↦ rel (blockBase L y₀) z μ / L :=
    funext fun μ ↦ by
      have h3 := coarseOf_pt hL hNf y₀ (rel (blockBase L y₀) z) μ
      rw [pt_rel] at h3
      exact h3
  refine ⟨fun μ ↦ rel (blockBase L y₀) z μ / L, mem_win.mpr fun μ ↦ ?_, h2⟩
  exact ⟨(Nat.le_div_iff_mul_le hL).mpr (h1 μ).1,
    le_sub_four ((Nat.div_lt_iff_lt_mul hL).mpr (h1 μ).2)⟩

end OnePair

/-! ## Section 4. Crude bounds of the differences of two pairs -/

section Crude

theorem sq_norm_sub_le_two (x y : ℍ) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans add_sq_le

/-- Two means near one coarse link gain little by the angle between them. -/
theorem meanGain_le {M₁ M₂ q : ℍ} {x : ℝ} (h₁ : ‖M₁‖ ≤ 1) (h₂ : ‖M₂‖ ≤ 1) (hq : ‖q‖ = 1)
    (g₁ : 1 - inner ℝ M₁ q ≤ x) (g₂ : 1 - inner ℝ M₂ q ≤ x) : meanGain M₁ M₂ ≤ 4 * x := by
  have one : ∀ M : ℍ, ‖M‖ ≤ 1 → 1 - inner ℝ M q ≤ x → ‖M - q‖ ^ 2 ≤ 2 * x := fun M hM hx ↦ by
    have h3 := pow_le_one₀ (n := 2) (norm_nonneg M) hM
    rw [norm_sub_sq_real, hq]
    linarith only [h3, hx]
  have h3 := sq_norm_sub_le_two (M₁ - q) (M₂ - q)
  rw [sub_sub_sub_cancel_right] at h3
  have h5 := sq_norm_sub_eq M₁ M₂
  have h6 := sq_nonneg (‖M₁‖ - ‖M₂‖)
  have h7 := one M₁ h₁ g₁
  have h8 := one M₂ h₂ g₂
  linarith only [h3, h5, h6, h7, h8]

theorem sqrt_le_three {A B X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : X ≤ 8 * (A + B)) :
    √X ≤ 3 * (√A + √B) := by
  have h1 := Real.sq_sqrt hA
  have h2 := Real.sq_sqrt hB
  have h3 := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
  refine Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)), ?_⟩
  have h5 : (3 * (√A + √B)) ^ 2 = 9 * √A ^ 2 + 18 * (√A * √B) + 9 * √B ^ 2 := by ring
  rw [h5, h1, h2]
  linarith only [hX, h3, hA, hB]

/-- The size of a difference, by the two sizes. -/
theorem diffSize_le_sizes (k : Pt) (u v : LinkField) :
    diffSize k u v ≤ 3 * (size k u + size k v) := by
  rw [size_eq_diffSize, size_eq_diffSize]
  unfold diffSize
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun μ _ ↦ sqrt_le_three (sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)
    (sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  have h1 := norm_sub_le (u μ a - 1) (v μ a - 1)
  rw [sub_sub_sub_cancel_right] at h1
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans add_pow_four_le

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- The differences of the plaquettes of a block, by the plaquettes of the two fields. -/
theorem blockGap_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (U₁ U₂ : Link4D Nf → SU2Group) (y : Site4D Nc) :
    blockGap L U₁ U₂ y ≤ 2 * (blockPlaq L U₁ y + blockPlaq L U₂ y) := by
  rw [← midDiff_eq hL hNf h4, blockPlaq_mid hL hNf h4, blockPlaq_mid hL hNf h4]
  unfold midDiff midPlaq
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun p _ ↦ sq_norm_sub_le_two _ _

end Crude

/-! ## Section 5. Two calm pairs near one another -/

section TwoPairs

variable {Nf Nc : Fin 4 → ℕ} {L J m : ℕ} {y₀ : Site4D Nc} {c : Pt} {α₁ α₂ δ e σ s : ℝ}
  {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)]

/-- **(5) `Pairs`.** TWO CALM PAIRS OVER ONE COARSE FIELD in one window, with the numbers that the
    estimates read: `e` bounds the energies, `σ` the sizes of the framed fields. -/
structure Pairs (α₁ α₂ : ℝ) (L J m : ℕ) (y₀ : Site4D Nc) (δ e σ : ℝ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) : Prop where
  a₁ : 0 < α₁
  a₂ : 0 < α₂
  side : L = 2 ^ J
  grid : ∀ μ, Nf μ = L * Nc μ
  room : ∀ μ, m + 4 ≤ Nc μ
  d0 : 0 ≤ δ
  e0 : 0 ≤ e
  e1 : 81 * e ≤ 1 / 200000000
  e2 : slipNumber α₁ α₂ * e ≤ 1 / 1024
  s1 : 192 * ((J : ℝ) + 1) * √σ ≤ 1
  s2 : σ + σ ≤ 1 / 2560
  first : Calm α₁ α₂ L m y₀ δ e σ U₁ r₁ V
  second : Calm α₁ α₂ L m y₀ δ e σ U₂ r₂ V

theorem pairs_side (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V) : 0 < L := by
  rw [P.side]
  exact Nat.two_pow_pos J

theorem pairs_four (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V) (μ : Fin 4) : 4 ≤ Nc μ :=
  (Nat.le_add_left 4 m).trans (P.room μ)

/-- The noises are small against one. -/
theorem pairs_noise (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V) : e / α₁ ≤ 1 / 1024 := by
  refine le_trans ?_ P.e2
  have h1 : slipNumber α₁ α₂ * e = e / α₁ + 132 * (87480 + 1 / α₂) * e := by
    unfold slipNumber
    ring
  rw [h1]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (by norm_num) (one_div_pos.mpr P.a₂).le)) P.e0)

/-- **(5) `siteGain`.** What the means of the four coarse links from a site gain. -/
def siteGain (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group) (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) : ℝ := ∑ ν, linkGain L U₁ U₂ r₁ r₂ y ν

/-- **(5) `stepBound`.** What bounds the difference of the framed fields of a coarse site, and the
    squares of the steps of the passages from it to its neighbours. -/
def stepBound (J L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) : ℝ :=
  128 * siteGain L U₁ U₂ r₁ r₂ y + 360000 * ((J : ℝ) + 1) ^ 2 *
    ∑ ν, (fieldDiff L U₁ U₂ r₁ r₂ y + fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D y ν))

theorem siteGain_nonneg (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    0 ≤ siteGain L U₁ U₂ r₁ r₂ y := sum_nonneg fun _ _ ↦ linkGain_nonneg _ _ _ _ _ _ _

theorem linkGain_le_siteGain (L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) (ν : Fin 4) :
    linkGain L U₁ U₂ r₁ r₂ y ν ≤ siteGain L U₁ U₂ r₁ r₂ y :=
  single_le_sum (f := fun ν ↦ linkGain L U₁ U₂ r₁ r₂ y ν)
    (fun _ _ ↦ linkGain_nonneg _ _ _ _ _ _ _) (mem_univ ν)

/-- The part of `stepBound` that belongs to one axis. -/
theorem step_le_stepBound (J L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) (ν : Fin 4) :
    128 * linkGain L U₁ U₂ r₁ r₂ y ν + 360000 * ((J : ℝ) + 1) ^ 2 *
        (fieldDiff L U₁ U₂ r₁ r₂ y + fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D y ν)) ≤
      stepBound J L U₁ U₂ r₁ r₂ y := by
  have h1 : fieldDiff L U₁ U₂ r₁ r₂ y + fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D y ν) ≤
      ∑ ν, (fieldDiff L U₁ U₂ r₁ r₂ y + fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D y ν)) :=
    single_le_sum (f := fun ν ↦ fieldDiff L U₁ U₂ r₁ r₂ y +
      fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D y ν))
        (fun _ _ ↦ add_nonneg (fieldDiff_nonneg _ _ _ _ _ _) (fieldDiff_nonneg _ _ _ _ _ _))
          (mem_univ ν)
  exact add_le_add (mul_le_mul_of_nonneg_left (linkGain_le_siteGain L U₁ U₂ r₁ r₂ y ν)
    (by norm_num)) (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (sq_nonneg _)))

theorem stepBound_nonneg (J L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    0 ≤ stepBound J L U₁ U₂ r₁ r₂ y :=
  add_nonneg (mul_nonneg (by norm_num) (siteGain_nonneg _ _ _ _ _ _))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sum_nonneg fun _ _ ↦
      add_nonneg (fieldDiff_nonneg _ _ _ _ _ _) (fieldDiff_nonneg _ _ _ _ _ _)))

theorem fieldDiff_le_stepBound (J L : ℕ) (U₁ U₂ : Link4D Nf → SU2Group)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    fieldDiff L U₁ U₂ r₁ r₂ y ≤ stepBound J L U₁ U₂ r₁ r₂ y := by
  refine le_trans ?_ (step_le_stepBound J L U₁ U₂ r₁ r₂ y 0)
  have h1 := fieldDiff_nonneg L U₁ U₂ r₁ r₂ y
  have h2 := fieldDiff_nonneg L U₁ U₂ r₁ r₂ (shiftSite4D y 0)
  have h3 := linkGain_nonneg L U₁ U₂ r₁ r₂ y 0
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h5 : (1 : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith only [hJ])
  have h6 := mul_le_mul_of_nonneg_right h5 (add_nonneg h1 h2)
  linarith only [h1, h2, h3, h6]

variable [∀ μ, NeZero (Nc μ)]

/-- **(5) `steps_at`.** The steps of the passages and the differences of the framed lines between
    two coarse sites of the window. -/
theorem steps_at (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V) (hc : c ∈ Win 2 (m - 2))
    (ν : Fin 4) :
    (∀ z, NearBlock L (pt y₀ c) z → NearBlock L (shiftSite4D (pt y₀ c) ν) z →
      ‖passage r₁ r₂ (shiftSite4D (pt y₀ c) ν, z) - passage r₁ r₂ (pt y₀ c, z)‖ ^ 2 ≤
        128 * linkGain L U₁ U₂ r₁ r₂ (pt y₀ c) ν + 360000 * ((J : ℝ) + 1) ^ 2 *
          (fieldDiff L U₁ U₂ r₁ r₂ (pt y₀ c) +
            fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D (pt y₀ c) ν))) ∧
      lineDiff L U₁ U₂ r₁ r₂ (pt y₀ c) ν ≤ 256 * linkGain L U₁ U₂ r₁ r₂ (pt y₀ c) ν +
        730000 * ((J : ℝ) + 1) ^ 2 * (fieldDiff L U₁ U₂ r₁ r₂ (pt y₀ c) +
          fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D (pt y₀ c) ν)) := by
  have hL := pairs_side P
  have h4 := pairs_four P
  have h1 := mem_win.mp hc 0
  have e1 : shiftSite4D (pt y₀ c) ν = pt y₀ (up c ν) := shift_pt _ _ _
  have c1 : c ∈ Win 2 (m - 1) := win_mono le_rfl (by omega) hc
  have c2 : up c ν ∈ Win 2 (m - 1) := win_mono le_rfl (by omega) (up_mem_win hc ν)
  have S₂ : √(size (cubeBox L) (framedField L U₁ r₁ (shiftSite4D (pt y₀ c) ν))) ≤ √σ := by
    rw [e1]
    exact Real.sqrt_le_sqrt (P.first.tame _ c2)
  exact transition_le P.side P.grid h4 (Real.sqrt_le_sqrt (P.second.tame c c1)) S₂ P.s1
    ((calm_norm P.a₁ P.a₂ hL P.grid h4 P.e1 P.first c1 ν).trans P.e2)
    ((calm_norm P.a₁ P.a₂ hL P.grid h4 P.e1 P.second c1 ν).trans P.e2)

/-- **(5) `nearPair_at`.** THE TWO PAIRS ARE NEAR one another at a coarse site where the sum of
    `stepBound` over the neighbours is small. -/
theorem nearPair_at (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V) (hc : c ∈ Win 4 (m - 4))
    (hs : nearSum 2 (stepBound J L U₁ U₂ r₁ r₂) (pt y₀ c) ≤ s ^ 2) (s0 : 0 ≤ s)
    (s1 : 32 * s ≤ 1) : NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) s := by
  have low : ∀ y', Within 2 (pt y₀ c) y' → stepBound J L U₁ U₂ r₁ r₂ y' ≤ s ^ 2 := fun y' hy' ↦
    (le_nearSum (fun y ↦ stepBound_nonneg J L U₁ U₂ r₁ r₂ y) hy').trans hs
  have h1 := mem_win.mp hc 0
  refine ⟨s0, s1, fun y' hy' ↦ (fieldDiff_le_stepBound J L U₁ U₂ r₁ r₂ y').trans (low y' hy'),
    fun y' ν hy' z hz hz' ↦ ?_⟩
  obtain ⟨c', hc', rfl, -⟩ := within_win (by norm_num) hc hy'
  have c1 : c' ∈ Win 2 (m - 2) := win_mono (by norm_num) (by omega) hc'
  have h2 := (steps_at P c1 ν).1 z hz hz'
  exact le_of_sq_le_sq ((h2.trans (step_le_stepBound J L U₁ U₂ r₁ r₂ _ ν)).trans (low _ hy')) s0

/-! ### The crude bounds -/

omit [∀ μ, NeZero (Nc μ)] in
theorem fieldDiff_at_le (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V)
    (hc : c ∈ Win 2 (m - 1)) : fieldDiff L U₁ U₂ r₁ r₂ (pt y₀ c) ≤ 6 * σ := by
  have h1 := diffSize_le_sizes (cubeBox L) (framedField L U₁ r₁ (pt y₀ c))
    (framedField L U₂ r₂ (pt y₀ c))
  have h2 := P.first.tame c hc
  have h3 := P.second.tame c hc
  unfold fieldDiff
  linarith only [h1, h2, h3]

theorem siteGain_at_le (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V)
    (hc : c ∈ Win 2 (m - 1)) :
    siteGain L U₁ U₂ r₁ r₂ (pt y₀ c) ≤ 16 * (slipNumber α₁ α₂ * e) := by
  have hL := pairs_side P
  have h4 := pairs_four P
  refine (sum_le_sum fun ν _ ↦ meanGain_le (norm_stepMean_le hL P.grid U₁ r₁ (pt y₀ c, ν))
    (norm_stepMean_le hL P.grid U₂ r₂ (pt y₀ c, ν)) (norm_quat (V (pt y₀ c, ν)))
      (calm_inner P.a₁ P.a₂ hL P.grid h4 P.e1 P.first hc ν)
        (calm_inner P.a₁ P.a₂ hL P.grid h4 P.e1 P.second hc ν)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem blockGap_at_le (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V)
    (hc : c ∈ Win 0 (m + 1)) : blockGap L U₁ U₂ (pt y₀ c) ≤ 4 * e := by
  have hL := pairs_side P
  have h1 := blockGap_le hL P.grid (pairs_four P) U₁ U₂ (pt y₀ c)
  have h2 := (parts_le P.a₁ P.a₂ hL (P.first.low c hc)).1
  have h3 := (parts_le P.a₁ P.a₂ hL (P.second.low c hc)).1
  linarith only [h1, h2, h3]

/-- **(5) `stepBound_at_le`.** The crude bound of `stepBound` at the coarse sites of the window. -/
theorem stepBound_at_le (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V)
    (hc : c ∈ Win 2 (m - 2)) : stepBound J L U₁ U₂ r₁ r₂ (pt y₀ c) ≤
      2048 * (slipNumber α₁ α₂ * e) + 17280000 * (((J : ℝ) + 1) ^ 2 * σ) := by
  have h1 := mem_win.mp hc 0
  have c1 : c ∈ Win 2 (m - 1) := win_mono le_rfl (by omega) hc
  have h2 := siteGain_at_le P c1
  have h3 : ∑ ν, (fieldDiff L U₁ U₂ r₁ r₂ (pt y₀ c) +
      fieldDiff L U₁ U₂ r₁ r₂ (shiftSite4D (pt y₀ c) ν)) ≤ 48 * σ := by
    refine (sum_le_sum fun ν _ ↦ ?_ : _ ≤ ∑ _ν : Fin 4, 12 * σ).trans (le_of_eq ?_)
    · have e1 : shiftSite4D (pt y₀ c) ν = pt y₀ (up c ν) := shift_pt _ _ _
      have c2 : up c ν ∈ Win 2 (m - 1) := win_mono le_rfl (by omega) (up_mem_win hc ν)
      have h5 := fieldDiff_at_le P c1
      have h6 := fieldDiff_at_le P c2
      rw [e1]
      linarith only [h5, h6]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have h5 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (by norm_num) (sq_nonneg _) : 0 ≤ 360000 * ((J : ℝ) + 1) ^ 2)
  have h6 : 360000 * ((J : ℝ) + 1) ^ 2 * (48 * σ) = 17280000 * (((J : ℝ) + 1) ^ 2 * σ) := by ring
  rw [h6] at h5
  unfold stepBound
  linarith only [h2, h5]

/-! ### The bound by what the exchange pays -/

omit [∀ μ, NeZero (Nc μ)] in
theorem sum_nearSites_eq (F : Site4D Nc → ℝ) (y : Site4D Nc) :
    ∑ a ∈ nearSites, F (pt (before y) a) = nearSum 1 F y := by
  have h : (before y : Site4D Nc) = fun μ ↦ y μ - ((1 : ℕ) : ZMod (Nc μ)) := funext fun μ ↦ by
    change y μ - 1 = y μ - ((1 : ℕ) : ZMod (Nc μ))
    rw [Nat.cast_one]
  rw [h]
  rfl

/-- One noise of the bound of `fieldDiff`, in numbers. -/
theorem noise_part_numbers {τ g l d d' N M j : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1 / 1024) (g0 : 0 ≤ g)
    (gN : g ≤ N) (j0 : 0 ≤ j) (hd : d ≤ M) (hd' : d' ≤ M)
    (hl : l ≤ 256 * g + 730000 * j * (d + d')) :
    4 * τ * l + 8 * g ≤ 9 * N + 5840000 * (τ * (j * M)) := by
  have h1 := mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) τ0 : 0 ≤ 4 * τ)
  have h2 : 4 * τ * (256 * g + 730000 * j * (d + d')) =
      1024 * (τ * g) + 2920000 * (τ * (j * (d + d'))) := by ring
  have h3 := mul_le_mul_of_nonneg_right τ1 g0
  have h5 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith only [hd, hd'] : d + d' ≤ 2 * M) j0) τ0
  have h6 : τ * (j * (2 * M)) = 2 * (τ * (j * M)) := by ring
  rw [h2] at h1
  rw [h6] at h5
  linarith only [h1, h3, h5, gN]

/-- **(5) `fieldDiff_at`.** THE DIFFERENCE OF THE FRAMED FIELDS AT A COARSE SITE of the window is
    paid by the differences of the plaquettes and by the gains of the means near the site, up to
    the closeness `s` times the energy, small parts of itself at the neighbours, and what the pairs
    can save. -/
theorem fieldDiff_at (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V) (hG : InGauge L r₁ r₂)
    (hc : c ∈ Win 4 (m - 4)) (hn : NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) s) :
    fieldDiff L U₁ U₂ r₁ r₂ (pt y₀ c) ≤ 640 * nearSum 1 (blockGap L U₁ U₂) (pt y₀ c) +
      212336640 * (e * s ^ 2) + 3840 * (α₁ / α₂) ^ 2 *
        (72 * nearSum 1 (siteGain L U₁ U₂ r₁ r₂) (pt y₀ c) + 46720000 * (e / α₁ *
          (((J : ℝ) + 1) ^ 2 * nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂) (pt y₀ c)))) +
            7464960 * (1 + α₁ / α₂) * (L : ℝ) ^ 4 * (δ * ((L : ℝ) ^ 2 / α₂)) := by
  have hL := pairs_side P
  have h4 := pairs_four P
  have h1 := mem_win.mp hc 0
  have c1 : c ∈ Win 2 (m - 2) := win_mono (by norm_num) (by omega) hc
  have c2 : c ∈ Win 2 (m - 1) := win_mono le_rfl (by omega) c1
  have hm : ∀ μ, m + 1 < Nc μ := fun μ ↦ lt_of_lt_of_le (by omega) (P.room μ)
  have one : ∀ μ, 1 ≤ c μ := fun μ ↦ le_trans (by norm_num) (mem_win.mp hc μ).1
  have e1 : ∀ ν, prev (pt y₀ c) ν = pt y₀ (dn c ν) := fun ν ↦ prev_pt y₀ one ν
  have c3 : ∀ ν, dn c ν ∈ Win 2 (m - 2) := fun ν ↦
    win_mono (by norm_num) (by omega) (dn_mem_win hc ν)
  have c5 : ∀ ν, dn c ν ∈ Win 2 (m - 1) := fun ν ↦ win_mono le_rfl (by omega) (c3 ν)
  have half : ∀ {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group},
      Calm α₁ α₂ L m y₀ δ e σ U r V → ∀ ν,
        1 / 2 ≤ ‖stepMean L (blockWeight L) U r (pt y₀ c, ν)‖ ∧
          1 / 2 ≤ ‖stepMean L (blockWeight L) U r (prev (pt y₀ c) ν, ν)‖ := fun p ν ↦ by
    have h2 := (calm_norm P.a₁ P.a₂ hL P.grid h4 P.e1 p c2 ν).trans P.e2
    have h3 := (calm_norm P.a₁ P.a₂ hL P.grid h4 P.e1 p (c5 ν) ν).trans P.e2
    rw [e1]
    constructor
    · linarith only [h2]
    · linarith only [h3]
  have hτ : ∀ ν, linkNoise L U₁ r₁ V (pt y₀ c) ν ≤ e / α₁ ∧
      linkNoise L U₁ r₁ V (prev (pt y₀ c) ν) ν ≤ e / α₁ := fun ν ↦ by
    rw [e1]
    exact ⟨(parts_le P.a₁ P.a₂ hL (P.first.low c (win_mono (Nat.zero_le _) (by omega) hc))).2.1 ν,
      (parts_le P.a₁ P.a₂ hL (P.first.low _ (win_mono (Nat.zero_le _) (by omega) (c3 ν)))).2.1 ν⟩
  have h2 := fieldDiff_le P.a₁ P.a₂ hL P.grid h4 P.d0
    ((add_le_add (P.first.tame c c2) (P.second.tame c c2)).trans P.s2)
    (fun r' hr ↦ siteCost_le_of_cannotSave hm P.first.save c2 hr)
    (fun r' hr ↦ siteCost_le_of_cannotSave hm P.second.save c2 hr) (half P.first) (half P.second) hτ
  -- the gaps
  have h3 := gapDiff_framed_le (U₁ := U₁) (U₂ := U₂) hL P.grid h4 (T := 32 * s) fun z hz ↦
    frames_near hG hn hz hz
  rw [sum_nearSites_eq (blockGap L U₁ U₂)] at h3
  have h5 : ∑ a ∈ nearSites, blockPlaq L U₂ (pt (before (pt y₀ c)) a) ≤ 81 * e := by
    refine (sum_le_sum fun a ha ↦ (parts_le P.a₁ P.a₂ hL (calm_near P.second (by norm_num)
      (Nat.sub_le m 4) hc _ (within_near _ ha))).1).trans (le_of_eq ?_)
    rw [sum_const, card_nearSites, nsmul_eq_mul]
    norm_num
  have h6 := mul_le_mul_of_nonneg_left h5
    (mul_nonneg (by norm_num) (sq_nonneg _) : 0 ≤ 8 * (32 * s) ^ 2)
  have h7 : 8 * (32 * s) ^ 2 * (81 * e) = 663552 * (e * s ^ 2) := by ring
  rw [h7] at h6
  -- the noises
  have τ0 : 0 ≤ e / α₁ := div_nonneg P.e0 P.a₁.le
  have j0 : (0 : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := sq_nonneg _
  have D0 := fun y ↦ fieldDiff_nonneg L U₁ U₂ r₁ r₂ y
  have G0 := fun y ↦ siteGain_nonneg L U₁ U₂ r₁ r₂ y
  have w0 : Within 1 (pt y₀ c) (pt y₀ c) := within_self 1 _
  have h8 : ∀ ν, noisePart L U₁ U₂ r₁ r₂ (e / α₁) (pt y₀ c) ν +
      noisePart L U₁ U₂ r₁ r₂ (e / α₁) (prev (pt y₀ c) ν) ν ≤
        18 * nearSum 1 (siteGain L U₁ U₂ r₁ r₂) (pt y₀ c) + 11680000 * (e / α₁ *
          (((J : ℝ) + 1) ^ 2 * nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂) (pt y₀ c))) := fun ν ↦ by
    have w1 := within_shift (pt y₀ c) ν
    have w2 := within_prev (pt y₀ c) ν
    have h9 := (steps_at P c1 ν).2
    have h10 := (steps_at P (c3 ν) ν).2
    rw [← e1, shift_prev] at h10
    have h11 := noise_part_numbers τ0 (pairs_noise P) (linkGain_nonneg L U₁ U₂ r₁ r₂ (pt y₀ c) ν)
      ((linkGain_le_siteGain L U₁ U₂ r₁ r₂ _ ν).trans (le_nearSum G0 w0)) j0 (le_nearSum D0 w0)
        (le_nearSum D0 w1) h9
    have h12 := noise_part_numbers τ0 (pairs_noise P)
      (linkGain_nonneg L U₁ U₂ r₁ r₂ (prev (pt y₀ c) ν) ν)
      ((linkGain_le_siteGain L U₁ U₂ r₁ r₂ _ ν).trans (le_nearSum G0 w2)) j0 (le_nearSum D0 w2)
        (le_nearSum D0 w0) h10
    unfold noisePart
    linarith only [h11, h12]
  have h13 : ∑ ν, (noisePart L U₁ U₂ r₁ r₂ (e / α₁) (pt y₀ c) ν +
      noisePart L U₁ U₂ r₁ r₂ (e / α₁) (prev (pt y₀ c) ν) ν) ≤
        72 * nearSum 1 (siteGain L U₁ U₂ r₁ r₂) (pt y₀ c) + 46720000 * (e / α₁ *
          (((J : ℝ) + 1) ^ 2 * nearSum 1 (fieldDiff L U₁ U₂ r₁ r₂) (pt y₀ c))) := by
    refine (sum_le_sum fun ν _ ↦ h8 ν).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h14 := mul_le_mul_of_nonneg_left h13
    (mul_nonneg (by norm_num) (sq_nonneg _) : 0 ≤ 3840 * (α₁ / α₂) ^ 2)
  linarith only [h2, h3, h6, h14]

end TwoPairs

/-! ## Section 6. The exchange at one coarse site -/

section Exchange

variable {Nf Nc : Fin 4 → ℕ} {L J m : ℕ} {y₀ y : Site4D Nc} {b₀ c : Pt} {α₁ α₂ δ e σ s s₁ κ : ℝ}
  {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group}

/-- The number in front of the energy in the smallness of the parts of a pair at one site. -/
def partNumber (α₁ α₂ : ℝ) : ℝ := 1 + 1 / α₁ + (87480 + 1 / α₂)

theorem ahead_mem_cube {a : Pt} (ha : a ∈ midBlock L) (ν : Fin 4) :
    ahead a ν L ∈ sites (cubeBox L) := mem_sites.mpr fun i ↦ by
  have h := mem_midBlock.mp ha i
  change ahead a ν L i < 3 * L
  by_cases hi : i = ν
  · have e1 : ahead a ν L i = a i + L := by
      rw [hi]
      exact Function.update_self _ _ _
    rw [e1]
    omega
  · have e1 : ahead a ν L i = a i := Function.update_of_ne hi _ _
    rw [e1]
    omega

theorem weight_le_quarter (f : ℝ) : f * (1 - f) ≤ 1 / 4 := by
  have h1 := sq_nonneg (f - 1 / 2)
  have h2 : f * (1 - f) = 1 / 4 - (f - 1 / 2) ^ 2 := by ring
  linarith only [h1, h2]

/-- The error of the plaquettes of one block, in numbers. -/
theorem block_numbers {w t κ p : ℝ} (w1 : w ≤ 1 / 4) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2)
    (k0 : 0 ≤ κ) (k1 : κ ≤ 1 / 2) (hp : p ≤ 10368 * (w * t ^ 2 * (1 + κ + t))) :
    p ≤ 5184 * t ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right w1 (sq_nonneg t)
  have h2 := mul_le_mul h1 (by linarith only [t1, k1] : 1 + κ + t ≤ 2)
    (by linarith only [t0, k0]) (mul_nonneg (by norm_num) (sq_nonneg t))
  linarith only [hp, h2]

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- The links of two near pairs, in the letters of the cube. -/
theorem links_box_near (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hG : InGauge L r₁ r₂) (h : NearPair L U₁ U₂ r₁ r₂ y s) :
    ∑ i ∈ allLinks (cubeBox L), ‖boxField L y U₁ i.1 i.2 - boxField L y U₂ i.1 i.2‖ ^ 4 ≤
      (500 * s) ^ 4 := by
  refine le_trans (le_of_eq ?_) (links_near hL hNf h4 hG h)
  rw [sum_allLinks (cubeBox L) fun i ↦ ‖boxField L y U₁ i.1 i.2 - boxField L y U₂ i.1 i.2‖ ^ 4,
    sum_cubeLinks hL hNf h4 y]
  rfl

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The framed links of two near pairs, in the letters of the cube. -/
theorem framed_box_near (h : NearPair L U₁ U₂ r₁ r₂ y s) :
    ∑ i ∈ allLinks (cubeBox L), ‖turn (boxFrame L y r₁ y) (boxField L y U₁) i.1 i.2 -
      turn (boxFrame L y r₂ y) (boxField L y U₂) i.1 i.2‖ ^ 4 ≤ (500 * s) ^ 4 := by
  have h1 := h.field y (within_self 2 y)
  have h0 := h.s0
  have h2 : √(diffSize (cubeBox L) (framedField L U₁ r₁ y) (framedField L U₂ r₂ y)) ≤ s :=
    Real.sqrt_le_iff.mpr ⟨h0, h1⟩
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (h2.trans (by linarith only [h0] : s ≤ 500 * s)) 4
  exact (sum_four_le_diffSize (cubeBox L) (framedField L U₁ r₁ y) (framedField L U₂ r₂ y)).trans h3

/-- Where parts of the links are exchanged, the links of the two pairs are near. -/
theorem parts_or_near (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V) (hG : InGauge L r₁ r₂)
    (hn : ∀ c ∈ Win 4 (m - 4), NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) s₁) (hs₁ : 500 * s₁ ≤ 1 / 2)
    (l : Link4D Nf) :
    finePart κ L m y₀ b₀ l.1 = 0 ∨ ‖quat (U₁ l) - quat (U₂ l)‖ ≤ 1 := by
  by_cases h : finePart κ L m y₀ b₀ l.1 = 0
  · exact Or.inl h
  · obtain ⟨c', hc', e1⟩ := exists_win_of_part (pairs_side P) P.grid h
    have h2 := hn c' hc'
    have hl : (l.1, l.2) ∈ cubeLinks L (pt y₀ c') :=
      link_mem_cube (pairs_side P) P.grid (pairs_four P) e1 l.2
    have h3 := (single_le_sum (f := fun l ↦ ‖quat (U₁ l) - quat (U₂ l)‖ ^ 4)
      (fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) hl).trans
        (links_near (pairs_side P) P.grid (pairs_four P) hG h2)
    have h5 := (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by norm_num) h2.s0)
      four_ne_zero).mp h3
    exact Or.inr (h5.trans (hs₁.trans (by norm_num)))

/-- **(6) `swapped_energy_le`.** The energies of the two new fields in the cube of a coarse site
    stay small. -/
theorem swapped_energy_le (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V) (hJ : 2 ≤ L)
    (k0 : 0 < κ) (k1 : κ ≤ 1 / 2) (hG : InGauge L r₁ r₂)
    (hn : ∀ c ∈ Win 4 (m - 4), NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) s₁) (hs₁ : 500 * s₁ ≤ 1 / 2)
    (hc : c ∈ Win 6 (m - 6)) :
    energy (cubeBox L) (boxField L (pt y₀ c) (swapField (finePart κ L m y₀ b₀) U₁ U₂)) ≤
        162 * e + 419904 * (500 * s₁) ^ 2 ∧
      energy (cubeBox L) (boxField L (pt y₀ c) (swapField (finePart κ L m y₀ b₀) U₂ U₁)) ≤
        162 * e + 419904 * (500 * s₁) ^ 2 := by
  have hL := pairs_side P
  have h4 := pairs_four P
  have k2 : κ ≤ 1 := k1.trans (by norm_num)
  have h1 := mem_win.mp hc 0
  have p0 : ∀ z : Site4D Nf, 0 ≤ finePart κ L m y₀ b₀ z := fun z ↦ (placePart_bounds k0 k2 hL _).1
  have p1 : ∀ z : Site4D Nf, finePart κ L m y₀ b₀ z ≤ 1 := fun z ↦
    (placePart_bounds k0 k2 hL _).2.trans (by norm_num)
  have e1 : e ≤ 1 ^ 2 := by
    have h2 := P.e1
    linarith only [h2]
  have one : ∀ a ∈ nearSites,
      blockPlaq L (swapField (finePart κ L m y₀ b₀) U₁ U₂) (pt (before (pt y₀ c)) a) ≤
          2 * e + 5184 * (500 * s₁) ^ 2 ∧
        blockPlaq L (swapField (finePart κ L m y₀ b₀) U₂ U₁) (pt (before (pt y₀ c)) a) ≤
          2 * e + 5184 * (500 * s₁) ^ 2 := fun a ha ↦ by
    obtain ⟨c', hc', h2, -⟩ := within_win (by norm_num) hc (within_near (pt y₀ c) ha)
    rw [h2]
    have c1 : c' ∈ Win 5 (m - 5) := win_mono (by norm_num) (by omega) hc'
    have c2 : c' ∈ Win 4 (m - 4) := win_mono (by norm_num) (by omega) c1
    have c3 : c' ∈ Win 0 (m + 1) := win_mono (by norm_num) (by omega) c1
    have q₁ := (parts_le P.a₁ P.a₂ hL (P.first.low c' c3)).1
    have q₂ := (parts_le P.a₁ P.a₂ hL (P.second.low c' c3)).1
    have hN := hn c' c2
    have t0 : 0 ≤ 500 * s₁ := mul_nonneg (by norm_num) hN.s0
    have h3 := swap_plaq_le hJ P.grid h4 (pt y₀ c') p0 p1
      (slow_of_win k0 k1 hL P.grid P.room y₀ b₀ c1) t0 hs₁ zero_le_one
        (parts_or_near P hG hn hs₁) (links_box_near hL P.grid h4 hG hN) (q₁.trans e1) (q₂.trans e1)
    have b1 := placePart_bounds (m := m) (b₀ := b₀) k0 k2 hL fun μ ↦ L * rel y₀ (pt y₀ c') μ
    have w0 := weight_nonneg b1.1 (b1.2.trans (by norm_num))
    have h5 := block_numbers
      (weight_le_quarter (placePart κ L m b₀ fun μ ↦ L * rel y₀ (pt y₀ c') μ)) t0 hs₁ k0.le k1
      le_rfl
    have h6 : 0 ≤ midDiff L (boxField L (pt y₀ c') U₁) (boxField L (pt y₀ c') U₂) :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have h7 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) w0) h6
    have h8 := blockPlaq_nonneg L (swapField (finePart κ L m y₀ b₀) U₁ U₂) (pt y₀ c')
    have h9 := blockPlaq_nonneg L (swapField (finePart κ L m y₀ b₀) U₂ U₁) (pt y₀ c')
    unfold coarsePart at h3
    constructor
    · linarith only [h3, h5, h7, h9, q₁, q₂]
    · linarith only [h3, h5, h7, h8, q₁, q₂]
  have h2 : ∑ _a ∈ nearSites, (2 * e + 5184 * (500 * s₁) ^ 2) =
      162 * e + 419904 * (500 * s₁) ^ 2 := by
    rw [sum_const, card_nearSites, nsmul_eq_mul]
    push_cast
    ring
  rw [← h2]
  exact ⟨(energy_box_le hL P.grid h4 _ _).trans (sum_le_sum fun a ha ↦ (one a ha).1),
    (energy_box_le hL P.grid h4 _ _).trans (sum_le_sum fun a ha ↦ (one a ha).2)⟩

/-- The parts of one calm pair at a coarse site, by one number. -/
theorem parts_at (a₁ : 0 < α₁) (a₂ : 0 < α₂) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (e0 : 0 ≤ e) (e1 : 81 * e ≤ 1 / 200000000)
    {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group}
    (h : Calm α₁ α₂ L m y₀ δ e σ U r V) (hc : c ∈ Win 6 (m - 6)) :
    blockPlaq L U (pt y₀ c) ≤ partNumber α₁ α₂ * e ∧
      (∀ ν, noise (stepMean L (blockWeight L) U r (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))) ≤
        partNumber α₁ α₂ * e) ∧
      cornerEnergy (cubeLinks L) U r (pt y₀ c) ≤ partNumber α₁ α₂ * e * (L : ℝ) ^ 2 := by
  have n1 := calm_near h (by norm_num) (Nat.sub_le m 6) hc
  obtain ⟨h1, h2, -⟩ := parts_le a₁ a₂ hL (n1 _ (within_self 1 _))
  have h3 := corner_le_of_near a₁ a₂ hL hNf h4 e1 n1
  have h5 : partNumber α₁ α₂ * e = e + e / α₁ + (87480 + 1 / α₂) * e := by
    unfold partNumber
    ring
  have h6 : 0 ≤ e / α₁ := div_nonneg e0 a₁.le
  have h7 : 0 ≤ (87480 + 1 / α₂) * e :=
    mul_nonneg (add_nonneg (by norm_num) (one_div_pos.mpr a₂).le) e0
  rw [h5]
  refine ⟨by linarith only [h1, h6, h7], fun ν ↦ (h2 ν).trans (by linarith only [e0, h7]),
    h3.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  linarith only [e0, h6]

/-- **(6) `exchange_at`.** THE EXCHANGE AT ONE COARSE SITE of the window: two calm pairs, near one
    another there, exchange the parts of the window and lose half of the weight times what their
    difference pays, up to an error of the third order in the small numbers. -/
theorem exchange_at (P : Pairs α₁ α₂ L J m y₀ δ e σ U₁ U₂ r₁ r₂ V) (hJ : 2 ≤ L)
    (k0 : 0 < κ) (k1 : κ ≤ 1 / 2) (hG : InGauge L r₁ r₂)
    (hn : ∀ c ∈ Win 4 (m - 4), NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) s₁) (hs₁ : 500 * s₁ ≤ 1 / 2)
    (q1 : partNumber α₁ α₂ * e ≤ 1)
    (hE : 162 * e + 419904 * (500 * s₁) ^ 2 ≤ 1 / 100000000) (hc : c ∈ Win 6 (m - 6))
    (h : NearPair L U₁ U₂ r₁ r₂ (pt y₀ c) s) (hs : s ≤ s₁) :
    siteEnergy α₁ α₂ L (swapField (finePart κ L m y₀ b₀) U₁ U₂)
        (swapFrames (coarsePart κ L m y₀ b₀) r₁ r₂) V (pt y₀ c) +
      siteEnergy α₁ α₂ L (swapField (finePart κ L m y₀ b₀) U₂ U₁)
        (swapFrames (coarsePart κ L m y₀ b₀) r₂ r₁) V (pt y₀ c) +
        1 / 2 * swapWeight κ L m y₀ b₀ c * (blockGap L U₁ U₂ (pt y₀ c) +
          α₁ * siteGain L U₁ U₂ r₁ r₂ (pt y₀ c)) ≤
      siteEnergy α₁ α₂ L U₁ r₁ V (pt y₀ c) + siteEnergy α₁ α₂ L U₂ r₂ V (pt y₀ c) +
        (10368 + 24000 * α₁ + 600000 * α₂) * (swapWeight κ L m y₀ b₀ c * (500 * s) ^ 2 *
          (√(partNumber α₁ α₂ * e) + κ + 500 * s)) := by
  have hL := pairs_side P
  have h4 := pairs_four P
  have k2 : κ ≤ 1 := k1.trans (by norm_num)
  have h1 := mem_win.mp hc 0
  have c1 : c ∈ Win 5 (m - 5) := win_mono (by norm_num) (by omega) hc
  have c2 : c ∈ Win 2 (m - 1) := win_mono (by norm_num) (by omega) hc
  have s0 := h.s0
  have t0 : 0 ≤ 500 * s := mul_nonneg (by norm_num) s0
  have t1 : 500 * s ≤ 1 / 2 := by linarith only [hs, hs₁]
  have p0 : ∀ z : Site4D Nf, 0 ≤ finePart κ L m y₀ b₀ z := fun z ↦ (placePart_bounds k0 k2 hL _).1
  have p1 : ∀ z : Site4D Nf, finePart κ L m y₀ b₀ z ≤ 1 := fun z ↦
    (placePart_bounds k0 k2 hL _).2.trans (by norm_num)
  have n0 : 0 ≤ partNumber α₁ α₂ * e := mul_nonneg (add_nonneg (add_nonneg zero_le_one
    (one_div_pos.mpr P.a₁).le) (add_nonneg (by norm_num) (one_div_pos.mpr P.a₂).le)) P.e0
  have hq := Real.sq_sqrt n0
  obtain ⟨a1, a2, a3⟩ := parts_at P.a₁ P.a₂ hL P.grid h4 P.e0 P.e1 P.first hc
  obtain ⟨b1, b2, b3⟩ := parts_at P.a₁ P.a₂ hL P.grid h4 P.e0 P.e1 P.second hc
  rw [← hq] at a1 a3 b1 b3
  have half : ∀ {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group},
      Calm α₁ α₂ L m y₀ δ e σ U r V → ∀ ν, 1 / 2 ≤
        inner ℝ (stepMean L (blockWeight L) U r (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))) :=
    fun p ν ↦ by
      have h2 := (calm_inner P.a₁ P.a₂ hL P.grid h4 P.e1 p c2 ν).trans P.e2
      linarith only [h2]
  have g1 : ∀ a ∈ sites (cubeBox L), ‖boxFrame L (pt y₀ c) r₁ (pt y₀ c) a -
      boxFrame L (pt y₀ c) r₂ (pt y₀ c) a‖ ≤ 500 * s := fun a ha ↦ by
    have hz := near_place hL P.grid (pt y₀ c) ha
    exact (frames_near hG h hz hz).trans (by linarith only [s0])
  have g2 : ∀ ν, ∀ a ∈ midBlock L,
      ‖boxFrame L (pt y₀ c) r₁ (shiftSite4D (pt y₀ c) ν) (ahead a ν L) -
        boxFrame L (pt y₀ c) r₂ (shiftSite4D (pt y₀ c) ν) (ahead a ν L)‖ ≤ 500 * s :=
    fun ν a ha ↦ by
      have hz := near_place hL P.grid (pt y₀ c) (ahead_mem_cube ha ν)
      have hz' := near_place hL P.grid (shiftSite4D (pt y₀ c) ν) (mid_mem_sites ha)
      rw [place_shift P.grid] at hz'
      exact (frames_near hG h hz hz').trans (by linarith only [s0])
  obtain ⟨E₁, E₂⟩ := swapped_energy_le (b₀ := b₀) P hJ k0 k1 hG hn hs₁ hc
  have h9 := swap_energy_le P.a₁.le P.a₂.le hJ P.grid h4 (pt y₀ c) V p0 p1
    (slow_of_win k0 k1 hL P.grid P.room y₀ b₀ c1) t0 t1 (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr q1) (parts_or_near P hG hn hs₁) g1 g2
        (links_box_near hL P.grid h4 hG h) (framed_box_near h) a1 b1
          (fun ν ↦ (a2 ν).trans hq.ge) (fun ν ↦ (b2 ν).trans hq.ge) (half P.first) (half P.second)
            a3 b3 (E₁.trans hE) (E₂.trans hE)
  have e5 : pairGain α₁ L U₁ U₂ r₁ r₂ (pt y₀ c) = blockGap L U₁ U₂ (pt y₀ c) +
      α₁ * siteGain L U₁ U₂ r₁ r₂ (pt y₀ c) := by
    unfold pairGain
    rw [midDiff_eq hL P.grid h4]
    rfl
  rw [e5] at h9
  exact h9

end Exchange

end

end Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D
