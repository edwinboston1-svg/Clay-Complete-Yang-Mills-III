/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D
import Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D
import Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D
/-!
# The parts of a window of a block step are data for the exchange over an action

Namespace `Aperanton.ThePartsOfAWindowOfABlockStepAreDataForTheExchangeOverAnAction4D`.

## What it binds

Two pairs of a fine SU(2) field and frames in a window of one framed block step of side `L`, near
one another in one gauge (`Ready`, set 1222ro), and the parts that they exchange: `finePart`, one
half at the coarse place `c₀`, slowly falling away from it, zero at the wall of the window (root
3103). A cell of side `l` with `4 l ≤ L`.

## What it proves

1. `heightSet x₀ lo hi`: the sites with heights between `lo` and `hi` over a corner; `rel_close`,
   `close_heightSet`: a step to a close site moves the heights by at most `2 l`;
   `card_heightSet_le`: at most `hi ^ 4` sites.
2. `abs_part_close_le`: THE PARTS OF TWO CLOSE SITES differ by at most `κ l / (2 L)` of the part.
   `part_near_wall`: near the wall the part is at most half of `decay ^ (L R)`.
3. `linkSize`, `squareSize`: THE SIZES OF THE TWO FIELDS NEAR A SITE, from the fourth powers of the
   differences of the links and from the squares of the plaquettes near it, with a positive number
   `ξ` added to the square of the first.
4. `closeLinks_cube`, `sum_near_squares_le`: the links and the plaquettes near a site of a coarse
   site lie in its cube, so their sums are at most those of root 3063 and the energies near it.
5. `sizes_outer`: the sizes at every site of the window are at most the crude closeness and the
   energy.
6. `parts_data`: THE PARTS OF THE WINDOW ARE DATA FOR THE EXCHANGE (`PartsData`, set 1222uj), with
   three nested sets of sites: the deep ones, the inner ones, and the outer ones that also hold the
   neighbours.

## The proof

A close site changes the distance to `c₀` by at most `8 l` steps, and `(1 - x) ^ n ≥ 1 - n x` bounds
the change of a power of the rate of decay. The size of the links at a site is the root of the root
of the sum of the fourth powers plus `ξ`: it bounds each link, it is positive, and its square is
summed over a block by the inequality of Cauchy and Schwarz. With `ξ = decay ^ (L R)` the added
number is a term of the wall.

## The row

The exchange over the action of a level reads a weight, a slope and two sizes at each site. This
module gives them for the parts of a window from the closeness of two pairs that cannot save.

## The constants at the values the hypotheses force

The conditions `κ ≤ T₀`, `9 √e ≤ T₀ / 4`, `(500 s₁) ^ 2 ≤ T₀ / 4` ask the slope of the parts, the
energy and the crude closeness to be small against the number `T₀` of the action, an inverse power
of the logarithm of `L`. The slope at an inner site is `κ l / (2 L)`: a small multiple of `1 / L`.

## The controls

Equal fields: the links have the size `√ξ`, the wall alone. Parts that are constant: the slope is
zero. The forged claim leaves the added number `ξ` out of the size of the links.

## The field it works towards

Two pairs that cannot save over the action of a level are one in one gauge, and with it the exchange
of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`rel_close`; `heightSet`; `mem_heightSet`; `close_heightSet`; `heightSet_mono`; `card_heightSet_le`;
`abs_part_close_le`; `window_heights`; `exists_height_block`; `finePart_mem`; `mem_of_finePart_ne`;
`part_near_wall`; `closeLinks`; `mem_closeLinks`; `linkFour`; `linkFour_nonneg`; `linkSize`;
`sq_linkSize`; `linkSize_pos`; `link_le_linkSize`; `squareSum`; `squareSum_nonneg`; `squareSize`;
`square_le_squareSize`; `nearBlock_of_heights`; `nearBlock_close`; `closeLinks_cube`;
`sum_near_squares_le`; `innerSet`; `outerSet`; `deepSet`; `siteWeight`; `siteSlope`; `sizes_outer`;
`slope_le`; `parts_data`.

## The domain of the statements

Coarse tori in four dimensions with `m + 4` sites a side at least, `m ≥ 14`, fine tori of `L` times
the side, `L = 2 ^ J`, every cell with `4 l ≤ L`, SU(2).
-/

set_option autoImplicit false

namespace Aperanton.ThePartsOfAWindowOfABlockStepAreDataForTheExchangeOverAnAction4D



noncomputable section

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom pt
  rel)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf
  NearBlock cubeLinks)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (blockBase
  coarseOf_pt)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (blockPlaq
  siteEnergy rel_lt pt_rel)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.LinkFieldsOnABox4D (Pt sites)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
open Aperanton.SwappingAPartOfOnePairIntoTheOtherLowersTheEnergyOfACoarseSiteOfABlockStep4D
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D
open Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
open Aperanton.TwoPairsThatCannotSaveInAWindowExchangePartsAndTheWallsCostLittle4D
open Aperanton.TheExchangeOfTwoNearPairsAtTheCoarseSitesOfAWindowOfABlockStep4D
open Aperanton.TwoPairsThatCannotSaveInAWindowOfABlockStepAreOneInOneGauge4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev)
open Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D
  (sum_cells_eq)
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D (Close)
open Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D (nearLinks siteSize)
open Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D

/-! ## Section 1. The heights of the sites above a corner of a window -/

section Heights

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {l lo hi : ℕ} {x₀ z y : Site4D N}

/-- **(1) `rel_close`.** The heights of two near sites above a corner differ by at most `2 l`, if
    the first site keeps this distance from the walls. -/
theorem rel_close (h : Close l z y) {κ : Fin 4} (h1 : 2 * l ≤ rel x₀ z κ)
    (h2 : rel x₀ z κ + 2 * l < N κ) :
    rel x₀ z κ ≤ rel x₀ y κ + 2 * l ∧ rel x₀ y κ ≤ rel x₀ z κ + 2 * l := by
  have e0 : (((rel x₀ z κ : ℕ)) : ZMod (N κ)) = z κ - x₀ κ := ZMod.natCast_zmod_val (z κ - x₀ κ)
  obtain ⟨k, hk, h3 | h3⟩ := h κ
  · have e1 : rel x₀ y κ = rel x₀ z κ + k := by
      have e2 : y κ - x₀ κ = ((rel x₀ z κ + k : ℕ) : ZMod (N κ)) := by
        rw [Nat.cast_add, e0, h3]
        ring
      change (y κ - x₀ κ).val = _
      rw [e2]
      exact ZMod.val_natCast_of_lt (by omega)
    omega
  · have e1 : rel x₀ y κ = rel x₀ z κ - k := by
      have e2 : y κ - x₀ κ = ((rel x₀ z κ - k : ℕ) : ZMod (N κ)) := by
        rw [Nat.cast_sub (by omega), e0, h3]
        ring
      change (y κ - x₀ κ).val = _
      rw [e2]
      exact ZMod.val_natCast_of_lt (by omega)
    omega

/-- **(1) `heightSet`.** The sites whose heights above a corner lie between two numbers on every
    axis. -/
def heightSet (x₀ : Site4D N) (lo hi : ℕ) : Finset (Site4D N) :=
  univ.filter fun z ↦ ∀ μ, lo ≤ rel x₀ z μ ∧ rel x₀ z μ < hi

theorem mem_heightSet : z ∈ heightSet x₀ lo hi ↔ ∀ μ, lo ≤ rel x₀ z μ ∧ rel x₀ z μ < hi := by
  unfold heightSet
  exact mem_filter.trans (and_iff_right (mem_univ z))

/-- The sites near those of a set of heights. -/
theorem close_heightSet (hz : z ∈ heightSet x₀ lo hi) (h : Close l z y) (h1 : 2 * l ≤ lo)
    (h2 : ∀ κ, hi + 2 * l ≤ N κ) : y ∈ heightSet x₀ (lo - 2 * l) (hi + 2 * l) :=
  mem_heightSet.mpr fun κ ↦ by
    have h3 := mem_heightSet.mp hz κ
    have h4 := h2 κ
    have h5 := rel_close (x₀ := x₀) h (κ := κ) (by omega) (by omega)
    omega

theorem heightSet_mono {lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    heightSet x₀ lo hi ⊆ heightSet x₀ lo' hi' := fun _ hz ↦
  mem_heightSet.mpr fun μ ↦
    ⟨h1.trans (mem_heightSet.mp hz μ).1, (mem_heightSet.mp hz μ).2.trans_le h2⟩

/-- The number of the sites of a set of heights. -/
theorem card_heightSet_le (x₀ : Site4D N) (lo hi : ℕ) : (heightSet x₀ lo hi).card ≤ hi ^ 4 := by
  have h1 : (heightSet x₀ lo hi).card ≤ (Fintype.piFinset fun _ : Fin 4 ↦ range hi).card := by
    refine card_le_card_of_injOn (rel x₀) (fun z hz ↦ ?_) fun z _ z' _ h ↦ ?_
    · exact mem_coe.mpr (Fintype.mem_piFinset.mpr fun μ ↦
        mem_range.mpr (mem_heightSet.mp (mem_coe.mp hz) μ).2)
    · rw [← pt_rel x₀ z, h, pt_rel]
  refine h1.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]

end Heights

/-! ## Section 2. The parts of a window at near sites -/

section PartsNear

/-- **(2) `abs_part_close_le`.** The parts of two places of the window at most `2 l` steps apart on
    every axis differ by at most `κ l / (2 L)` of the part. -/
theorem abs_part_close_le {κ : ℝ} {L m l : ℕ} {b₀ a a' : Pt} (k0 : 0 < κ) (k1 : κ ≤ 1)
    (hL : 0 < L) (hl : 4 * l ≤ L) (h : ∀ μ, 4 * L ≤ a μ ∧ a μ < (m - 3) * L)
    (h' : ∀ μ, 4 * L ≤ a' μ ∧ a' μ < (m - 3) * L)
    (hd : ∀ i, a i ≤ a' i + 2 * l ∧ a' i ≤ a i + 2 * l) :
    |placePart κ L m b₀ a' - placePart κ L m b₀ a| ≤ κ * l / (2 * L) * placePart κ L m b₀ a := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hl' : (4 : ℝ) * l ≤ L := by exact_mod_cast hl
  obtain ⟨q0, q1, -, -⟩ := decay_facts k0 k1 hL
  have h0 : κ / (32 * L) < 1 := by
    have h2 := q0
    unfold decay at h2
    linarith only [h2]
  have h1 : 1 - κ * l / (4 * L) ≤ decay κ L ^ (8 * l) := by
    have h2 := one_add_mul_le_pow (a := -(κ / (32 * L))) (by linarith only [h0]) (8 * l)
    have e : 1 + ((8 * l : ℕ) : ℝ) * -(κ / (32 * L)) = 1 - κ * l / (4 * L) := by
      push_cast
      ring
    rw [e, ← sub_eq_add_neg] at h2
    exact h2
  have h3 : κ * l / (4 * L) ≤ 1 / 2 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hL')]
    have h5 : κ * l ≤ 1 * l := mul_le_mul_of_nonneg_right k1 (Nat.cast_nonneg l)
    linarith only [h5, hl', hL', (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have d1 : far a a' ≤ 4 * (2 * l) := far_le hd
  have d2 := far_le_add a a' b₀
  have d3 := far_le_add a' a b₀
  rw [far_comm a' a] at d3
  have h5 := abs_pow_sub_le q0 q1 h1 h3 (d := far a b₀) (d' := far a' b₀) (by omega) (by omega)
  rw [placePart_of_mem h, placePart_of_mem h']
  have h6 : 1 / 2 * decay κ L ^ far a' b₀ - 1 / 2 * decay κ L ^ far a b₀ =
      1 / 2 * (decay κ L ^ far a' b₀ - decay κ L ^ far a b₀) := by ring
  rw [h6, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (mul_le_mul_of_nonneg_left h5 (by norm_num)).trans (le_of_eq ?_)
  ring

/-- The numbers of the window on one axis. -/
theorem window_heights {L m n N : ℕ} (hN : N = L * n) (hm : m + 4 ≤ n) (h14 : 14 ≤ m) :
    (m - 3) * L = L * (m - 7) + 4 * L ∧ L * (m - 4) = L * (m - 7) + 3 * L ∧
      L * (m - 7) + 11 * L ≤ N ∧ 7 * L ≤ L * (m - 7) := by
  have e1 : m - 3 = m - 7 + 4 := by omega
  have e2 : m - 4 = m - 7 + 3 := by omega
  have h1 := Nat.mul_le_mul_left L (show m - 7 + 11 ≤ n by omega)
  have h2 := Nat.mul_le_mul_left L (show 7 ≤ m - 7 by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, Nat.add_mul, Nat.mul_comm]
  · rw [e2, Nat.mul_add, Nat.mul_comm L 3]
  · rw [hN]
    rw [Nat.mul_add] at h1
    omega
  · omega

/-- A height near the window belongs to a block of the window, up to `2 l`. -/
theorem exists_height_block {L m l a : ℕ} (hL : 0 < L) (h8 : 8 ≤ m) (h1 : 4 * L ≤ a + 2 * l)
    (h2 : a < L * (m - 4) + L + 2 * l) :
    ∃ n, (4 ≤ n ∧ n ≤ m - 4) ∧ L * n ≤ a + 2 * l ∧ a < L * n + L + 2 * l := by
  have e := Nat.div_add_mod a L
  have r := Nat.mod_lt a hL
  rcases Nat.lt_or_ge (a / L) 4 with h | h
  · refine ⟨4, ⟨le_rfl, by omega⟩, by omega, ?_⟩
    have h3 := Nat.mul_le_mul_left L (Nat.le_of_lt_succ h : a / L ≤ 3)
    omega
  · rcases Nat.lt_or_ge (m - 4) (a / L) with h' | h'
    · refine ⟨m - 4, ⟨by omega, le_rfl⟩, ?_, by omega⟩
      have h3 := Nat.mul_le_mul_left L h'.le
      omega
    · exact ⟨a / L, ⟨h, h'⟩, by omega, by omega⟩

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {L m l R : ℕ} {κ : ℝ} {y₀ : Site4D Nc}
  {b₀ c c₀ : Pt} {z y : Site4D Nf}

theorem finePart_mem (h : z ∈ heightSet (blockBase L y₀) (4 * L) ((m - 3) * L)) :
    finePart κ L m y₀ b₀ z = 1 / 2 * decay κ L ^ far (rel (blockBase L y₀) z) b₀ :=
  placePart_of_mem (mem_heightSet.mp h)

theorem mem_of_finePart_ne (h : finePart κ L m y₀ b₀ z ≠ 0) :
    z ∈ heightSet (blockBase L y₀) (4 * L) ((m - 3) * L) :=
  mem_heightSet.mpr (of_placePart_ne h)

/-- **(2) `part_near_wall`.** Near a site that is not deep in the window the parts are small. -/
theorem part_near_wall (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hm : ∀ μ, m + 4 ≤ Nc μ) (hl : 4 * l ≤ L) (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R))
    (hz : z ∈ heightSet (blockBase L y₀) (4 * L - 2 * l) ((m - 3) * L + 2 * l))
    (hz' : z ∉ heightSet (blockBase L y₀) (4 * L + 4 * l) ((m - 3) * L - 4 * l))
    (h : Close l z y) :
    finePart κ L m y₀ (fun i ↦ L * c₀ i) y ≤ 1 / 2 * decay κ L ^ (L * R) := by
  have h14 : 14 ≤ m := by
    have h1 := mem_win.mp hc₀ 0
    omega
  obtain ⟨μ, hμ⟩ : ∃ μ, ¬(4 * L + 4 * l ≤ rel (blockBase L y₀) z μ ∧
      rel (blockBase L y₀) z μ < (m - 3) * L - 4 * l) := by
    by_contra h1
    push Not at h1
    exact hz' (mem_heightSet.mpr h1)
  obtain ⟨n1, n2, n3, n4⟩ := window_heights (hNf μ) (hm μ) h14
  have h2 := mem_heightSet.mp hz μ
  have h3 := rel_close (x₀ := blockBase L y₀) h (κ := μ) (by omega) (by omega)
  refine placePart_small k0 k1 hL (far_of_wall hc₀ (μ := μ) ?_)
  rw [not_and_or, not_le, not_lt] at hμ
  rcases hμ with h5 | h5
  · left
    omega
  · right
    omega

end PartsNear

/-! ## Section 3. The differences of two fields and their plaquettes near a site -/

section Sizes

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {l : ℕ} {ξ : ℝ} {U₁ U₂ : Link4D N → SU2Group}
  {z : Site4D N}

open Classical in
/-- The links near a site, as a finite set. -/
def closeLinks (l : ℕ) (z : Site4D N) : Finset (Link4D N) := univ.filter fun k ↦ k ∈ nearLinks l z

theorem mem_closeLinks {k : Link4D N} : k ∈ closeLinks l z ↔ k ∈ nearLinks l z := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ k))

/-- **(3) `linkFour`.** The fourth powers of the differences of the links of two fields near a
    site. -/
def linkFour (l : ℕ) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N) : ℝ :=
  ∑ k ∈ closeLinks l z, ‖quat (U₁ k) - quat (U₂ k)‖ ^ 4

theorem linkFour_nonneg (l : ℕ) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N) :
    0 ≤ linkFour l U₁ U₂ z := sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4

/-- **(3) `linkSize`.** A size of the differences of the links near a site, in the square the root
    of their fourth powers and `ξ`. -/
def linkSize (l : ℕ) (ξ : ℝ) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N) : ℝ :=
  √(√(linkFour l U₁ U₂ z) + ξ)

theorem sq_linkSize (hξ : 0 ≤ ξ) : linkSize l ξ U₁ U₂ z ^ 2 = √(linkFour l U₁ U₂ z) + ξ :=
  Real.sq_sqrt (add_nonneg (Real.sqrt_nonneg _) hξ)

theorem linkSize_pos (hξ : 0 < ξ) : 0 < linkSize l ξ U₁ U₂ z :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hξ)

theorem link_le_linkSize (hξ : 0 ≤ ξ) {k : Link4D N} (hk : k ∈ nearLinks l z) :
    ‖quat (U₁ k) - quat (U₂ k)‖ ≤ linkSize l ξ U₁ U₂ z := by
  refine Real.le_sqrt_of_sq_le ((Real.le_sqrt_of_sq_le ?_).trans (le_add_of_nonneg_right hξ))
  have h1 := single_le_sum (f := fun k ↦ ‖quat (U₁ k) - quat (U₂ k)‖ ^ 4)
    (fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) (mem_closeLinks.mpr hk)
  refine le_trans (le_of_eq ?_) h1
  ring

/-- **(3) `squareSum`.** The squares of the plaquettes of two fields near a site. -/
def squareSum (l : ℕ) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N) : ℝ :=
  ∑ P ∈ nearSquares l z,
    (‖dev (plaquetteHolonomy4D U₁ P)‖ ^ 2 + ‖dev (plaquetteHolonomy4D U₂ P)‖ ^ 2)

theorem squareSum_nonneg (l : ℕ) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N) :
    0 ≤ squareSum l U₁ U₂ z := sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- A size of the plaquettes of two fields near a site. -/
def squareSize (l : ℕ) (U₁ U₂ : Link4D N → SU2Group) (z : Site4D N) : ℝ := √(squareSum l U₁ U₂ z)

theorem square_le_squareSize {P : Plaquette4D N} (hP : P ∈ nearSquares l z) :
    ‖dev (plaquetteHolonomy4D U₁ P)‖ ≤ squareSize l U₁ U₂ z ∧
      ‖dev (plaquetteHolonomy4D U₂ P)‖ ≤ squareSize l U₁ U₂ z := by
  have h1 := single_le_sum (f := fun P ↦ ‖dev (plaquetteHolonomy4D U₁ P)‖ ^ 2 +
    ‖dev (plaquetteHolonomy4D U₂ P)‖ ^ 2) (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hP
  exact ⟨Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h1),
    Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_left (sq_nonneg _)) h1)⟩

end Sizes

/-! ## Section 4. What is near a site lies in the cube of a coarse site -/

section Cubes

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L l : ℕ}
  {y₀ y : Site4D Nc} {c : Pt} {z z' : Site4D Nf}

omit [∀ μ, NeZero (Nf μ)] in
/-- The place of the cube of a coarse site of the window, by its heights. -/
theorem nearBlock_of_heights (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc) {a : Pt}
    (h : ∀ μ, L * c μ ≤ a μ + L ∧ a μ < L * c μ + 2 * L) :
    NearBlock L (pt y₀ c) (pt (blockBase L y₀) a : Site4D Nf) := by
  have h1 : ∀ μ, c μ ≤ a μ / L + 1 ∧ a μ / L ≤ c μ + 1 := by
    intro μ
    obtain ⟨h2, h3⟩ := h μ
    constructor
    · rw [← Nat.add_div_right (a μ) hL, Nat.le_div_iff_mul_le hL, Nat.mul_comm]
      exact h2
    · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr ?_)
      have e : (c μ + 1).succ * L = L * c μ + 2 * L := by
        rw [Nat.succ_eq_add_one, add_assoc, Nat.add_mul, Nat.mul_comm L]
      rw [e]
      exact h3
  refine ⟨fun μ ↦ ⟨a μ / L + 1 - c μ, by have h2 := h1 μ; omega⟩, fun μ ↦ ?_⟩
  change (coarseOf L (pt (blockBase L y₀ : Site4D Nf) a) : Site4D Nc) μ + 1 =
    y₀ μ + ((c μ : ℕ) : ZMod (Nc μ)) + ((a μ / L + 1 - c μ : ℕ) : ZMod (Nc μ))
  rw [coarseOf_pt hL hNf, Nat.cast_sub (h1 μ).1, Nat.cast_add, Nat.cast_one]
  ring

/-- **(4) `nearBlock_close`.** The sites near a site of a block, or near one at most `2 l` steps off
    it, lie in the cube of the coarse site. -/
theorem nearBlock_close (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hl : 4 * l ≤ L)
    (hc : ∀ μ, 1 ≤ c μ) (hN : ∀ μ, L * c μ + 2 * L ≤ Nf μ)
    (hz : ∀ μ, L * c μ ≤ rel (blockBase L y₀) z μ + 2 * l ∧
      rel (blockBase L y₀) z μ < L * c μ + L + 2 * l) (h : Close l z z') :
    NearBlock L (pt y₀ c) z' := by
  rw [← pt_rel (blockBase L y₀) z']
  refine nearBlock_of_heights hL hNf y₀ fun μ ↦ ?_
  have h1 := hz μ
  have h2 := hN μ
  have h3 := Nat.mul_le_mul_left L (hc μ)
  have h5 := rel_close (x₀ := blockBase L y₀) h (κ := μ) (by omega) (by omega)
  omega

/-- The links near such a site lie in the cube. -/
theorem closeLinks_cube (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hl : 4 * l ≤ L)
    (hc : ∀ μ, 1 ≤ c μ) (hN : ∀ μ, L * c μ + 2 * L ≤ Nf μ)
    (hz : ∀ μ, L * c μ ≤ rel (blockBase L y₀) z μ + 2 * l ∧
      rel (blockBase L y₀) z μ < L * c μ + L + 2 * l) :
    closeLinks l z ⊆ cubeLinks L (pt y₀ c) := fun k hk ↦ by
  classical
  obtain ⟨h1, h2⟩ := mem_closeLinks.mp hk
  exact mem_filter.mpr ⟨mem_univ k, nearBlock_close hL hNf hl hc hN hz h1,
    nearBlock_close hL hNf hl hc hN hz h2⟩

/-- **(4) `sum_near_squares_le`.** The squares of plaquettes that start in the cube of a coarse
    site, by the plaquettes of its blocks. -/
theorem sum_near_squares_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (U : Link4D Nf → SU2Group) (y : Site4D Nc) (T : Finset (Plaquette4D Nf))
    (hT : ∀ P ∈ T, NearBlock L y P.1) :
    2 * ∑ P ∈ T, ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 ≤ nearSum 1 (blockPlaq L U) y := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : Site4D Nf → ℝ, ∀ x, g x =
      ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ‖dev (plaquetteHolonomy4D U (x, d))‖ ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have g0 : ∀ x, 0 ≤ g x := fun x ↦ by
    rw [hg]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  -- the plaquettes of the set by their first sites
  have h1 : ∑ P ∈ T, ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 ≤
      ∑ x ∈ (sites (cubeBox L)).image fun a ↦ (pt (cubeBase L y) a : Site4D Nf), g x := by
    have h2 : T ⊆ ((sites (cubeBox L)).image fun a ↦ (pt (cubeBase L y) a : Site4D Nf)) ×ˢ
        (univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) := fun P hP ↦ by
      obtain ⟨a, ha, h3⟩ := exists_place hL hNf y (hT P hP)
      exact mem_product.mpr ⟨mem_image.mpr ⟨a, ha, h3.symm⟩, mem_univ _⟩
    refine (sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ ↦ sq_nonneg _).trans (le_of_eq ?_)
    rw [sum_product]
    exact sum_congr rfl fun x _ ↦ (hg x).symm
  have h5 : ∑ x ∈ (sites (cubeBox L)).image (fun a ↦ (pt (cubeBase L y) a : Site4D Nf)), g x ≤
      ∑ a ∈ sites (cubeBox L), g (pt (cubeBase L y) a) :=
    sum_image_le_of_nonneg fun x _ ↦ g0 x
  rw [sum_box_blocks hL hNf h4 y g] at h5
  have h6 : ∀ y' : Site4D Nc, 2 * ∑ x ∈ univ.filter
      (fun x : Site4D Nf ↦ (coarseOf L x : Site4D Nc) = y'), g x = blockPlaq L U y' := by
    intro y'
    unfold blockPlaq
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hg]
    exact (sum_cells_eq U x).symm
  have h7 : 2 * ∑ a ∈ nearSites, ∑ x ∈ univ.filter
      (fun x : Site4D Nf ↦ (coarseOf L x : Site4D Nc) = pt (before y) a), g x =
        nearSum 1 (blockPlaq L U) y := by
    rw [mul_sum, sum_congr rfl fun a _ ↦ h6 (pt (before y) a)]
    exact sum_nearSites_eq (blockPlaq L U) y
  linarith only [h1, h5, h7]

end Cubes

/-! ## Section 5. The data of a window -/

section Data

variable {Nf Nc : Fin 4 → ℕ} {L J m l R : ℕ} {y₀ : Site4D Nc} {c₀ : Pt}
  {α₁ α₂ δ e σ κ s₁ T₀ : ℝ} {U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)]

/-- **(5) `innerSet`.** The sites of the window near which all parts are positive. -/
def innerSet (L m l : ℕ) (y₀ : Site4D Nc) : Finset (Site4D Nf) :=
  heightSet (blockBase L y₀) (4 * L + 2 * l) ((m - 3) * L - 2 * l)

/-- The sites near which some part is not zero. -/
def outerSet (L m l : ℕ) (y₀ : Site4D Nc) : Finset (Site4D Nf) :=
  heightSet (blockBase L y₀) (4 * L - 2 * l) ((m - 3) * L + 2 * l)

/-- The sites near which all sites are inner. -/
def deepSet (L m l : ℕ) (y₀ : Site4D Nc) : Finset (Site4D Nf) :=
  heightSet (blockBase L y₀) (4 * L + 4 * l) ((m - 3) * L - 4 * l)

/-- **(5) `siteWeight`.** The weight of a site: twice the weight of the part at an inner site, a
    number `x` at the others. -/
def siteWeight (e : Site4D Nf → ℝ) (I : Finset (Site4D Nf)) (x : ℝ) (z : Site4D Nf) : ℝ :=
  if z ∈ I then 2 * (e z * (1 - e z)) else x

/-- The slope of the parts at a site: `a` at an inner site, `b` at the others. -/
def siteSlope (I : Finset (Site4D Nf)) (a b : ℝ) (z : Site4D Nf) : ℝ := if z ∈ I then a else b

variable [∀ μ, NeZero (Nc μ)]

/-- **(5) `sizes_outer`.** The sizes of the two fields near a site of the window, by the crude
    closeness and the energies. -/
theorem sizes_outer (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) (h14 : 14 ≤ m)
    (hl : 4 * l ≤ L) {z : Site4D Nf} (hz : z ∈ outerSet L m l y₀) :
    √(linkFour l U₁ U₂ z) ≤ (500 * s₁) ^ 2 ∧ squareSum l U₁ U₂ z ≤ 81 * e := by
  have P := Q.pairs
  have hL := pairs_side P
  have h4 := pairs_four P
  -- the coarse site of the window whose cube holds what is near
  have h1 : ∀ μ, ∃ n, (4 ≤ n ∧ n ≤ m - 4) ∧ L * n ≤ rel (blockBase L y₀) z μ + 2 * l ∧
      rel (blockBase L y₀) z μ < L * n + L + 2 * l := by
    intro μ
    obtain ⟨n1, n2, n3, n4⟩ := window_heights (P.grid μ) (P.room μ) h14
    have h2 := mem_heightSet.mp hz μ
    exact exists_height_block hL (by omega) (by omega) (by omega)
  choose c hc using h1
  have hW : c ∈ Win 4 (m - 4) := mem_win.mpr fun μ ↦ (hc μ).1
  have c1 : ∀ μ, 1 ≤ c μ := fun μ ↦ le_trans (by norm_num) (hc μ).1.1
  have cN : ∀ μ, L * c μ + 2 * L ≤ Nf μ := fun μ ↦ by
    obtain ⟨n1, n2, n3, n4⟩ := window_heights (P.grid μ) (P.room μ) h14
    have h2 := Nat.mul_le_mul_left L (hc μ).1.2
    omega
  constructor
  · have hn := nearPair_crude Q hW
    have h2 := links_near hL P.grid h4 Q.gauge hn
    have h3 : linkFour l U₁ U₂ z ≤ (500 * s₁) ^ 4 :=
      (sum_le_sum_of_subset_of_nonneg (closeLinks_cube hL P.grid hl c1 cN fun μ ↦ (hc μ).2)
        fun _ _ _ ↦ pow_nonneg (norm_nonneg _) 4).trans h2
    refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _, h3.trans (le_of_eq ?_)⟩
    ring
  · have hT : ∀ P' ∈ nearSquares l z, NearBlock L (pt y₀ c) P'.1 := fun P' hP' ↦
      nearBlock_close hL P.grid hl c1 cN (fun μ ↦ (hc μ).2) (mem_nearSquares.mp hP').1
    have low : ∀ {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group},
        Calm α₁ α₂ L m y₀ δ e σ U r V → nearSum 1 (blockPlaq L U) (pt y₀ c) ≤ 81 * e := by
      intro U r p
      refine (nearSum_le (n := 1) (B := e) fun y' hy' ↦ ?_).trans (le_of_eq (by norm_num))
      exact (parts_le P.a₁ P.a₂ hL (calm_near p (by norm_num) (Nat.sub_le m 4) hW y' hy')).1
    have h2 := (sum_near_squares_le hL P.grid h4 U₁ (pt y₀ c) _ hT).trans (low P.first)
    have h3 := (sum_near_squares_le hL P.grid h4 U₂ (pt y₀ c) _ hT).trans (low P.second)
    unfold squareSum
    rw [sum_add_distrib]
    linarith only [h2, h3]

/-- The slope of the parts at an inner site is small. -/
theorem slope_le (hL : 0 < L) (hl : 4 * l ≤ L) (k0 : 0 < κ) (T1 : T₀ ≤ 1) (hκ : κ ≤ T₀) :
    0 ≤ κ * l / (2 * L) ∧ (κ * l / (2 * L)) ^ 2 ≤ T₀ / 4 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hl' : (4 : ℝ) * l ≤ L := by exact_mod_cast hl
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h0 : 0 ≤ κ * l / (2 * L) := div_nonneg (mul_nonneg k0.le l0) (by linarith only [hL'])
  have h1 : κ * l / (2 * L) ≤ κ / 8 := by
    rw [div_le_iff₀ (by linarith only [hL'])]
    have h2 := mul_le_mul_of_nonneg_left hl' k0.le
    linarith only [h2]
  refine ⟨h0, ?_⟩
  have h2 := pow_le_pow_left₀ h0 h1 2
  have h3 : κ * κ ≤ κ * 1 := mul_le_mul_of_nonneg_left (hκ.trans T1) k0.le
  linarith only [h2, h3, hκ, k0]

/-- **(5) `parts_data`.** THE PARTS OF A WINDOW ARE DATA FOR THE EXCHANGE over an action: two calm
    pairs in one gauge, near one another by the crude closeness, with small energies. The wall of
    the window enters by `decay ^ (L R)`, the largest part near it. -/
theorem parts_data (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (hl : 4 * l ≤ L) (T0 : 0 < T₀) (T1 : T₀ ≤ 1)
    (hκ : κ ≤ T₀) (he : 9 * √e ≤ T₀ / 4) (hs : (500 * s₁) ^ 2 ≤ T₀ / 4)
    (hR : decay κ L ^ (L * R) ≤ T₀ / 4) :
    PartsData l (finePart κ L m y₀ fun i ↦ L * c₀ i) U₁ U₂ (deepSet L m l y₀) (innerSet L m l y₀)
      (outerSet L m l y₀)
      (siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀)
        (decay κ L ^ (L * R) / √T₀)) (linkSize l (decay κ L ^ (L * R)) U₁ U₂)
          (siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2)) (squareSize l U₁ U₂) T₀ := by
  have P := Q.pairs
  have hL := pairs_side P
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  have h14 : 14 ≤ m := by
    have h1 := mem_win.mp hc₀ 0
    omega
  have q0 := (decay_facts Q.k0 k2 hL).1
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = decay κ L ^ (L * R) := ⟨_, rfl⟩
  have ξ0 : 0 < ξ := by
    rw [hξ]
    exact pow_pos q0 _
  have r0 : 0 < √T₀ := Real.sqrt_pos.mpr T0
  have r2 : √T₀ ^ 2 = T₀ := Real.sq_sqrt T0.le
  have r1 : T₀ ≤ √T₀ := Real.le_sqrt_of_sq_le (by
    have h1 := mul_le_mul_of_nonneg_left T1 T0.le
    linarith only [h1])
  rw [← hξ] at hR ⊢
  -- the heights on one axis
  have num := fun μ ↦ window_heights (P.grid μ) (P.room μ) h14
  have b := fun z : Site4D Nf ↦ placePart_bounds (m := m) (b₀ := fun i ↦ L * c₀ i) Q.k0 k2 hL
    (rel (blockBase L y₀) z)
  have sup : ∀ z ∈ innerSet (Nf := Nf) L m l y₀, ∀ y, Close l z y →
      y ∈ heightSet (blockBase L y₀) (4 * L) ((m - 3) * L) := by
    intro z hz y hy
    have h1 := close_heightSet hz hy (by omega) fun κ' ↦ by
      obtain ⟨n1, n2, n3, n4⟩ := num κ'
      omega
    obtain ⟨n1, n2, n3, n4⟩ := num 0
    exact heightSet_mono (by omega) (by omega) h1
  have rim : ∀ z ∈ outerSet (Nf := Nf) L m l y₀, z ∉ innerSet L m l y₀ → ∀ y, Close l z y →
      finePart κ L m y₀ (fun i ↦ L * c₀ i) y ≤ 1 / 2 * ξ := by
    intro z hz hz' y hy
    rw [hξ]
    refine part_near_wall Q.k0 k2 hL P.grid P.room hl hc₀ hz (fun h ↦ hz' ?_) hy
    exact heightSet_mono (by omega) (by omega) h
  refine
    { low := fun z ↦ (b z).1
      high := fun z ↦ (b z).2.trans (by norm_num)
      deep := fun z hz y hy ↦ ?_
      inner := fun z hz ↦ heightSet_mono (by omega) (by omega) hz
      pos := fun z hz ↦ ?_
      lt_one := fun z _ ↦ lt_of_le_of_lt (b z).2 (by norm_num)
      weight := fun z hz ↦ ite_eq_left hz
      slow := fun z hz y hy ↦ ?_
      rim_pos := fun z _ hz' ↦ ?_
      rim_le := fun z _ hz' ↦ ?_
      rim := fun z hz hz' y hy ↦ ?_
      off := fun z hz y hy ↦ ?_
      links := fun z _ k hk ↦ link_le_linkSize ξ0.le hk
      one := fun z _ P' hP' ↦ (square_le_squareSize hP').1
      two := fun z _ P' hP' ↦ (square_le_squareSize hP').2
      dist := fun z _ ↦ linkSize_pos ξ0
      slope := fun z _ ↦ ?_
      size := fun z _ ↦ Real.sqrt_nonneg _
      small := fun z hz ↦ ?_ }
  · -- the sites near a deep one are inner
    have h1 := close_heightSet hz hy (by omega) fun κ' ↦ by
      obtain ⟨n1, n2, n3, n4⟩ := num κ'
      omega
    obtain ⟨n1, n2, n3, n4⟩ := num 0
    exact heightSet_mono (by omega) (by omega) h1
  · rw [finePart_mem (sup z hz z (close_self l z))]
    exact mul_pos (by norm_num) (pow_pos q0 _)
  · -- the slope at an inner site
    have h1 := abs_part_close_le (b₀ := fun i ↦ L * c₀ i) Q.k0 k2 hL hl
      (mem_heightSet.mp (sup z hz z (close_self l z))) (mem_heightSet.mp (sup z hz y hy)) fun i ↦ by
        obtain ⟨n1, n2, n3, n4⟩ := num i
        have h2 := mem_heightSet.mp hz i
        exact rel_close hy (by omega) (by omega)
    have h2 := (slope_le hL hl Q.k0 T1 hκ).1
    have h3 := mul_le_mul_of_nonneg_left (le_two_mul_weight (b z).1 (b z).2) h2
    have e1 : siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀) (ξ / √T₀) z =
        2 * (finePart κ L m y₀ (fun i ↦ L * c₀ i) z *
          (1 - finePart κ L m y₀ (fun i ↦ L * c₀ i) z)) := ite_eq_left hz
    have e2 : siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2) z = κ * l / (2 * L) :=
      ite_eq_left hz
    rw [e1, e2, mul_comm]
    exact h1.trans h3
  · have e1 : siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀) (ξ / √T₀) z =
        ξ / √T₀ := ite_eq_right hz'
    rw [e1]
    exact div_pos ξ0 r0
  · have e1 : siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀) (ξ / √T₀) z =
        ξ / √T₀ := ite_eq_right hz'
    rw [e1, div_le_one₀ r0]
    linarith only [hR, r1, T0]
  · have e1 : siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀) (ξ / √T₀) z =
        ξ / √T₀ := ite_eq_right hz'
    have e2 : siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2) z = √T₀ / 2 :=
      ite_eq_right hz'
    have e3 : ξ / √T₀ * (√T₀ / 2) = 1 / 2 * ξ := by
      rw [div_mul_div_comm, mul_comm ξ, mul_div_mul_left _ _ r0.ne']
      ring
    rw [e1, e2, e3]
    exact rim z hz hz' y hy
  · -- off the outer sites the parts vanish
    by_contra h1
    have h2 := mem_of_finePart_ne h1
    refine hz (close_heightSet h2 (close_symm hy) (by omega) fun κ' ↦ ?_)
    obtain ⟨n1, n2, n3, n4⟩ := num κ'
    omega
  · unfold siteSlope
    split_ifs
    · exact (slope_le hL hl Q.k0 T1 hκ).1
    · exact div_nonneg r0.le (by norm_num)
  · -- the number of a site
    obtain ⟨h1, h2⟩ := sizes_outer Q h14 hl hz
    have h3 : squareSize l U₁ U₂ z ≤ T₀ / 4 := by
      refine le_trans ?_ he
      have e0 := P.e0
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg e), h2.trans ?_⟩
      rw [mul_pow, Real.sq_sqrt e0]
      linarith only [e0]
    have h5 : siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2) z ^ 2 ≤ T₀ / 4 := by
      unfold siteSlope
      split_ifs
      · exact (slope_le hL hl Q.k0 T1 hκ).2
      · rw [div_pow, r2]
        exact le_of_eq (by norm_num)
    unfold siteSize
    rw [sq_linkSize ξ0.le]
    linarith only [h1, h3, h5, hs, hR]

end Data

end

end Aperanton.ThePartsOfAWindowOfABlockStepAreDataForTheExchangeOverAnAction4D
