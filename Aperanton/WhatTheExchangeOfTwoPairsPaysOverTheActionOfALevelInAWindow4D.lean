/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheRestOfTwoPairsThatCannotSaveOverAnActionIsExchangedInAWindow4D
import Aperanton.ThePartsOfAWindowOfABlockStepAreDataForTheExchangeOverAnAction4D
import Aperanton.TheActionOfALevelFallsWhenTwoFieldsExchangeTheirPartsAnywhereOnTheTorus4D
/-!
# What the exchange of two pairs pays over the action of a level in a window

Namespace `Aperanton.WhatTheExchangeOfTwoPairsPaysOverTheActionOfALevelInAWindow4D`.

## What it binds

One framed block step of side `L` over an action `F` of the fine SU(2) field that falls when two
clean fields exchange their parts (`ExchangesParts`, set 1222uk), and two pairs of a fine field and
frames in a window that cannot save more than `d` over `F` (`CannotSaveOver`, set 1222ty), near one
another in one gauge (`Ready`, set 1222ro).

## What it proves

1. `block_iff`, `block_heights`, `sum_blocks_eq`: THE BLOCKS OF THE COARSE SITES OF A WINDOW by the
   heights of their sites, and sums over the blocks as sums over sites.
2. `sum_linkFour_le`, `sum_squareSum_le`: the sizes of the two fields summed over one block, by the
   fourth powers of the links of its cube and the plaquettes near it, with `nearNumber l` for the
   number of the sites near a site.
3. `blockGap_le_sum`: THE GAPS OF A BLOCK are seen by the differences of its plaquettes, up to the
   products of the sizes of the two fields.
4. `block_error_le`: THE ERRORS OF THE SITES OF ONE BLOCK add up to at most `blockNumber l` times
   the small number of the exchange times the closeness at its coarse site, and a term of the wall.
5. `sum_inner_le`, `sum_rim_le`, `gain_ge`: the errors at the inner sites, the weights at the rim,
   and the gain of the plaquettes, summed over the window.
6. `window_pays`: THE EXCHANGE PAYS FOR THE DIFFERENCES. The sums over the window of the differences
   of the gaps and of the means are at most `(8 / c₁ + 2 / α₁) * payNumber` times the small number
   times the closeness, up to the wall, `d` and the error of the exchange over the action.

## The proof

At a site the error of the exchange is the square of the difference `β` of the links near it, times
the size of the squares, `β ^ 2` and the square of the slope of the parts. The square of `β` is the
root of a sum of fourth powers. Summed over a block by the inequality of Cauchy and Schwarz, the
first factor gives the closeness squared (root 3063), the second one the root of the energy, the
closeness, or the slope times `L ^ 2`; the slope is `κ l / (2 L)`, so the side of the block drops
out. The exchange over the action and the exchange of the rest of the energy (set 1222ul) are added:
the actions of the two new fields cancel, and what is left bounds both gains.

## The row

For Wilson's action the exchange of one coarse site pays for both gains at once (root 3015). For the
action of a level this module gives the same inequality for the whole window, with the numbers of
the action, and the closing step of the uniqueness reads it.

## The constants at the values the hypotheses force

`payNumber` is a polynomial in `K₁`, `K₂ / √T₀`, `c₁` and the cell `l`; `1 / c₁` is `6144 C shell δ`
for a level. All of them are powers of the logarithm of `L` times absolute numbers, and the side `L`
itself enters by the wall and by `d` alone.

## The controls

Equal pairs: both gains and the closeness vanish. The forged claim leaves the wall, `d` and the
error of the exchange out of the last step in numbers.

## The field it works towards

Two pairs that cannot save over the action of a level are one in one gauge, and with it the exchange
of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`blockOf`; `mem_blockOf`; `coarseHeight`; `block_iff`; `block_heights`; `blocksSet`;
`mem_blocksSet`; `sum_blocks_eq`; `card_blockOf`; `nearNumber`; `nearNumber_ge`; `sum_near_le`;
`block_room`; `sum_linkFour_le`; `sum_squareSum_le`; `sum_sqrt_mul_le`; `siteGap_eq`;
`siteGap_swap`; `gap_sub_le`; `blockGap_le_sum`; `site_error_le`; `block_error_numbers`;
`siteError`; `siteError_nonneg`; `blockNumber`; `block_outer`; `sizes_le_one`; `block_error_le`;
`block_weight`; `swapWeight_quarter`; `siteError_le_eight`; `block_weight_rim`; `sum_inner_le`;
`sum_rim_le`; `gain_ge`; `pay_numbers`; `payNumber`; `blockNumber_nonneg`; `smallNumber_nonneg`;
`window_pays`.

## The domain of the statements

Coarse tori in four dimensions with `m + 4` sites a side at least, `m ≥ 14`, fine tori of `L` times
the side, `L = 2 ^ J` with `J ≥ 1`, cells with `4 l ≤ L`, SU(2), every action with the property
`ExchangesParts` in the box of the window.
-/

set_option autoImplicit false

namespace Aperanton.WhatTheExchangeOfTwoPairsPaysOverTheActionOfALevelInAWindow4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom pt
  rel)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf
  NearBlock cubeLinks)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (blockBase
  coarseOf_pt)
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D (boxN)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D (pt_inj card_boxN)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (blockPlaq
  rel_lt pt_rel)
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
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D (CleanOn)
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev)
open Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D (placeBox)
open Aperanton.TheNewPairInAWindowOfABlockStepHasACleanFieldAndIsPaidAtItsWall4D (pt_mem_place)
open Aperanton.TheEnergyInsideAWindowOfABlockStepOverTheActionOfALevelDecaysFromItsWall4D
  (sum_axes_eq CannotSaveOver)
open Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D (Close
  fieldOf)
open Aperanton.TheSquaresOfTwoFieldsWithExchangedPartsFallByTheDifferencesOfTheirRows4D (exchanged)
open Aperanton.TheSecondDifferenceOfTwoFieldsWithExchangedPartsIsOfThirdOrder4D (nearLinks
  mem_nearLinks siteSize)
open Aperanton.AnActionNearItsSquaresFallsWhenTwoFieldsExchangeTheirParts4D
open Aperanton.TheActionOfALevelFallsWhenTwoFieldsExchangeTheirPartsAnywhereOnTheTorus4D
  (ExchangesParts)
open Aperanton.TheRestOfTwoPairsThatCannotSaveOverAnActionIsExchangedInAWindow4D
open Aperanton.ThePartsOfAWindowOfABlockStepAreDataForTheExchangeOverAnAction4D

/-! ## Section 1. The blocks of a window by the heights of their sites -/

section Blocks

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {L m i j : ℕ} {y₀ : Site4D Nc} {c : Pt}
  {z : Site4D Nf}

/-- **(1) `blockOf`.** The sites of the block of a coarse site. -/
def blockOf (L : ℕ) (y : Site4D Nc) : Finset (Site4D Nf) :=
  univ.filter fun z ↦ (coarseOf L z : Site4D Nc) = y

theorem mem_blockOf {y : Site4D Nc} : z ∈ blockOf L y ↔ (coarseOf L z : Site4D Nc) = y := by
  unfold blockOf
  exact mem_filter.trans (and_iff_right (mem_univ z))

/-- The coarse place of a height. -/
def coarseHeight (L : ℕ) (y₀ : Site4D Nc) (z : Site4D Nf) : Pt := fun μ ↦
  rel (blockBase L y₀) z μ / L

variable [∀ μ, NeZero (Nc μ)]

/-- **(1) `block_iff`.** A site lies in the block of a coarse site of the window if its heights over
    the side are the places of the coarse site. -/
theorem block_iff (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hc : ∀ μ, c μ < Nc μ) :
    z ∈ blockOf L (pt y₀ c) ↔ coarseHeight L y₀ z = c := by
  have h1 : (coarseOf L z : Site4D Nc) = pt y₀ (coarseHeight L y₀ z) := funext fun μ ↦ by
    have h2 := coarseOf_pt (Nf := Nf) hL hNf y₀ (rel (blockBase L y₀) z) μ
    rw [pt_rel] at h2
    exact h2
  have h3 : ∀ μ, coarseHeight L y₀ z μ < Nc μ := fun μ ↦ by
    have h4 := rel_lt (blockBase L y₀) z μ
    refine (Nat.div_lt_iff_lt_mul hL).mpr ?_
    rwa [Nat.mul_comm, ← hNf μ]
  rw [mem_blockOf, h1]
  exact ⟨fun h ↦ pt_inj h3 hc h, fun h ↦ congrArg _ h⟩

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The heights of the sites of a block. -/
theorem block_heights (hL : 0 < L) (h : coarseHeight L y₀ z = c) (μ : Fin 4) :
    L * c μ ≤ rel (blockBase L y₀) z μ ∧ rel (blockBase L y₀) z μ < L * c μ + L := by
  have h1 : rel (blockBase L y₀) z μ / L = c μ := congrFun h μ
  have h2 := Nat.div_add_mod (rel (blockBase L y₀) z μ) L
  have h3 := Nat.mod_lt (rel (blockBase L y₀) z μ) hL
  rw [h1] at h2
  omega

/-- **(1) `blocksSet`.** The sites of the blocks of a window. -/
def blocksSet (L : ℕ) (y₀ : Site4D Nc) (i j : ℕ) : Finset (Site4D Nf) :=
  univ.filter fun z ↦ coarseHeight L y₀ z ∈ Win i j

omit [∀ μ, NeZero (Nc μ)] in
theorem mem_blocksSet : z ∈ blocksSet L y₀ i j ↔ coarseHeight L y₀ z ∈ Win i j := by
  unfold blocksSet
  exact mem_filter.trans (and_iff_right (mem_univ z))

/-- **(1) `sum_blocks_eq`.** A sum over the blocks of a window. -/
theorem sum_blocks_eq (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    (hj : ∀ μ, j < Nc μ) (g : Site4D Nf → ℝ) :
    ∑ c ∈ Win i j, ∑ z ∈ blockOf L (pt y₀ c), g z = ∑ z ∈ blocksSet L y₀ i j, g z := by
  rw [← sum_fiberwise_of_maps_to (s := blocksSet L y₀ i j) (t := Win i j)
    (g := fun z ↦ coarseHeight L y₀ z) (fun z hz ↦ mem_blocksSet.mp hz) g]
  refine sum_congr rfl fun c hc ↦ sum_congr (Finset.ext fun z ↦ ?_) fun _ _ ↦ rfl
  have hcN : ∀ μ, c μ < Nc μ := fun μ ↦ lt_of_le_of_lt (mem_win.mp hc μ).2 (hj μ)
  rw [block_iff hL hNf hcN, mem_filter, mem_blocksSet]
  exact ⟨fun h ↦ ⟨by rw [h]; exact hc, h⟩, fun h ↦ h.2⟩

/-- The number of the sites of a block. -/
theorem card_blockOf (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) : ((blockOf (Nf := Nf) L y).card : ℝ) = (L : ℝ) ^ 4 := by
  have h1 := sum_block (Nf := Nf) hL hNf h4 y (c := fun _ ↦ 1) (fun _ ↦ one_le_two)
    fun _ ↦ (1 : ℝ)
  rw [pt_before, sum_const, sum_const, card_boxN, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    at h1
  refine Eq.trans ?_ (h1.trans (Nat.cast_pow L 4))
  unfold blockOf
  rfl

end Blocks

/-! ## Section 2. The sizes of the two fields, summed over a block -/

section BlockSums

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L l : ℕ}
  {y₀ : Site4D Nc} {c : Pt}

/-- **(2) `nearNumber`.** The number of the sites near a site, from above. -/
def nearNumber (l : ℕ) : ℝ := 4 * (4 * (l : ℝ) + 2) ^ 4

theorem nearNumber_ge (l : ℕ) : 1 ≤ nearNumber l := by
  have h1 : (1 : ℝ) ≤ 4 * (l : ℝ) + 2 := by
    have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith only [h2]
  have h3 := one_le_pow₀ (n := 4) h1
  unfold nearNumber
  linarith only [h3]

omit [∀ μ, NeZero (Nc μ)] in
/-- A sum over the sites of a set of sums over what is near them, if it lies in one set `K`. -/
theorem sum_near_le {ι : Type*} (B : Finset (Site4D Nf)) (K : Finset ι)
    (near : Site4D Nf → Finset ι) (φ : ι → Site4D Nf) (f : ι → ℝ) (f0 : ∀ k, 0 ≤ f k)
    (h1 : ∀ z ∈ B, near z ⊆ K) (h2 : ∀ z k, k ∈ near z → Close l z (φ k)) :
    ∑ z ∈ B, ∑ k ∈ near z, f k ≤ nearNumber l * ∑ k ∈ K, f k := by
  classical
  have e1 : ∑ z ∈ B, ∑ k ∈ near z, f k = ∑ k ∈ K, ∑ _z ∈ B.filter (fun z ↦ k ∈ near z), f k :=
    sum_comm' fun z k ↦ ⟨fun h ↦ ⟨mem_filter.mpr h, h1 z h.1 h.2⟩, fun h ↦ mem_filter.mp h.1⟩
  rw [e1, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (f0 k)
  have h3 : (B.filter fun z ↦ k ∈ near z).card ≤ 4 * (4 * l + 2) ^ 4 := by
    refine (card_le_card fun z hz ↦ ?_).trans (card_close_le l (φ k) B)
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, h2 z k (mem_filter.mp hz).2⟩
  unfold nearNumber
  exact_mod_cast h3

/-- The heights of the sites of a block, with the room that the cubes ask. -/
theorem block_room (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hc' : ∀ μ, c μ + 2 ≤ Nc μ)
    {z : Site4D Nf} (hz : z ∈ blockOf L (pt y₀ c)) :
    (∀ μ, L * c μ + 2 * L ≤ Nf μ) ∧ ∀ μ, L * c μ ≤ rel (blockBase L y₀) z μ + 2 * l ∧
      rel (blockBase L y₀) z μ < L * c μ + L + 2 * l := by
  have h1 := (block_iff hL hNf fun μ ↦ by have h2 := hc' μ; omega).mp hz
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h2 := Nat.mul_le_mul_left L (hc' μ)
    rw [Nat.mul_add, Nat.mul_comm L 2, ← hNf μ] at h2
    exact h2
  · have h2 := block_heights hL h1 μ
    omega

/-- **(2) `sum_linkFour_le`.** The fourth powers of the differences of the links near the sites of a
    block, by those of the cube of its coarse site. -/
theorem sum_linkFour_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hl : 4 * l ≤ L)
    (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 2 ≤ Nc μ) (U₁ U₂ : Link4D Nf → SU2Group) :
    ∑ z ∈ blockOf L (pt y₀ c), linkFour l U₁ U₂ z ≤
      nearNumber l * ∑ k ∈ cubeLinks L (pt y₀ c), ‖quat (U₁ k) - quat (U₂ k)‖ ^ 4 := by
  refine sum_near_le (l := l) _ _ (closeLinks l) (fun k ↦ k.1) _
    (fun k ↦ pow_nonneg (norm_nonneg _) 4) (fun z hz ↦ ?_) fun z k hk ↦ (mem_closeLinks.mp hk).1
  obtain ⟨h1, h2⟩ := block_room (l := l) hL hNf hc' hz
  exact closeLinks_cube hL hNf hl hc h1 h2

/-- **(2) `sum_squareSum_le`.** The squares of the plaquettes near the sites of a block, by the
    plaquettes of the blocks of the cube. -/
theorem sum_squareSum_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hl : 4 * l ≤ L) (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 2 ≤ Nc μ)
    (U₁ U₂ : Link4D Nf → SU2Group) :
    2 * ∑ z ∈ blockOf L (pt y₀ c), squareSum l U₁ U₂ z ≤ nearNumber l *
      (nearSum 1 (blockPlaq L U₁) (pt y₀ c) + nearSum 1 (blockPlaq L U₂) (pt y₀ c)) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (Plaquette4D Nf), T = univ.filter fun P ↦
      NearBlock L (pt y₀ c) P.1 := ⟨_, rfl⟩
  have h0 : ∀ P ∈ T, NearBlock L (pt y₀ c) P.1 := fun P hP ↦ by
    rw [hT] at hP
    exact (mem_filter.mp hP).2
  have h1 : ∑ z ∈ blockOf L (pt y₀ c), squareSum l U₁ U₂ z ≤ nearNumber l *
      ∑ P ∈ T, (‖dev (plaquetteHolonomy4D U₁ P)‖ ^ 2 + ‖dev (plaquetteHolonomy4D U₂ P)‖ ^ 2) := by
    refine sum_near_le (l := l) _ T (nearSquares l) (fun P ↦ P.1) _
      (fun P ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun z hz P hP ↦ ?_)
        fun z P hP ↦ (mem_nearSquares.mp hP).1
    obtain ⟨h2, h3⟩ := block_room (l := l) hL hNf hc' hz
    rw [hT]
    exact mem_filter.mpr ⟨mem_univ P, nearBlock_close hL hNf hl hc h2 h3 (mem_nearSquares.mp hP).1⟩
  have h2 := sum_near_squares_le hL hNf h4 U₁ (pt y₀ c) T h0
  have h3 := sum_near_squares_le hL hNf h4 U₂ (pt y₀ c) T h0
  have n0 : 0 ≤ nearNumber l := zero_le_one.trans (nearNumber_ge l)
  rw [sum_add_distrib] at h1
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) n0
  linarith only [h1, h5]

/-- The product of two roots over a finite set. -/
theorem sum_sqrt_mul_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (f0 : ∀ i, 0 ≤ f i)
    (g0 : ∀ i, 0 ≤ g i) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hf : ∑ i ∈ s, f i ≤ a ^ 2)
    (hg : ∑ i ∈ s, g i ≤ b ^ 2) : ∑ i ∈ s, √(f i) * √(g i) ≤ a * b := by
  refine le_of_sq_le_sq ?_ (mul_nonneg a0 b0)
  have h1 := sum_mul_sq_le_sq_mul_sq s (fun i ↦ √(f i)) fun i ↦ √(g i)
  rw [sum_congr rfl fun i _ ↦ Real.sq_sqrt (f0 i), sum_congr rfl fun i _ ↦ Real.sq_sqrt (g0 i)]
    at h1
  rw [mul_pow]
  exact h1.trans (mul_le_mul hf hg (sum_nonneg fun i _ ↦ g0 i) (sq_nonneg a))

end BlockSums

/-! ## Section 3. The differences of the plaquettes of a block are seen by the exchange -/

section Gain

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {L l : ℕ} {ξ : ℝ}
  {U U₁ U₂ : Link4D Nf → SU2Group}

omit [∀ μ, NeZero (Nf μ)] in
/-- The gap of a plaquette is the plaquette less one, times two links. -/
theorem siteGap_eq (U : Link4D Nf → SU2Group) (z : Site4D Nf)
    (d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    siteGap U z d.1.1 d.1.2 = dev (plaquetteHolonomy4D U (z, d)) *
      (quat (U (z, d.1.2)) * quat (U (shiftSite4D z d.1.2, d.1.1))) := by
  have h1 : plaquetteHolonomy4D U (z, d) * (U (z, d.1.2) * U (shiftSite4D z d.1.2, d.1.1)) =
      U (z, d.1.1) * U (shiftSite4D z d.1.1, d.1.2) := by
    change U (z, d.1.1) * U (shiftSite4D z d.1.1, d.1.2) * (U (shiftSite4D z d.1.2, d.1.1))⁻¹ *
      (U (z, d.1.2))⁻¹ * (U (z, d.1.2) * U (shiftSite4D z d.1.2, d.1.1)) = _
    group
  have h2 := congrArg quat h1
  rw [quat_mul, quat_mul, quat_mul] at h2
  unfold siteGap dev
  rw [sub_mul, one_mul, h2]

omit [∀ μ, NeZero (Nf μ)] in
/-- The gap of the other orientation. -/
theorem siteGap_swap (U : Link4D Nf → SU2Group) (z : Site4D Nf) (a b : Fin 4) :
    siteGap U z b a = -siteGap U z a b := by
  unfold siteGap
  rw [neg_sub]

/-- **(3) `gap_sub_le`.** The difference of two gaps of one plaquette, by the difference of the
    plaquettes and the sizes of the site. -/
theorem gap_sub_le (hl : 0 < l) (hξ : 0 ≤ ξ) (z : Site4D Nf)
    (d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ‖siteGap U₁ z d.1.1 d.1.2 - siteGap U₂ z d.1.1 d.1.2‖ ^ 2 ≤ 2 * plaqGap U₁ U₂ (z, d) +
      8 * (squareSize l U₁ U₂ z ^ 2 * linkSize l ξ U₁ U₂ z ^ 2) := by
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = dev (plaquetteHolonomy4D U₁ (z, d)) := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p₂, p₂ = dev (plaquetteHolonomy4D U₂ (z, d)) := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = quat (U₁ (z, d.1.2)) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = quat (U₂ (z, d.1.2)) := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, b₁ = quat (U₁ (shiftSite4D z d.1.2, d.1.1)) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b₂, b₂ = quat (U₂ (shiftSite4D z d.1.2, d.1.1)) := ⟨_, rfl⟩
  have na₁ : ‖a₁‖ = 1 := by rw [ha₁, norm_quat]
  have na₂ : ‖a₂‖ = 1 := by rw [ha₂, norm_quat]
  have nb₁ : ‖b₁‖ = 1 := by rw [hb₁, norm_quat]
  have ka : ‖a₁ - a₂‖ ≤ linkSize l ξ U₁ U₂ z := by
    rw [ha₁, ha₂]
    exact link_le_linkSize hξ (mem_nearLinks (close_self l z) (close_shift hl z d.1.2))
  have kb : ‖b₁ - b₂‖ ≤ linkSize l ξ U₁ U₂ z := by
    rw [hb₁, hb₂]
    exact link_le_linkSize hξ (mem_nearLinks (close_shift hl z d.1.2)
      (close_shift_shift hl z (ne_of_lt d.2).symm))
  have kp : ‖p₂‖ ≤ squareSize l U₁ U₂ z := by
    rw [hp₂]
    exact (square_le_squareSize (self_mem_nearSquares hl (z, d))).2
  have q0 : 0 ≤ squareSize l U₁ U₂ z := Real.sqrt_nonneg _
  have e1 : siteGap U₁ z d.1.1 d.1.2 - siteGap U₂ z d.1.1 d.1.2 =
      (p₁ - p₂) * (a₁ * b₁) + p₂ * ((a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)) := by
    rw [siteGap_eq, siteGap_eq, ← hp₁, ← hp₂, ← ha₁, ← ha₂, ← hb₁, ← hb₂]
    noncomm_ring
  have h1 : ‖(p₁ - p₂) * (a₁ * b₁)‖ = ‖p₁ - p₂‖ := by
    rw [norm_mul, norm_mul, na₁, nb₁, mul_one, mul_one]
  have h2 : ‖p₂ * ((a₁ - a₂) * b₁ + a₂ * (b₁ - b₂))‖ ≤
      squareSize l U₁ U₂ z * (2 * linkSize l ξ U₁ U₂ z) := by
    rw [norm_mul]
    refine mul_le_mul kp ?_ (norm_nonneg _) q0
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, nb₁, na₂, mul_one, one_mul]
    linarith only [ka, kb]
  have h3 : ‖p₁ - p₂‖ ^ 2 = plaqGap U₁ U₂ (z, d) := by
    rw [hp₁, hp₂, norm_sub_rev]
    rfl
  rw [e1, ← h3]
  have h5 := norm_add_le ((p₁ - p₂) * (a₁ * b₁)) (p₂ * ((a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)))
  rw [h1] at h5
  have h6 := pow_le_pow_left₀ (norm_nonneg _) (h5.trans (add_le_add le_rfl h2)) 2
  refine h6.trans ((add_sq_le).trans (le_of_eq ?_))
  ring

/-- **(3) `blockGap_le_sum`.** THE DIFFERENCES OF THE GAPS OF A BLOCK by the differences of its
    plaquettes and the sizes of its sites. -/
theorem blockGap_le_sum (hl : 0 < l) (hξ : 0 ≤ ξ) (y : Site4D Nc) :
    blockGap L U₁ U₂ y ≤ 4 * ∑ z ∈ blockOf L y, ∑ d, plaqGap U₁ U₂ (z, d) +
      96 * ∑ z ∈ blockOf L y, squareSize l U₁ U₂ z ^ 2 * linkSize l ξ U₁ U₂ z ^ 2 := by
  have h1 : ∀ z : Site4D Nf, ∑ a, ∑ b, ‖siteGap U₁ z a b - siteGap U₂ z a b‖ ^ 2 ≤
      4 * ∑ d, plaqGap U₁ U₂ (z, d) +
        96 * (squareSize l U₁ U₂ z ^ 2 * linkSize l ξ U₁ U₂ z ^ 2) := by
    intro z
    have h2 := sum_axes_eq (fun a b ↦ ‖siteGap U₁ z a b - siteGap U₂ z a b‖ ^ 2)
      (fun a b ↦ by
        rw [siteGap_swap U₁ z b a, siteGap_swap U₂ z b a, ← norm_neg]
        congr 2
        abel) fun a ↦ by
          have h3 : ∀ U : Link4D Nf → SU2Group, siteGap U z a a = 0 := fun U ↦ by
            unfold siteGap
            exact sub_self _
          rw [h3, h3, sub_self, norm_zero]
          norm_num
    have h5 : ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ‖siteGap U₁ z d.1.1 d.1.2 - siteGap U₂ z d.1.1 d.1.2‖ ^ 2 ≤
          ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (2 * plaqGap U₁ U₂ (z, d) +
            8 * (squareSize l U₁ U₂ z ^ 2 * linkSize l ξ U₁ U₂ z ^ 2)) :=
      sum_le_sum fun d _ ↦ gap_sub_le hl hξ z d
    have h6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, h6, nsmul_eq_mul, Nat.cast_ofNat] at h5
    refine (le_of_eq h2).trans ?_
    linarith only [h5]
  refine (sum_le_sum fun z _ ↦ h1 z).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold blockOf
  rfl

end Gain

/-! ## Section 4. The errors of one block -/

section BlockError

/-- The error of a site, with the parts of `ξ` apart. -/
theorem site_error_le {F S ξ v : ℝ} (ξ0 : 0 ≤ ξ) (F1 : √F ≤ 1) (S1 : √S ≤ 1) (ξ1 : ξ ≤ 1)
    (v1 : v ≤ 1) (hF : 0 ≤ F) :
    (√F + ξ) * (√S + (√F + ξ) + v) ≤ √F * √S + F + v * √F + 5 * ξ := by
  have e1 := Real.mul_self_sqrt hF
  have h1 := mul_le_mul_of_nonneg_left F1 ξ0
  have h2 := mul_le_mul_of_nonneg_left S1 ξ0
  have h3 := mul_le_mul_of_nonneg_left ξ1 ξ0
  have h5 := mul_le_mul_of_nonneg_left v1 ξ0
  linarith only [e1, h1, h2, h3, h5]

/-- The error of a block, in numbers. -/
theorem block_error_numbers {N t e v L k E₁ E₂ E₃ ε a : ℝ} (N1 : 1 ≤ N) (t0 : 0 ≤ t)
    (hv : v * L ^ 2 ≤ k) (h1 : E₁ ≤ √N * t * (√(81 * N) * √e)) (h2 : E₂ ≤ N * t ^ 2)
    (h3 : E₃ ≤ L ^ 2 * (√N * t)) (v0 : 0 ≤ v) (hε : 9 * √e + t + k ≤ a * ε) :
    E₁ + E₂ + v * E₃ ≤ N * t * (a * ε) := by
  have N0 : 0 ≤ N := zero_le_one.trans N1
  have hN := Real.mul_self_sqrt N0
  have h5 : √(81 * N) = 9 * √N := by
    have h6 : (81 : ℝ) * N = 9 ^ 2 * N := by norm_num
    rw [h6, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h7 : √N * t * (√(81 * N) * √e) = N * t * (9 * √e) := by
    rw [h5]
    linear_combination 9 * t * √e * hN
  have h8 : √N ≤ N := by
    have h9 := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr N1) (Real.sqrt_nonneg N)
    rw [mul_one, hN] at h9
    exact h9
  have h9 : v * E₃ ≤ N * t * k := by
    have h10 := mul_le_mul_of_nonneg_left h3 v0
    have h11 : v * (L ^ 2 * (√N * t)) = v * L ^ 2 * (√N * t) := by ring
    have h12 := mul_le_mul_of_nonneg_right hv (mul_nonneg (Real.sqrt_nonneg N) t0)
    have h13 : 0 ≤ k := (mul_nonneg v0 (sq_nonneg L)).trans hv
    have h14 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 t0) h13
    rw [h11] at h10
    linarith only [h10, h12, h14]
  have h15 := mul_le_mul_of_nonneg_left hε (mul_nonneg N0 t0)
  rw [h7] at h1
  linarith only [h1, h2, h9, h15]

variable {Nf Nc : Fin 4 → ℕ} {L J m l : ℕ} {y₀ : Site4D Nc} {c : Pt}
  {α₁ α₂ δ e σ κ s₁ ξ : ℝ} {U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)]

/-- **(4) `siteError`.** The error of a site in the exchange over an action: the square of the
    difference of the links near it times the number of the site, with one slope for all sites. -/
def siteError (κ : ℝ) (L l : ℕ) (ξ : ℝ) (U₁ U₂ : Link4D Nf → SU2Group) (z : Site4D Nf) : ℝ :=
  linkSize l ξ U₁ U₂ z ^ 2 *
    siteSize (squareSize l U₁ U₂ z) (linkSize l ξ U₁ U₂ z) (κ * l / (2 * L))

theorem siteError_nonneg (κ : ℝ) (L l : ℕ) (ξ : ℝ) (U₁ U₂ : Link4D Nf → SU2Group)
    (z : Site4D Nf) : 0 ≤ siteError κ L l ξ U₁ U₂ z :=
  mul_nonneg (sq_nonneg _)
    (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (sq_nonneg _))

/-- The number in the error of a block. -/
def blockNumber (l : ℕ) : ℝ := 9 * (1 + (l : ℝ) ^ 2) * (250000 * nearNumber l)

variable [∀ μ, NeZero (Nc μ)]

/-- The sites of the blocks of the window are outer sites. -/
theorem block_outer (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hm : ∀ μ, m + 4 ≤ Nc μ)
    (h14 : 14 ≤ m) (hc : c ∈ Win 4 (m - 4)) {z : Site4D Nf} (hz : z ∈ blockOf L (pt y₀ c)) :
    z ∈ outerSet L m l y₀ := by
  have hW := mem_win.mp hc
  have h1 := (block_iff hL hNf fun μ ↦ by
    have h2 := (hW μ).2
    have h3 := hm μ
    omega).mp hz
  refine mem_heightSet.mpr fun μ ↦ ?_
  obtain ⟨n1, n2, n3, n4⟩ := window_heights (hNf μ) (hm μ) h14
  have h2 := block_heights hL h1 μ
  have h3 := Nat.mul_le_mul_left L (hW μ).1
  have h5 := Nat.mul_le_mul_left L (hW μ).2
  omega

/-- The sizes of the two fields near an outer site are at most one. -/
theorem sizes_le_one (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) (h14 : 14 ≤ m)
    (hl : 4 * l ≤ L) (e1 : 81 * e ≤ 1) {z : Site4D Nf} (hz : z ∈ outerSet L m l y₀) :
    √(linkFour l U₁ U₂ z) ≤ 1 ∧ √(squareSum l U₁ U₂ z) ≤ 1 := by
  obtain ⟨h1, h2⟩ := sizes_outer Q h14 hl hz
  exact ⟨h1.trans (pow_le_one₀ (mul_nonneg (by norm_num) Q.s0) (Q.s1.trans (by norm_num))),
    Real.sqrt_le_one.mpr (h2.trans e1)⟩

/-- **(4) `block_error_le`.** THE ERRORS OF THE SITES OF ONE BLOCK add up to at most a number for
    `l` times the closeness of the two pairs at its coarse site and the small number of the
    exchange, up to `5 L ^ 4 ξ`. -/
theorem block_error_le (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) (h14 : 14 ≤ m)
    (hl : 4 * l ≤ L) (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 1) (e1 : 81 * e ≤ 1) (hc : c ∈ Win 4 (m - 4)) :
    ∑ z ∈ blockOf L (pt y₀ c), siteError κ L l ξ U₁ U₂ z ≤
      blockNumber l * (smallNumber α₁ α₂ e κ s₁ * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)) +
        5 * ((L : ℝ) ^ 4 * ξ) := by
  classical
  have P := Q.pairs
  have hL := pairs_side P
  have h4 := pairs_four P
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hl' : (4 : ℝ) * l ≤ L := by exact_mod_cast hl
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hW := mem_win.mp hc
  have c1 : ∀ μ, 1 ≤ c μ := fun μ ↦ le_trans (by norm_num) (hW μ).1
  have c2 : ∀ μ, c μ + 2 ≤ Nc μ := fun μ ↦ by
    have h1 := (hW μ).2
    have h2 := P.room μ
    omega
  have k0 := Q.k0
  have k1 := Q.k1
  have s0 := Q.s0
  have s1 := Q.s1
  obtain ⟨S, hS⟩ : ∃ S, S = closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    rw [hS]
    exact closeSq_nonneg J L U₁ U₂ r₁ r₂ _
  have Ss : √S ≤ s₁ := by
    rw [hS]
    exact close_le Q hc
  obtain ⟨t, ht⟩ : ∃ t, t = (500 * √S) ^ 2 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by
    rw [ht]
    exact sq_nonneg _
  have tS : t = 250000 * S := by
    rw [ht, mul_pow, Real.sq_sqrt S0]
    norm_num
  have t1 : t ≤ 500 * s₁ := by
    have h1 : 500 * √S ≤ 500 * s₁ := mul_le_mul_of_nonneg_left Ss (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans s1)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg S) : 0 ≤ 500 * √S)
    rw [ht, sq]
    linarith only [h1, h2, s0]
  have n1 := nearNumber_ge l
  have n0 : 0 ≤ nearNumber l := zero_le_one.trans n1
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (κ * l / (2 * L)) ^ 2 := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by
    rw [hv]
    exact sq_nonneg _
  have vL : v * (L : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 * κ := by
    have h1 : v * (L : ℝ) ^ 2 = (κ * l / 2) ^ 2 * ((L : ℝ) / L) ^ 2 := by
      rw [hv]
      ring
    rw [h1, div_self hL'.ne', one_pow, mul_one]
    have h2 : κ * κ ≤ κ * 1 := mul_le_mul_of_nonneg_left (k1.trans (by norm_num)) k0.le
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (l : ℝ))
    have h5 := mul_nonneg (sq_nonneg (l : ℝ)) k0.le
    linarith only [h3, h5]
  have v1 : v ≤ 1 := by
    have h1 : κ * l / (2 * L) ≤ 1 := by
      rw [div_le_one₀ (by linarith only [hL'])]
      have h2 := mul_le_mul_of_nonneg_right (k1.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)) l0
      linarith only [h2, hl', l0]
    rw [hv]
    exact pow_le_one₀ (div_nonneg (mul_nonneg k0.le l0) (by linarith only [hL'])) h1
  -- the sums of the parts
  have hF : ∑ z ∈ blockOf L (pt y₀ c), linkFour l U₁ U₂ z ≤ (√(nearNumber l) * t) ^ 2 := by
    refine (sum_linkFour_le hL P.grid hl c1 c2 U₁ U₂).trans ?_
    rw [mul_pow, Real.sq_sqrt n0]
    refine mul_le_mul_of_nonneg_left ?_ n0
    refine (links_near hL P.grid h4 Q.gauge (nearPair_close Q hc)).trans (le_of_eq ?_)
    rw [ht, hS]
    ring
  have hG : ∑ z ∈ blockOf L (pt y₀ c), squareSum l U₁ U₂ z ≤
      (√(81 * nearNumber l) * √e) ^ 2 := by
    have low : ∀ {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group},
        Calm α₁ α₂ L m y₀ δ e σ U r V → nearSum 1 (blockPlaq L U) (pt y₀ c) ≤ 81 * e := by
      intro U r p
      refine (nearSum_le (n := 1) (B := e) fun y' hy' ↦ ?_).trans (le_of_eq (by norm_num))
      exact (parts_le P.a₁ P.a₂ hL (calm_near p (by norm_num) (Nat.sub_le m 4) hc y' hy')).1
    have h1 := sum_squareSum_le hL P.grid h4 hl c1 c2 U₁ U₂ (y₀ := y₀)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (low P.first) (low P.second)) n0
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) n0), Real.sq_sqrt P.e0]
    linarith only [h1, h2]
  have hC : ∑ _z ∈ blockOf (Nf := Nf) L (pt y₀ c), (1 : ℝ) ≤ ((L : ℝ) ^ 2) ^ 2 := by
    rw [sum_const, nsmul_eq_mul, mul_one, card_blockOf hL P.grid h4]
    exact le_of_eq (by ring)
  have a0 : 0 ≤ √(nearNumber l) * t := mul_nonneg (Real.sqrt_nonneg _) t0
  have E₁ := sum_sqrt_mul_le (blockOf L (pt y₀ c)) (fun z ↦ linkFour_nonneg l U₁ U₂ z)
    (fun z ↦ squareSum_nonneg l U₁ U₂ z) a0
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hF hG
  have E₃ := sum_sqrt_mul_le (blockOf (Nf := Nf) L (pt y₀ c)) (f := fun _ ↦ 1)
    (g := fun z ↦ linkFour l U₁ U₂ z) (fun _ ↦ zero_le_one) (fun z ↦ linkFour_nonneg l U₁ U₂ z)
      (sq_nonneg (L : ℝ)) a0 hC hF
  have E₄ : ∑ z ∈ blockOf L (pt y₀ c), √(linkFour l U₁ U₂ z) ≤
      (L : ℝ) ^ 2 * (√(nearNumber l) * t) := by
    refine le_trans (le_of_eq (sum_congr rfl fun z _ ↦ ?_)) E₃
    rw [Real.sqrt_one, one_mul]
  have E₂ := hF
  rw [mul_pow, Real.sq_sqrt n0] at E₂
  -- the small number
  have hε : 9 * √e + t + (l : ℝ) ^ 2 * κ ≤
      9 * (1 + (l : ℝ) ^ 2) * smallNumber α₁ α₂ e κ s₁ := by
    have h1 : √e ≤ √(partNumber α₁ α₂ * e) := by
      refine Real.sqrt_le_sqrt ?_
      have h2 : 1 ≤ partNumber α₁ α₂ := by
        have h3 := (one_div_pos.mpr P.a₁).le
        have h5 := (one_div_pos.mpr P.a₂).le
        unfold partNumber
        linarith only [h3, h5]
      have h3 := mul_le_mul_of_nonneg_right h2 P.e0
      rwa [one_mul] at h3
    have h2 := Real.sqrt_nonneg e
    have h3 : √e + κ + t ≤ smallNumber α₁ α₂ e κ s₁ := by
      unfold smallNumber
      linarith only [h1, t1]
    have h5 := mul_le_mul_of_nonneg_left h3
      (by linarith only [sq_nonneg (l : ℝ)] : 0 ≤ 9 * (1 + (l : ℝ) ^ 2))
    have h6 := mul_nonneg (sq_nonneg (l : ℝ)) (add_nonneg h2 t0)
    have h7 := mul_nonneg (sq_nonneg (l : ℝ)) k0.le
    have k3 := k0.le
    linarith only [h5, h6, h7, h2, t0, k3]
  have key := block_error_numbers n1 t0 vL E₁ E₂ E₄ v0 hε
  -- the sum of the errors
  have h1 : ∑ z ∈ blockOf L (pt y₀ c), siteError κ L l ξ U₁ U₂ z ≤
      ∑ z ∈ blockOf L (pt y₀ c), (√(linkFour l U₁ U₂ z) * √(squareSum l U₁ U₂ z) +
        linkFour l U₁ U₂ z + v * √(linkFour l U₁ U₂ z) + 5 * ξ) := by
    refine sum_le_sum fun z hz ↦ ?_
    obtain ⟨h2, h3⟩ := sizes_le_one Q h14 hl e1 (block_outer hL P.grid P.room h14 hc hz)
    have h5 := site_error_le ξ0 h2 h3 ξ1 v1 (linkFour_nonneg l U₁ U₂ z)
    unfold siteError siteSize squareSize
    rw [sq_linkSize ξ0, ← hv]
    exact h5
  refine h1.trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    card_blockOf hL P.grid h4]
  have h2 : nearNumber l * t * (9 * (1 + (l : ℝ) ^ 2) * smallNumber α₁ α₂ e κ s₁) =
      blockNumber l * (smallNumber α₁ α₂ e κ s₁ * S) := by
    unfold blockNumber
    rw [tS]
    ring
  rw [h2] at key
  rw [← hS]
  linarith only [key]

end BlockError

/-! ## Section 5. The sums over the window -/

section Sums

variable {Nf Nc : Fin 4 → ℕ} {L J m l R : ℕ} {y₀ : Site4D Nc} {b₀ c c₀ : Pt}
  {α₁ α₂ δ e σ κ s₁ T₀ : ℝ} {U₁ U₂ : Link4D Nf → SU2Group}
  {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- The weight of the part at the sites of a block in the middle of the window. -/
theorem block_weight (k0 : 0 < κ) (k1 : κ ≤ 1 / 2) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hm : ∀ μ, m + 4 ≤ Nc μ) (hc : c ∈ Win 6 (m - 6)) {z : Site4D Nf}
    (hz : z ∈ blockOf L (pt y₀ c)) :
    1 / 2 * swapWeight κ L m y₀ b₀ c ≤ partWeight (finePart κ L m y₀ b₀) z ∧
      partWeight (finePart κ L m y₀ b₀) z ≤ 3 / 2 * swapWeight κ L m y₀ b₀ c := by
  have hW := mem_win.mp hc 0
  have c1 : c ∈ Win 5 (m - 5) := win_mono (by norm_num) (by omega) hc
  have h1 : NearBlock L (pt y₀ c) z := by
    refine ⟨fun _ ↦ 1, fun μ ↦ ?_⟩
    rw [mem_blockOf.mp hz]
    exact congrArg (pt y₀ c μ + ·) Nat.cast_one.symm
  obtain ⟨a, ha, h2⟩ := exists_place hL hNf (pt y₀ c) h1
  rw [h2]
  exact slow_weight (slow_of_win k0 k1 hL hNf hm y₀ b₀ c1) ha

omit [∀ μ, NeZero (Nc μ)] in
theorem swapWeight_quarter (c : Pt) : swapWeight κ L m y₀ b₀ c ≤ 1 / 4 := weight_le_quarter _

/-- The error of an outer site is at most eight. -/
theorem siteError_le_eight (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V) (h14 : 14 ≤ m)
    (hl : 4 * l ≤ L) (e1 : 81 * e ≤ 1) {ξ : ℝ} (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 1) {z : Site4D Nf}
    (hz : z ∈ outerSet L m l y₀) : siteError κ L l ξ U₁ U₂ z ≤ 8 := by
  have hL := pairs_side Q.pairs
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hl' : (4 : ℝ) * l ≤ L := by exact_mod_cast hl
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  obtain ⟨h1, h2⟩ := sizes_le_one Q h14 hl e1 hz
  have h3 : κ * l / (2 * L) ≤ 1 := by
    rw [div_le_one₀ (by linarith only [hL'])]
    have h5 := mul_le_mul_of_nonneg_right (Q.k1.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)) l0
    linarith only [h5, hl', l0]
  have h5 : (κ * l / (2 * L)) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_nonneg (mul_nonneg Q.k0.le l0) (by linarith only [hL'])) h3
  have h6 := Real.sqrt_nonneg (linkFour l U₁ U₂ z)
  have h7 : siteError κ L l ξ U₁ U₂ z ≤ 2 * 4 := by
    unfold siteError siteSize squareSize
    rw [sq_linkSize ξ0]
    refine mul_le_mul (by linarith only [h1, ξ1]) (by linarith only [h1, h2, ξ1, h5]) ?_
      (by norm_num)
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (add_nonneg h6 ξ0)) (sq_nonneg _)
  exact h7.trans (by norm_num)

/-- The parts near the wall at the sites of the outer blocks. -/
theorem block_weight_rim (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hm : ∀ μ, m + 4 ≤ Nc μ) (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (hc : c ∈ Win 4 (m - 4))
    (hc' : c ∉ Win 6 (m - 6)) {z : Site4D Nf} (hz : z ∈ blockOf L (pt y₀ c)) :
    partWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) z ≤ 1 / 2 * decay κ L ^ (L * R) := by
  have hW := mem_win.mp hc 0
  have h1 : NearBlock L (pt y₀ c) z := by
    refine ⟨fun _ ↦ 1, fun μ ↦ ?_⟩
    rw [mem_blockOf.mp hz]
    exact congrArg (pt y₀ c μ + ·) Nat.cast_one.symm
  have h2 := (rim_parts k0 k1 hL hNf hm hc₀ (win_mono (by norm_num) (Nat.sub_le m 4) hc) hc').1 z h1
  have h3 := (placePart_bounds (m := m) (b₀ := fun i ↦ L * c₀ i) k0 k1 hL
    (rel (blockBase L y₀) z)).1
  refine le_trans ?_ h2
  exact mul_le_of_le_one_right h3 (sub_le_self 1 h3)

/-- **(5) `sum_inner_le`.** THE ERRORS OF ALL INNER SITES with the weight of the part. -/
theorem sum_inner_le (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (hl : 4 * l ≤ L) (e1 : 81 * e ≤ 1) :
    ∑ z ∈ innerSet L m l y₀, partWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) z *
        siteError κ L l (decay κ L ^ (L * R)) U₁ U₂ z ≤
      3 / 2 * (blockNumber l * (smallNumber α₁ α₂ e κ s₁ *
        winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂))) +
          4 * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R))) := by
  classical
  have P := Q.pairs
  have hL := pairs_side P
  have h4 := pairs_four P
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  have h14 : 14 ≤ m := by
    have h1 := mem_win.mp hc₀ 0
    omega
  obtain ⟨q0, q1, -, -⟩ := decay_facts Q.k0 k2 hL
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = decay κ L ^ (L * R) := ⟨_, rfl⟩
  have ξ0 : 0 ≤ ξ := by
    rw [hξ]
    exact pow_nonneg q0.le _
  have ξ1 : ξ ≤ 1 := by
    rw [hξ]
    exact pow_le_one₀ q0.le q1
  rw [← hξ]
  have X0 : 0 ≤ (L : ℝ) ^ 4 * ξ := mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 4) ξ0
  obtain ⟨W, hW⟩ : ∃ W : Site4D Nf → ℝ, W = partWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) :=
    ⟨_, rfl⟩
  have W0 : ∀ z, 0 ≤ W z := fun z ↦ by
    have h1 := placePart_bounds (m := m) (b₀ := fun i ↦ L * c₀ i) Q.k0 k2 hL
      (rel (blockBase L y₀) z)
    rw [hW]
    exact mul_nonneg h1.1 (sub_nonneg.mpr (h1.2.trans (by norm_num)))
  rw [← hW]
  -- the inner sites lie in the blocks of the window
  have hsub : innerSet (Nf := Nf) L m l y₀ ⊆ blocksSet L y₀ 4 (m - 4) := fun z hz ↦ by
    refine mem_blocksSet.mpr (mem_win.mpr fun μ ↦ ?_)
    obtain ⟨n1, n2, n3, n4⟩ := window_heights (P.grid μ) (P.room μ) h14
    have h1 := mem_heightSet.mp hz μ
    change 4 ≤ rel (blockBase L y₀) z μ / L ∧ rel (blockBase L y₀) z μ / L ≤ m - 4
    constructor
    · refine (Nat.le_div_iff_mul_le hL).mpr ?_
      omega
    · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr ?_)
      have h2 : (m - 4).succ * L = L * (m - 4) + L := by
        rw [Nat.succ_mul, Nat.mul_comm]
      rw [h2]
      omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦
    mul_nonneg (W0 z) (siteError_nonneg κ L l ξ U₁ U₂ z)).trans ?_
  have hj : ∀ μ, m - 4 < Nc μ := fun μ ↦ by
    have h1 := P.room μ
    omega
  rw [← sum_blocks_eq hL P.grid y₀ hj]
  -- one block
  have one : ∀ c ∈ Win 4 (m - 4), ∑ z ∈ blockOf L (pt y₀ c), W z * siteError κ L l ξ U₁ U₂ z ≤
      (if c ∈ Win 6 (m - 6) then 3 / 2 * (blockNumber l * (smallNumber α₁ α₂ e κ s₁ *
        (swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)))) else 0) +
          4 * ((L : ℝ) ^ 4 * ξ) := by
    intro c hc
    by_cases hc' : c ∈ Win 6 (m - 6)
    · simp only [hc', ↓reduceIte]
      have w0 := swapWeight_nonneg (m := m) (y₀ := y₀) (b₀ := fun i ↦ L * c₀ i) Q.k0 k2 hL c
      have w1 := swapWeight_quarter (κ := κ) (L := L) (m := m) (y₀ := y₀)
        (b₀ := fun i ↦ L * c₀ i) c
      have h1 : ∑ z ∈ blockOf L (pt y₀ c), W z * siteError κ L l ξ U₁ U₂ z ≤
          3 / 2 * swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c *
            ∑ z ∈ blockOf L (pt y₀ c), siteError κ L l ξ U₁ U₂ z := by
        rw [mul_sum]
        refine sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right ?_
          (siteError_nonneg κ L l ξ U₁ U₂ z)
        rw [hW]
        exact (block_weight Q.k0 Q.k1 hL P.grid P.room hc' hz).2
      have h2 := mul_le_mul_of_nonneg_left (block_error_le Q h14 hl ξ0 ξ1 e1 hc)
        (mul_nonneg (by norm_num) w0 : 0 ≤ 3 / 2 * swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c)
      have h3 := mul_le_mul_of_nonneg_right w1 X0
      linarith only [h1, h2, h3, X0]
    · simp only [hc', ↓reduceIte]
      rw [zero_add]
      have h1 : ∑ z ∈ blockOf L (pt y₀ c), W z * siteError κ L l ξ U₁ U₂ z ≤
          ∑ _z ∈ blockOf (Nf := Nf) L (pt y₀ c), 1 / 2 * ξ * 8 := by
        refine sum_le_sum fun z hz ↦ mul_le_mul ?_
          (siteError_le_eight Q h14 hl e1 ξ0 ξ1 (block_outer hL P.grid P.room h14 hc hz))
            (siteError_nonneg κ L l ξ U₁ U₂ z) (mul_nonneg (by norm_num) ξ0)
        rw [hW, hξ]
        exact block_weight_rim Q.k0 k2 hL P.grid P.room hc₀ hc hc' hz
      rw [sum_const, nsmul_eq_mul, card_blockOf hL P.grid h4] at h1
      refine h1.trans (le_of_eq ?_)
      ring
  refine (sum_le_sum one).trans ?_
  have hsub6 : Win 6 (m - 6) ⊆ Win 4 (m - 4) := fun c hc ↦ win_mono (by norm_num) (by omega) hc
  have hcard : (#(Win 4 (m - 4)) : ℝ) ≤ (m : ℝ) ^ 4 := by
    rw [← card_win_one m]
    exact_mod_cast card_le_card fun c hc ↦ win_mono (by norm_num) (Nat.sub_le m 4) hc
  rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hsub6, sum_const, nsmul_eq_mul]
  have h5 := mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num) X0 : 0 ≤
    4 * ((L : ℝ) ^ 4 * ξ))
  have h6 : ∑ c ∈ Win 6 (m - 6), 3 / 2 * (blockNumber l * (smallNumber α₁ α₂ e κ s₁ *
      (swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)))) =
        3 / 2 * (blockNumber l * (smallNumber α₁ α₂ e κ s₁ *
          winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂))) := by
    unfold winSum
    rw [mul_sum, mul_sum, mul_sum]
  rw [h6]
  linarith only [h5]

omit [∀ μ, NeZero (Nc μ)] in
/-- **(5) `sum_rim_le`.** THE WEIGHTS OF THE SITES THAT ARE NOT DEEP in the window. -/
theorem sum_rim_le (k0 : 0 < κ) (k1 : κ ≤ 1) (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hm : ∀ μ, m + 4 ≤ Nc μ) (hl : 4 * l ≤ L) (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (T0 : 0 < T₀)
    (T1 : T₀ ≤ 1) :
    ∑ z ∈ (outerSet L m l y₀ \ deepSet L m l y₀ : Finset (Site4D Nf)),
        siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀)
          (decay κ L ^ (L * R) / √T₀) z ≤
      (m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R)) / √T₀ := by
  classical
  have h14 : 14 ≤ m := by
    have h1 := mem_win.mp hc₀ 0
    omega
  have q0 := (decay_facts k0 k1 hL).1
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = decay κ L ^ (L * R) := ⟨_, rfl⟩
  have ξ0 : 0 ≤ ξ := by
    rw [hξ]
    exact pow_nonneg q0.le _
  have r0 : 0 < √T₀ := Real.sqrt_pos.mpr T0
  have r1 : √T₀ ≤ 1 := Real.sqrt_le_one.mpr T1
  have x0 : 0 ≤ ξ / √T₀ := div_nonneg ξ0 r0.le
  have x1 : ξ ≤ ξ / √T₀ := by
    rw [le_div_iff₀ r0]
    exact mul_le_of_le_one_right ξ0 r1
  rw [← hξ]
  have h1 : ∀ z ∈ outerSet (Nf := Nf) L m l y₀ \ deepSet L m l y₀,
      siteWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) (innerSet L m l y₀) (ξ / √T₀) z ≤
        ξ / √T₀ := by
    intro z hz
    obtain ⟨h2, h3⟩ := mem_sdiff.mp hz
    unfold siteWeight
    split_ifs
    · have h5 := part_near_wall k0 k1 hL hNf hm hl hc₀ h2 h3 (close_self l z)
      rw [← hξ] at h5
      have h6 := (placePart_bounds (m := m) (b₀ := fun i ↦ L * c₀ i) k0 k1 hL
        (rel (blockBase L y₀) z)).1
      have h7 : finePart κ L m y₀ (fun i ↦ L * c₀ i) z *
          (1 - finePart κ L m y₀ (fun i ↦ L * c₀ i) z) ≤ finePart κ L m y₀ (fun i ↦ L * c₀ i) z :=
        mul_le_of_le_one_right h6 (sub_le_self 1 h6)
      linarith only [h5, h7, x1]
    · exact le_rfl
  have h2 : ((outerSet (Nf := Nf) L m l y₀ \ deepSet L m l y₀).card : ℝ) ≤
      (m : ℝ) ^ 4 * (L : ℝ) ^ 4 := by
    have h3 : (outerSet (Nf := Nf) L m l y₀ \ deepSet L m l y₀).card ≤ (m * L) ^ 4 := by
      refine (card_le_card sdiff_subset).trans ((card_heightSet_le _ _ _).trans ?_)
      refine Nat.pow_le_pow_left ?_ 4
      have h5 : (m - 3) * L + 3 * L = m * L := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have h6 : ((outerSet (Nf := Nf) L m l y₀ \ deepSet L m l y₀).card : ℝ) ≤
        (((m * L) ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr h3
    refine h6.trans (le_of_eq ?_)
    rw [Nat.cast_pow, Nat.cast_mul, mul_pow]
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h2 x0).trans (le_of_eq ?_)
  ring

/-- **(5) `gain_ge`.** WHAT THE EXCHANGE PAYS FOR THE PLAQUETTES. One eighth of the differences of
    the gaps, summed over the window with the weight of the exchange, is at most the differences of
    the plaquettes with the weight of the part at the deep sites, and the errors. -/
theorem gain_ge (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (h0 : 0 < l) (hl : 4 * l ≤ L) (e1 : 81 * e ≤ 1) :
    1 / 8 * winSum κ L m y₀ (fun i ↦ L * c₀ i) (blockGap L U₁ U₂) ≤
      ∑ P, onSet (deepSet L m l y₀) (partWeight (finePart κ L m y₀ fun i ↦ L * c₀ i)) P.1 *
          plaqGap U₁ U₂ P +
        12 * (blockNumber l * (smallNumber α₁ α₂ e κ s₁ *
          winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂))) +
            15 * ((m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R))) := by
  classical
  have P := Q.pairs
  have hL := pairs_side P
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  have h14 : 14 ≤ m := by
    have h1 := mem_win.mp hc₀ 0
    omega
  obtain ⟨q0, q1, -, -⟩ := decay_facts Q.k0 k2 hL
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = decay κ L ^ (L * R) := ⟨_, rfl⟩
  have ξ0 : 0 ≤ ξ := by
    rw [hξ]
    exact pow_nonneg q0.le _
  have ξ1 : ξ ≤ 1 := by
    rw [hξ]
    exact pow_le_one₀ q0.le q1
  rw [← hξ]
  have X0 : 0 ≤ (L : ℝ) ^ 4 * ξ := mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 4) ξ0
  obtain ⟨W, hW⟩ : ∃ W : Site4D Nf → ℝ, W = partWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) :=
    ⟨_, rfl⟩
  have W0 : ∀ z, 0 ≤ W z := fun z ↦ by
    have h1 := placePart_bounds (m := m) (b₀ := fun i ↦ L * c₀ i) Q.k0 k2 hL
      (rel (blockBase L y₀) z)
    rw [hW]
    exact mul_nonneg h1.1 (sub_nonneg.mpr (h1.2.trans (by norm_num)))
  rw [← hW]
  obtain ⟨G, hG⟩ : ∃ G : Site4D Nf → ℝ, ∀ z, G z = ∑ d, plaqGap U₁ U₂ (z, d) := ⟨_, fun _ ↦ rfl⟩
  have G0 : ∀ z, 0 ≤ G z := fun z ↦ by
    rw [hG]
    exact sum_nonneg fun _ _ ↦ plaqGap_nonneg _ _ _
  -- one coarse site
  have one : ∀ c ∈ Win 6 (m - 6), 1 / 8 * (swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c *
      blockGap L U₁ U₂ (pt y₀ c)) ≤ ∑ z ∈ blockOf L (pt y₀ c), W z * G z +
        12 * (blockNumber l * (smallNumber α₁ α₂ e κ s₁ * (swapWeight κ L m y₀
          (fun i ↦ L * c₀ i) c * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)))) +
            15 * ((L : ℝ) ^ 4 * ξ) := by
    intro c hc
    have c4 : c ∈ Win 4 (m - 4) := win_mono (by norm_num) (by omega) hc
    have w0 := swapWeight_nonneg (m := m) (y₀ := y₀) (b₀ := fun i ↦ L * c₀ i) Q.k0 k2 hL c
    have w1 := swapWeight_quarter (κ := κ) (L := L) (m := m) (y₀ := y₀) (b₀ := fun i ↦ L * c₀ i) c
    have h1 := blockGap_le_sum (L := L) (U₁ := U₁) (U₂ := U₂) h0 ξ0 (pt y₀ c)
    have h2 : ∑ z ∈ blockOf L (pt y₀ c), squareSize l U₁ U₂ z ^ 2 * linkSize l ξ U₁ U₂ z ^ 2 ≤
        ∑ z ∈ blockOf L (pt y₀ c), siteError κ L l ξ U₁ U₂ z := by
      refine sum_le_sum fun z hz ↦ ?_
      have h3 := (sizes_le_one Q h14 hl e1 (block_outer hL P.grid P.room h14 c4 hz)).2
      change squareSize l U₁ U₂ z ≤ 1 at h3
      have h5 : 0 ≤ squareSize l U₁ U₂ z := Real.sqrt_nonneg _
      have h6 := sq_nonneg (linkSize l ξ U₁ U₂ z)
      unfold siteError siteSize
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ h6
      have h7 := mul_le_mul_of_nonneg_left h3 h5
      linarith only [h7, h6, sq_nonneg (κ * l / (2 * L))]
    have h3 := block_error_le Q h14 hl ξ0 ξ1 e1 c4
    have h5 : 1 / 2 * swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c *
        ∑ z ∈ blockOf L (pt y₀ c), G z ≤ ∑ z ∈ blockOf L (pt y₀ c), W z * G z := by
      rw [mul_sum]
      refine sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right ?_ (G0 z)
      rw [hW]
      exact (block_weight Q.k0 Q.k1 hL P.grid P.room hc hz).1
    rw [sum_congr rfl fun z _ ↦ (hG z).symm] at h1
    have h6 := mul_le_mul_of_nonneg_left h1 w0
    have h7 := mul_le_mul_of_nonneg_left (h2.trans h3) w0
    have h8 := mul_le_mul_of_nonneg_right w1 X0
    linarith only [h5, h6, h7, h8]
  have h1 := sum_le_sum one
  have hj : ∀ μ, m - 6 < Nc μ := fun μ ↦ by
    have h2 := P.room μ
    omega
  rw [sum_add_distrib, sum_add_distrib, sum_blocks_eq hL P.grid y₀ hj, sum_const,
    nsmul_eq_mul] at h1
  have hcard : (#(Win 6 (m - 6)) : ℝ) ≤ (m : ℝ) ^ 4 := card_inner_le m
  have h2 := mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num) X0 : 0 ≤
    15 * ((L : ℝ) ^ 4 * ξ))
  have h3 : ∑ c ∈ Win 6 (m - 6), 1 / 8 * (swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c *
      blockGap L U₁ U₂ (pt y₀ c)) =
        1 / 8 * winSum κ L m y₀ (fun i ↦ L * c₀ i) (blockGap L U₁ U₂) := by
    unfold winSum
    rw [mul_sum]
  have h5 : ∑ c ∈ Win 6 (m - 6), 12 * (blockNumber l * (smallNumber α₁ α₂ e κ s₁ *
      (swapWeight κ L m y₀ (fun i ↦ L * c₀ i) c * closeSq J L U₁ U₂ r₁ r₂ (pt y₀ c)))) =
        12 * (blockNumber l * (smallNumber α₁ α₂ e κ s₁ *
          winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂))) := by
    unfold winSum
    rw [mul_sum, mul_sum, mul_sum]
  rw [h3, h5] at h1
  -- the blocks in the middle are deep
  have h6 : ∑ z ∈ blocksSet L y₀ 6 (m - 6), W z * G z ≤
      ∑ P, onSet (deepSet L m l y₀) W P.1 * plaqGap U₁ U₂ P := by
    have h7 : blocksSet (Nf := Nf) L y₀ 6 (m - 6) ⊆ deepSet L m l y₀ := fun z hz ↦ by
      refine mem_heightSet.mpr fun μ ↦ ?_
      obtain ⟨n1, n2, n3, n4⟩ := window_heights (P.grid μ) (P.room μ) h14
      have h8 := block_heights (y₀ := y₀) (z := z) hL rfl μ
      have h9 := mem_win.mp (mem_blocksSet.mp hz) μ
      have h10 := Nat.mul_le_mul_left L h9.1
      have h11 := Nat.mul_le_mul_left L h9.2
      have h12 : L * (m - 6) = L * (m - 7) + L := by
        rw [show m - 6 = m - 7 + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    have h8 : ∑ P : Plaquette4D Nf, onSet (deepSet L m l y₀) W P.1 * plaqGap U₁ U₂ P =
        ∑ z, onSet (deepSet L m l y₀) W z * G z := by
      have h9 : ∑ P : Plaquette4D Nf, onSet (deepSet L m l y₀) W P.1 * plaqGap U₁ U₂ P =
          ∑ z, ∑ d, onSet (deepSet L m l y₀) W z * plaqGap U₁ U₂ (z, d) :=
        Fintype.sum_prod_type _
      rw [h9]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [hG, mul_sum]
    rw [h8]
    have h10 : ∀ z, 0 ≤ onSet (deepSet L m l y₀) W z * G z := fun z ↦
      mul_nonneg (onSet_nonneg (fun y _ ↦ W0 y) z) (G0 z)
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ
      (blocksSet L y₀ 6 (m - 6))) fun z _ _ ↦ h10 z)
    exact sum_congr rfl fun z hz ↦ by rw [onSet_mem (h7 hz)]
  linarith only [h1, h2, h6]

end Sums

/-! ## Section 6. What the exchange of the two pairs pays -/

section Paid

/-- **(6) `pay_numbers`.** The last step in numbers: the exchange over the action, the rest of the
    energy, the gain of the plaquettes, the errors of the inner sites and of the rim. -/
theorem pay_numbers {α c K₁ K₂ P Q N r B G D I W S X d E ρ a b : ℝ} (hα : 0 < α) (hc : 0 < c)
    (K1 : 0 ≤ K₁) (K2 : 0 ≤ K₂) (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (N0 : 0 ≤ N) (r0 : 0 < r) (B0 : 0 ≤ B)
    (G0 : 0 ≤ G) (S0 : 0 ≤ S) (X0 : 0 ≤ X) (d0 : 0 ≤ d) (E0 : 0 ≤ E)
    (h1 : a + c * D ≤ b + K₁ * I + K₂ * W + E)
    (h2 : b + 1 / 2 * (α * G) ≤ a + P * S + 2 * d + Q * X)
    (h3 : 1 / 8 * B ≤ D + 12 * (N * S) + 15 * X) (h4 : I ≤ 3 / 2 * (N * S) + 4 * X)
    (h5 : W ≤ X / r) (hρ : X + d + E ≤ ρ) :
    B + G ≤ (8 / c + 2 / α) *
      (P + (3 / 2 * K₁ + 12 * c) * N + (Q + 4 * K₁ + 15 * c + K₂ / r) + 2) * (S + ρ) := by
  obtain ⟨A, hA⟩ : ∃ A, A = P + (3 / 2 * K₁ + 12 * c) * N := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Q + 4 * K₁ + 15 * c + K₂ / r := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    rw [hA]
    exact add_nonneg P0 (mul_nonneg (by linarith only [K1, hc]) N0)
  have Z0 : 0 ≤ Z := by
    have h6 := div_nonneg K2 r0.le
    rw [hZ]
    linarith only [Q0, K1, hc, h6]
  have ρ0 : 0 ≤ ρ := by linarith only [X0, d0, E0, hρ]
  have k1 := mul_le_mul_of_nonneg_left h3 hc.le
  have k2 := mul_le_mul_of_nonneg_left h4 K1
  have k3 := mul_le_mul_of_nonneg_left h5 K2
  have e3 : K₂ * (X / r) = K₂ / r * X := by ring
  have e1 : A * S = P * S + (3 / 2 * K₁ + 12 * c) * (N * S) := by
    rw [hA]
    ring
  have e2 : Z * X = Q * X + 4 * (K₁ * X) + 15 * (c * X) + K₂ / r * X := by
    rw [hZ]
    ring
  have low : c / 8 * B + α / 2 * G ≤ A * S + Z * X + 2 * d + E := by
    rw [e3] at k3
    rw [e1, e2]
    linarith only [h1, h2, k1, k2, k3]
  have k4 := mul_le_mul_of_nonneg_left (by linarith only [d0, E0, hρ] : X ≤ ρ) Z0
  have k5 := mul_nonneg A0 ρ0
  have k6 := mul_nonneg Z0 S0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (A + Z + 2) * (S + ρ) := ⟨_, rfl⟩
  have key : c / 8 * B + α / 2 * G ≤ Y := by
    have e5 : Y = A * S + A * ρ + Z * S + Z * ρ + 2 * S + 2 * ρ := by
      rw [hY]
      ring
    rw [e5]
    linarith only [low, k4, k5, k6, S0, X0, E0, hρ]
  have g1 : c / 8 * B ≤ Y := by linarith only [key, mul_nonneg (half_pos hα).le G0]
  have g2 : α / 2 * G ≤ Y := by
    linarith only [key, mul_nonneg (div_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 8)) B0]
  have g3 : B ≤ 8 / c * Y := by
    have h6 := mul_le_mul_of_nonneg_left g1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hc.le)
    have h7 : 8 / c * (c / 8 * B) = c / c * B := by ring
    rwa [h7, div_self hc.ne', one_mul] at h6
  have g4 : G ≤ 2 / α * Y := by
    have h6 := mul_le_mul_of_nonneg_left g2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα.le)
    have h7 : 2 / α * (α / 2 * G) = α / α * G := by ring
    rwa [h7, div_self hα.ne', one_mul] at h6
  have e6 : (8 / c + 2 / α) *
      (P + (3 / 2 * K₁ + 12 * c) * N + (Q + 4 * K₁ + 15 * c + K₂ / r) + 2) * (S + ρ) =
        8 / c * Y + 2 / α * Y := by
    rw [hY, hA, hZ]
    ring
  rw [e6]
  exact add_le_add g3 g4

/-- **(6) `payNumber`.** The number of what the exchange over an action pays. -/
def payNumber (α₁ α₂ c₁ K₁ K₂ T₀ : ℝ) (l : ℕ) : ℝ :=
  250000 * (24000 * α₁ + 600000 * α₂) + (3 / 2 * K₁ + 12 * c₁) * blockNumber l +
    (8 * (24 * α₁ + 5184 * α₂) + 4 * K₁ + 15 * c₁ + K₂ / √T₀) + 2

theorem blockNumber_nonneg (l : ℕ) : 0 ≤ blockNumber l := by
  have h1 := nearNumber_ge l
  unfold blockNumber
  exact mul_nonneg (by linarith only [sq_nonneg (l : ℝ)]) (by linarith only [h1])

theorem smallNumber_nonneg {α₁ α₂ e κ s₁ : ℝ} (k0 : 0 ≤ κ) (s0 : 0 ≤ s₁) :
    0 ≤ smallNumber α₁ α₂ e κ s₁ := by
  have r0 := Real.sqrt_nonneg (partNumber α₁ α₂ * e)
  unfold smallNumber
  linarith only [s0, k0, r0]

variable {Nf Nc : Fin 4 → ℕ} {L J m l R R' T : ℕ} {y₀ : Site4D Nc} {c₀ : Pt}
  {F : (Link4D Nf → SU2Group) → ℝ} {α₁ α₂ δ e σ κ s₁ T₀ c₁ K₁ K₂ E t d ρ : ℝ}
  {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group}

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(6) `window_pays`.** THE EXCHANGE OF TWO PAIRS THAT CANNOT SAVE OVER AN ACTION PAYS FOR THEIR
    DIFFERENCES. The sums over the window of the differences of the gaps, of the noises and of the
    spreads are at most a number times the small number of the exchange times the closeness, up to
    the wall, twice what the pairs can save, and the error of the exchange over the action. -/
theorem window_pays (Q : Ready α₁ α₂ L J m y₀ δ e σ κ s₁ U₁ U₂ r₁ r₂ V)
    (hc₀ : c₀ ∈ Win (7 + R) (m - 7 - R)) (h0 : 0 < l) (hl : 4 * l ≤ L) (T0 : 0 < T₀)
    (T1 : 16 * T₀ ≤ 1) (hκ : κ ≤ T₀) (he : 9 * √e ≤ T₀ / 4) (hs : (500 * s₁) ^ 2 ≤ T₀ / 4)
    (hR : decay κ L ^ (L * R) ≤ T₀ / 4) (hF : ExchangesParts F t T₀ c₁ K₁ K₂ E l R' T)
    (hR' : R' ≤ 4 * L) (hT : (m - 3) * L + R' ≤ T) (ht : 19 * T₀ ≤ t) (c1 : 0 < c₁)
    (K1 : 0 ≤ K₁) (K2 : 0 ≤ K₂) (E0 : 0 ≤ E) (d0 : 0 ≤ d)
    (h₁ : CannotSaveOver F α₁ α₂ L y₀ m T t d U₁ r₁ V)
    (h₂ : CannotSaveOver F α₁ α₂ L y₀ m T t d U₂ r₂ V)
    (u₁ : CleanOn (offOne quatHom) t (placeBox (blockBase L y₀) 0 (T + 1)) U₁)
    (u₂ : CleanOn (offOne quatHom) t (placeBox (blockBase L y₀) 0 (T + 1)) U₂)
    (hρ : (m : ℝ) ^ 4 * ((L : ℝ) ^ 4 * decay κ L ^ (L * R)) + d + E ≤ ρ) :
    winSum κ L m y₀ (fun i ↦ L * c₀ i) (blockGap L U₁ U₂) +
        winSum κ L m y₀ (fun i ↦ L * c₀ i) (siteGain L U₁ U₂ r₁ r₂) ≤
      (8 / c₁ + 2 / α₁) * payNumber α₁ α₂ c₁ K₁ K₂ T₀ l *
        (smallNumber α₁ α₂ e κ s₁ *
          winSum κ L m y₀ (fun i ↦ L * c₀ i) (closeSq J L U₁ U₂ r₁ r₂) + ρ) := by
  classical
  have P := Q.pairs
  have a₁ := P.a₁
  have a₂ := P.a₂
  have hL := pairs_side P
  have k2 : κ ≤ 1 := Q.k1.trans (by norm_num)
  have T2 : T₀ ≤ 1 := by linarith only [T0, T1]
  have e1 : 81 * e ≤ 1 := by
    have h1 := Real.sq_sqrt P.e0
    have h2 : (9 * √e) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg e))
      (by linarith only [he, T2, T0])
    rw [mul_pow, h1] at h2
    linarith only [h2]
  have q0 := (decay_facts Q.k0 k2 hL).1
  have D := parts_data Q hc₀ hl T0 T2 hκ he hs hR
  have g₁ := exchanged_clean h0 D T1 ht u₁ u₂ 1
  have g₂ := exchanged_clean h0 D T1 ht u₁ u₂ 2
  -- the exchange over the action
  have hsupp : ∀ z : Site4D Nf, finePart κ L m y₀ (fun i ↦ L * c₀ i) z ≠ 0 →
      z ∈ placeBox (blockBase L y₀) (4 * L) ((m - 3) * L) := by
    intro z hz
    have h1 := pt_mem_place (v := blockBase (Nf := Nf) L y₀)
      (mem_heightSet.mp (mem_of_finePart_ne hz))
    rwa [pt_rel] at h1
  have h1 := hF (blockBase L y₀) (4 * L) ((m - 3) * L) _ U₁ U₂ _ _ _ _ _ _ _ hR' hT D u₁ u₂ hsupp
  have e3 : ∑ z ∈ innerSet L m l y₀, partWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) z *
      (linkSize l (decay κ L ^ (L * R)) U₁ U₂ z ^ 2 *
        siteSize (squareSize l U₁ U₂ z) (linkSize l (decay κ L ^ (L * R)) U₁ U₂ z)
          (siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2) z)) =
      ∑ z ∈ innerSet L m l y₀, partWeight (finePart κ L m y₀ fun i ↦ L * c₀ i) z *
        siteError κ L l (decay κ L ^ (L * R)) U₁ U₂ z := by
    refine sum_congr rfl fun z hz ↦ ?_
    have h2 : siteSlope (innerSet L m l y₀) (κ * l / (2 * L)) (√T₀ / 2) z = κ * l / (2 * L) :=
      ite_eq_left hz
    rw [h2]
    rfl
  rw [e3] at h1
  have h2 := action_pays Q hc₀ h₁ h₂ g₁ g₂
  have h3 := gain_ge Q hc₀ h0 hl e1
  have h4 := sum_inner_le Q hc₀ hl e1
  have h5 := sum_rim_le (Nf := Nf) (Nc := Nc) (y₀ := y₀) (l := l) Q.k0 k2 hL P.grid P.room hl hc₀
    T0 T2
  exact pay_numbers a₁ c1 K1 K2 (by linarith only [a₁, a₂]) (by linarith only [a₁, a₂])
    (blockNumber_nonneg l) (Real.sqrt_pos.mpr T0)
    (winSum_nonneg Q.k0 k2 hL fun y ↦ blockGap_nonneg L U₁ U₂ y)
    (winSum_nonneg Q.k0 k2 hL fun y ↦ siteGain_nonneg L U₁ U₂ r₁ r₂ y)
    (mul_nonneg (smallNumber_nonneg Q.k0.le Q.s0)
      (winSum_nonneg Q.k0 k2 hL fun y ↦ closeSq_nonneg J L U₁ U₂ r₁ r₂ y))
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 4) (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 4)
      (pow_nonneg q0.le _))) d0 E0 h1 h2 h3 h4 h5 hρ

end Paid

end

end Aperanton.WhatTheExchangeOfTwoPairsPaysOverTheActionOfALevelInAWindow4D
