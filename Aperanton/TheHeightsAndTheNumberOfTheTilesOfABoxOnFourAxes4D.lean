/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
/-!
# The heights and the number of the tiles of a box on four axes

Namespace `Aperanton.TheHeightsAndTheNumberOfTheTilesOfABoxOnFourAxes4D`.

## What it binds

The words of a run through a box of `K + 1` cells of `l` places on every axis (set 1222ta): the
tiles `oneCell M j`, which turns in the cell `j`, and `twoCells m j`, which runs up and down over
the cells `j` and `j + 1` (`IsTile`), and the weighted sum `tileAbs K m b` over them. `Covers l x v`
says that the height `v` lies in a cell of the word `x`, `hit l x v` is one in this case and zero
else, and `wordBox N l w` is the box of the sites whose four heights lie in the cells of four words.

## What it proves

1. `ringHeight_covers`: THE HEIGHTS OF A WORD LIE IN ITS CELLS. `wordsMap_mem_wordBox`: the map of
   four words goes to the box of their cells.
2. `tile_span`: the heights of a tile lie in one interval of the length of two cells. `tile_below`:
   the cells of a tile are cells of the box.
3. `tileAbs_hit_le`: A HEIGHT IS HELD BY FEW TILES: the weights of the tiles of one axis that hold
   it add up to at most `9 / (K + 1)`.
4. `tiles_count`: THE COUNT ON FOUR AXES. If the value at four tiles is at most the sum of numbers
   `β p ≥ 0` over the points `p` with all four heights in the tiles, then the weighted sum over the
   tiles is at most `(9 / (K + 1)) ^ 4` times the sum of all `β p`.

## The proof

A height lies in at most two cells, and in at most three pairs of neighbouring cells; with the
weights `1`, `2` and `1` this gives `1 + 2 * 3 + 2 = 9`. The weighted sum is linear and monotone, so
the four axes are summed one after the other under the sum over the points.

## The row

The volume of the torus stands in the value of a tile, and the number of the copies of the box in
the divisor; their quotient is `(K + 1) ^ 4` times a number of the cell. The count gives this power
back, so that the energy near the change of a field enters with a number that reads neither the box
nor the torus.

## The constants at the values the hypotheses force

`9 ^ 4 = 6561`. AGAINST THE QUANTITY IT STANDS BESIDE: with one cell and no pair the weight of a
height is `1 / (K + 1)`, so the power of `K + 1` is the right one.

## The controls

No point: both sides are zero. The forged claim gives a height the weight `4 / (K + 1)`: a height
inside the cell `1` of a long row is held by the cell itself and by two pairs, with the weights
`1 + 2 + 2 = 5`.

## The field it works towards

The comparison of the actions of two clean fields of a level that agree off a box, with constants
that read neither the box nor the level, for the chance of a rough place at the next level and the
exchange of outsides (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2) (root
2935).

## The names it supplies

`Covers`; `ringHeight_covers`; `wordBox`; `wordsMap_mem_wordBox`; `mem_oneCell`; `mem_twoCells`;
`covers_oneCell`; `covers_twoCells`; `tile_span`; `tile_below`; `tile_length`; `hit`; `hit_eq_one`;
`hit_nonneg`; `hit_le_one`; `sum_hit_le`; `tileAbs_hit_le`; `tileAbs_mono`; `tileAbs_sum`;
`tileAbs_axis`; `tiles_count`.

## The domain of the statements

Every length `l > 0` of a cell, every `K`, every finite set of points with four heights and numbers
of at least zero.
-/

set_option autoImplicit false

namespace Aperanton.TheHeightsAndTheNumberOfTheTilesOfABoxOnFourAxes4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheValueOfAWordThroughManyCellsIsASumOverTilesOnOneAndTwoCells4D (turns hill repeats)
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D

/-! ## Section 1. The heights of a word lie in its cells -/

section Heights

variable {l : ℕ}

/-- The height `v` lies in a cell of the word `x`, the walls of the cell included. -/
def Covers (l : ℕ) (x : List (ℕ × Bool)) (v : ℕ) : Prop :=
  ∃ y ∈ x, y.1 * l ≤ v ∧ v ≤ (y.1 + 1) * l

/-- **THE HEIGHTS OF A WORD LIE IN ITS CELLS.** -/
theorem ringHeight_covers {n top : ℕ} [NeZero n] (hl : 0 < l) {x : List (ℕ × Bool)}
    (hx : ∀ y ∈ x, (y.1 + 1) * l ≤ top) (hn : x.length * l = n) (i : ZMod n) :
    ∃ v : ℕ, Covers l x v ∧ ringHeight n l top x i = v := by
  have h1 : i.val / l < x.length := by
    rw [Nat.div_lt_iff_lt_mul hl, hn]
    exact ZMod.val_lt i
  obtain ⟨y, hy⟩ : ∃ y, y = x.getD (i.val / l) (0, true) := ⟨_, rfl⟩
  have h2 : y ∈ x := by
    rw [hy, List.getD_eq_getElem _ _ h1]
    exact List.getElem_mem h1
  obtain ⟨u, hu⟩ : ∃ u, u = i.val % l := ⟨_, rfl⟩
  have h5 : u < l := by
    rw [hu]
    exact Nat.mod_lt _ hl
  have h3 := hx y h2
  have h9 : ringHeight n l top x i = min (runHeight l y u) (top : ℤ) := by
    rw [hy, hu]
    rfl
  obtain ⟨j, d⟩ := y
  have h4 : (j + 1) * l = j * l + l := by ring
  have h6 : (j + 1) * l ≤ top := h3
  cases d
  · have h10 : runHeight l (j, false) u = (((j + 1) * l - u : ℕ) : ℤ) := by
      have h11 : u ≤ (j + 1) * l := by omega
      rw [Nat.cast_sub h11, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rfl
    refine ⟨(j + 1) * l - u, ⟨(j, false), h2, ?_, Nat.sub_le _ _⟩, ?_⟩
    · change j * l ≤ (j + 1) * l - u
      omega
    · rw [h9, h10]
      exact min_eq_left (Nat.cast_le.mpr ((Nat.sub_le _ _).trans h6))
  · have h10 : runHeight l (j, true) u = ((j * l + u : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul]
      rfl
    refine ⟨j * l + u, ⟨(j, true), h2, Nat.le_add_right _ _, ?_⟩, ?_⟩
    · change j * l + u ≤ (j + 1) * l
      omega
    · rw [h9, h10]
      exact min_eq_left (Nat.cast_le.mpr (by omega))

variable {N' N : Fin 4 → ℕ}

/-- The sites whose heights lie in the cells of four words. -/
def wordBox (N : Fin 4 → ℕ) (l : ℕ) (w : Fin 4 → List (ℕ × Bool)) : Set (Site4D N) :=
  {z | ∀ κ, ∃ v : ℕ, Covers l (w κ) v ∧ z κ = (v : ZMod (N κ))}

/-- **THE MAP OF FOUR WORDS GOES TO THE BOX OF THEIR CELLS.** -/
theorem wordsMap_mem_wordBox [∀ κ, NeZero (N' κ)] (hl : 0 < l) {top : ℕ}
    {w : Fin 4 → List (ℕ × Bool)} (hw : ∀ κ, ∀ y ∈ w κ, (y.1 + 1) * l ≤ top)
    (hn : ∀ κ, (w κ).length * l = N' κ) (x : Site4D N') :
    onSites (wordsMap N' N l top w) x ∈ wordBox N l w := by
  intro κ
  obtain ⟨v, h1, h2⟩ := ringHeight_covers hl (hw κ) (hn κ) (x κ)
  refine ⟨v, h1, ?_⟩
  change ((ringHeight (N' κ) l top (w κ) (x κ) : ℤ) : ZMod (N κ)) = (v : ZMod (N κ))
  rw [h2, Int.cast_natCast]

theorem mem_oneCell {M j : ℕ} {y : ℕ × Bool} (hy : y ∈ oneCell M j) : y.1 = j := by
  have h : ∀ k : ℕ, y ∈ turns ((j, true) : ℕ × Bool) (j, false) k → y.1 = j := by
    intro k
    induction k with
    | zero => exact fun h ↦ absurd h List.not_mem_nil
    | succ k ih =>
      intro h
      rcases List.mem_cons.mp h with h | h
      · rw [h]
      · rcases List.mem_cons.mp h with h | h
        · rw [h]
        · exact ih h
  exact h M hy

theorem mem_twoCells {m j : ℕ} {y : ℕ × Bool} (hy : y ∈ twoCells m j) :
    y.1 = j ∨ y.1 = j + 1 := by
  have h0 : ∀ k : ℕ, y ∈ repeats (hill ((j, true) : ℕ × Bool) (j, false) (j + 1, true)
      (j + 1, false) 1) k → y ∈ hill ((j, true) : ℕ × Bool) (j, false) (j + 1, true)
        (j + 1, false) 1 := by
    intro k
    induction k with
    | zero => exact fun h ↦ absurd h List.not_mem_nil
    | succ k ih =>
      intro h
      rcases List.mem_append.mp h with h | h
      · exact h
      · exact ih h
  have h1 : y ∈ ([(j, true), (j + 1, true), (j + 1, false), (j, false)] : List (ℕ × Bool)) :=
    h0 m hy
  rcases List.mem_cons.mp h1 with h | h
  · exact Or.inl (by rw [h])
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr (by rw [h])
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [List.mem_singleton.mp h])

theorem covers_oneCell {M j v : ℕ} (h : Covers l (oneCell M j) v) :
    j * l ≤ v ∧ v ≤ (j + 1) * l := by
  obtain ⟨y, hy, h1, h2⟩ := h
  rw [mem_oneCell hy] at h1 h2
  exact ⟨h1, h2⟩

theorem covers_twoCells {m j v : ℕ} (h : Covers l (twoCells m j) v) :
    j * l ≤ v ∧ v ≤ (j + 2) * l := by
  obtain ⟨y, hy, h1, h2⟩ := h
  have h3 : (j + 1) * l = j * l + l := by ring
  have h4 : (j + 2) * l = j * l + 2 * l := by ring
  have h5 : (j + 1 + 1) * l = j * l + 2 * l := by ring
  rcases mem_twoCells hy with h | h
  · rw [h] at h1 h2
    exact ⟨h1, by omega⟩
  · rw [h] at h1 h2
    exact ⟨by omega, by omega⟩

/-- **THE HEIGHTS OF A TILE ARE ONE INTERVAL** of the length of one or two cells. -/
theorem tile_span {K m : ℕ} (hm : 0 < m) {x : List (ℕ × Bool)} (h : IsTile K m x) :
    ∃ a n, n ≤ 2 * l ∧ ∀ v, Covers l x v ↔ a ≤ v ∧ v ≤ a + n := by
  rcases h with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
  · have h2 : (j + 1) * l = j * l + l := by ring
    refine ⟨j * l, l, by omega, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩⟩
    · have h1 := covers_oneCell hv
      exact ⟨h1.1, by omega⟩
    · obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by omega⟩
      have h3 : ((j, true) : ℕ × Bool) ∈ oneCell (2 * m) j := by
        rw [hn]
        exact List.mem_cons_self
      exact ⟨(j, true), h3, hv.1, by
        change v ≤ (j + 1) * l
        omega⟩
  · have h2 : (j + 2) * l = j * l + 2 * l := by ring
    have h4 : (j + 1) * l = j * l + l := by ring
    have h5 : (j + 1 + 1) * l = j * l + 2 * l := by ring
    refine ⟨j * l, 2 * l, le_rfl, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩⟩
    · have h1 := covers_twoCells hv
      exact ⟨h1.1, by omega⟩
    · obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have h3 : ∀ y ∈ ([(j, true), (j + 1, true), (j + 1, false), (j, false)] : List (ℕ × Bool)),
          y ∈ twoCells m j := by
        intro y hy
        rw [hn]
        exact List.mem_append_left _ hy
      rcases Nat.lt_or_ge v ((j + 1) * l) with h6 | h6
      · exact ⟨(j, true), h3 _ List.mem_cons_self, hv.1, h6.le⟩
      · exact ⟨(j + 1, true), h3 _ (List.mem_cons_of_mem _ List.mem_cons_self), h6, by
          change v ≤ (j + 1 + 1) * l
          omega⟩

/-- The cells of a tile are cells of the box. -/
theorem tile_below {K m : ℕ} {x : List (ℕ × Bool)} (h : IsTile K m x) :
    ∀ y ∈ x, (y.1 + 1) * l ≤ (K + 1) * l := by
  intro y hy
  refine Nat.mul_le_mul_right l ?_
  rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have h1 := mem_oneCell hy
    omega
  · have h1 := mem_twoCells hy
    omega

theorem tile_length {K m : ℕ} (hm : 0 < m) {x : List (ℕ × Bool)} (h : IsTile K m x) :
    x.length = 2 * (2 * m) := by
  obtain ⟨_, _, _, _, h1⟩ := isTile_closed 1 hm h
  exact h1

end Heights

/-! ## Section 2. The number of the tiles that hold a height -/

section Count

variable {l K : ℕ}

/-- One if the height `v` lies in a cell of the word `x`, zero if not. -/
def hit (l : ℕ) (x : List (ℕ × Bool)) (v : ℕ) : ℝ :=
  open Classical in if Covers l x v then 1 else 0

theorem hit_eq_one {x : List (ℕ × Bool)} {v : ℕ} (h : Covers l x v) : hit l x v = 1 := by
  unfold hit
  exact ite_eq_left h

theorem hit_nonneg (l : ℕ) (x : List (ℕ × Bool)) (v : ℕ) : 0 ≤ hit l x v := by
  unfold hit
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem hit_le_one (l : ℕ) (x : List (ℕ × Bool)) (v : ℕ) : hit l x v ≤ 1 := by
  unfold hit
  split_ifs
  · exact le_rfl
  · exact zero_le_one

/-- At most `n + 1` words of a row whose cells reach over `n` cells from the cell `j` on hold a
    given height. -/
theorem sum_hit_le (hl : 0 < l) {n v : ℕ} (g : ℕ → List (ℕ × Bool))
    (h : ∀ j, Covers l (g j) v → j * l ≤ v ∧ v ≤ (j + n) * l) (K : ℕ) :
    ∑ j ∈ range K, hit l (g j) v ≤ (n : ℝ) + 1 := by
  have h1 : ∀ j ∈ range K, hit l (g j) v ≤ if j ∈ Icc (v / l - n) (v / l) then (1 : ℝ) else 0 := by
    intro j _
    by_cases hj : Covers l (g j) v
    · obtain ⟨h3, h4⟩ := h j hj
      have h5 : j ≤ v / l := (Nat.le_div_iff_mul_le hl).mpr h3
      have h6 : v / l ≤ j + n := by
        have h7 := Nat.div_le_div_right (c := l) h4
        rwa [Nat.mul_div_cancel _ hl] at h7
      rw [ite_eq_left (mem_Icc.mpr ⟨by omega, h5⟩)]
      exact hit_le_one l (g j) v
    · have h3 : hit l (g j) v = 0 := by
        unfold hit
        exact ite_eq_right hj
      rw [h3]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  refine (sum_le_sum h1).trans ?_
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  have h2 := card_le_card (inter_subset_right (s₁ := range K) (s₂ := Icc (v / l - n) (v / l)))
  rw [Nat.card_Icc] at h2
  have h3 : (range K ∩ Icc (v / l - n) (v / l)).card ≤ n + 1 := by omega
  calc ((range K ∩ Icc (v / l - n) (v / l)).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h3
    _ = (n : ℝ) + 1 := Nat.cast_add_one n

/-- **A HEIGHT IS HELD BY FEW TILES**: the weights of the tiles of one axis that hold it add up to
    at most `9 / (K + 1)`. -/
theorem tileAbs_hit_le (hl : 0 < l) (K m v : ℕ) :
    tileAbs K m (fun x ↦ hit l x v) ≤ 9 / ((K : ℝ) + 1) := by
  have hK : (0 : ℝ) < (K : ℝ) + 1 := Nat.cast_add_one_pos K
  have h1 := hit_le_one l (oneCell (2 * m) 0) v
  have h2 : ∑ j ∈ range K, hit l (twoCells m j) v ≤ ((2 : ℕ) : ℝ) + 1 :=
    sum_hit_le hl (twoCells m) (fun _ h ↦ covers_twoCells h) K
  have h3 : ∑ j ∈ range K, hit l (oneCell (2 * m) j) v ≤ ((1 : ℕ) : ℝ) + 1 :=
    sum_hit_le hl (oneCell (2 * m)) (fun _ h ↦ covers_oneCell h) K
  rw [Nat.cast_ofNat] at h2
  rw [Nat.cast_one] at h3
  unfold tileAbs
  refine div_le_div_of_nonneg_right ?_ hK.le
  rw [sum_add_distrib, ← mul_sum]
  linarith only [h1, h2, h3]

theorem tileAbs_mono {m : ℕ} {b b' : List (ℕ × Bool) → ℝ} (h : ∀ x, IsTile K m x → b x ≤ b' x) :
    tileAbs K m b ≤ tileAbs K m b' := by
  have h1 := tileAbs_le_add (K := K) (m := m) (b := b) (b' := b') (le_refl (0 : ℝ))
    fun x hx ↦ (h x hx).trans (le_of_eq (add_zero _).symm)
  rwa [mul_zero, add_zero] at h1

/-- The weighted sum over the tiles of a sum is the sum of the weighted sums. -/
theorem tileAbs_sum {ι : Type*} (K m : ℕ) (S : Finset ι) (c : ι → ℝ)
    (f : ι → List (ℕ × Bool) → ℝ) :
    tileAbs K m (fun x ↦ ∑ p ∈ S, c p * f p x) = ∑ p ∈ S, c p * tileAbs K m (f p) := by
  have h : ∑ j ∈ range K, (2 * ∑ p ∈ S, c p * f p (twoCells m j) +
      ∑ p ∈ S, c p * f p (oneCell (2 * m) j)) =
        ∑ p ∈ S, ∑ j ∈ range K, c p * (2 * f p (twoCells m j) + f p (oneCell (2 * m) j)) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    ring
  unfold tileAbs
  rw [h, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← mul_sum, ← mul_add, mul_div_assoc]

/-- One axis of the count. -/
theorem tileAbs_axis (hl : 0 < l) {ι : Type*} (K m : ℕ) {S : Finset ι} {c : ι → ℝ}
    (hc : ∀ p ∈ S, 0 ≤ c p) (v : ι → ℕ) :
    tileAbs K m (fun x ↦ ∑ p ∈ S, c p * hit l x (v p)) ≤ ∑ p ∈ S, 9 / ((K : ℝ) + 1) * c p := by
  rw [tileAbs_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (tileAbs_hit_le hl K m (v p)) (hc p hp)

/-- **THE COUNT OF THE TILES OF A BOX ON FOUR AXES.** If the value at four tiles is at most the sum
    of the numbers `β p` over the points `p` with all four heights in the tiles, then the weighted
    sum over the tiles is at most `(9 / (K + 1)) ^ 4` times the sum of all numbers. -/
theorem tiles_count (hl : 0 < l) {ι : Type*} {S : Finset ι} {β : ι → ℝ} (hβ : ∀ p ∈ S, 0 ≤ β p)
    (v : ι → Fin 4 → ℕ) {m : Fin 4 → ℕ}
    {B : List (ℕ × Bool) → List (ℕ × Bool) → List (ℕ × Bool) → List (ℕ × Bool) → ℝ}
    (h : ∀ x₀ x₁ x₂ x₃, IsTile K (m 0) x₀ → IsTile K (m 1) x₁ → IsTile K (m 2) x₂ →
      IsTile K (m 3) x₃ → B x₀ x₁ x₂ x₃ ≤ ∑ p ∈ S, β p * hit l x₀ (v p 0) * hit l x₁ (v p 1) *
        hit l x₂ (v p 2) * hit l x₃ (v p 3)) :
    tileAbs K (m 0) (fun x₀ ↦ tileAbs K (m 1) (fun x₁ ↦ tileAbs K (m 2) (fun x₂ ↦
      tileAbs K (m 3) (fun x₃ ↦ B x₀ x₁ x₂ x₃)))) ≤ (9 / ((K : ℝ) + 1)) ^ 4 * ∑ p ∈ S, β p := by
  have hK : (0 : ℝ) < (K : ℝ) + 1 := Nat.cast_add_one_pos K
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 9 / ((K : ℝ) + 1) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact div_nonneg (by norm_num) hK.le
  have ax : ∀ (m : ℕ) {c : ι → ℝ}, (∀ p ∈ S, 0 ≤ c p) → ∀ v : ι → ℕ,
      tileAbs K m (fun x ↦ ∑ p ∈ S, c p * hit l x (v p)) ≤ ∑ p ∈ S, q * c p := by
    intro m c hc v
    rw [hq]
    exact tileAbs_axis hl K m hc v
  have n1 : ∀ x₀, ∀ p ∈ S, 0 ≤ β p * hit l x₀ (v p 0) := fun x₀ p hp ↦
    mul_nonneg (hβ p hp) (hit_nonneg _ _ _)
  have n2 : ∀ x₀ x₁, ∀ p ∈ S, 0 ≤ β p * hit l x₀ (v p 0) * hit l x₁ (v p 1) := fun x₀ x₁ p hp ↦
    mul_nonneg (n1 x₀ p hp) (hit_nonneg _ _ _)
  have n3 : ∀ x₀ x₁ x₂, ∀ p ∈ S, 0 ≤ β p * hit l x₀ (v p 0) * hit l x₁ (v p 1) *
      hit l x₂ (v p 2) := fun x₀ x₁ x₂ p hp ↦ mul_nonneg (n2 x₀ x₁ p hp) (hit_nonneg _ _ _)
  have s3 : ∀ x₀ x₁ x₂, IsTile K (m 0) x₀ → IsTile K (m 1) x₁ → IsTile K (m 2) x₂ →
      tileAbs K (m 3) (fun x₃ ↦ B x₀ x₁ x₂ x₃) ≤ ∑ p ∈ S, q * (β p * hit l x₀ (v p 0) *
        hit l x₁ (v p 1)) * hit l x₂ (v p 2) := by
    intro x₀ x₁ x₂ h₀ h₁ h₂
    refine (tileAbs_mono fun x₃ h₃ ↦ h x₀ x₁ x₂ x₃ h₀ h₁ h₂ h₃).trans ?_
    refine (ax (m 3) (n3 x₀ x₁ x₂) fun p ↦ v p 3).trans (le_of_eq ?_)
    refine sum_congr rfl fun p _ ↦ ?_
    ring
  have s2 : ∀ x₀ x₁, IsTile K (m 0) x₀ → IsTile K (m 1) x₁ →
      tileAbs K (m 2) (fun x₂ ↦ tileAbs K (m 3) (fun x₃ ↦ B x₀ x₁ x₂ x₃)) ≤
        ∑ p ∈ S, q * (q * (β p * hit l x₀ (v p 0))) * hit l x₁ (v p 1) := by
    intro x₀ x₁ h₀ h₁
    refine (tileAbs_mono fun x₂ h₂ ↦ s3 x₀ x₁ x₂ h₀ h₁ h₂).trans ?_
    refine (ax (m 2) (fun p hp ↦ mul_nonneg hq0 (n2 x₀ x₁ p hp)) fun p ↦ v p 2).trans
      (le_of_eq ?_)
    refine sum_congr rfl fun p _ ↦ ?_
    ring
  have s1 : ∀ x₀, IsTile K (m 0) x₀ →
      tileAbs K (m 1) (fun x₁ ↦ tileAbs K (m 2) (fun x₂ ↦ tileAbs K (m 3)
        (fun x₃ ↦ B x₀ x₁ x₂ x₃))) ≤ ∑ p ∈ S, q * (q * (q * β p)) * hit l x₀ (v p 0) := by
    intro x₀ h₀
    refine (tileAbs_mono fun x₁ h₁ ↦ s2 x₀ x₁ h₀ h₁).trans ?_
    refine (ax (m 1) (fun p hp ↦ mul_nonneg hq0 (mul_nonneg hq0 (n1 x₀ p hp)))
      fun p ↦ v p 1).trans (le_of_eq ?_)
    refine sum_congr rfl fun p _ ↦ ?_
    ring
  rw [← hq]
  refine (tileAbs_mono fun x₀ h₀ ↦ s1 x₀ h₀).trans ?_
  refine (ax (m 0) (fun p hp ↦ mul_nonneg hq0 (mul_nonneg hq0 (mul_nonneg hq0 (hβ p hp))))
    fun p ↦ v p 0).trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  ring

end Count

end

end Aperanton.TheHeightsAndTheNumberOfTheTilesOfABoxOnFourAxes4D
