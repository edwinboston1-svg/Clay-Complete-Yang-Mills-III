/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
/-!
# Two fields on the runs through a box are compared by their tiles on four axes

Namespace `Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D`.

## What it binds

A function `Φ` of the link fields of a torus with the exchange for one link (`LinkExchange`),
unchanged by gauge transformations and by translations. A box of a second torus with `K + 1` cells
of `l` places on every axis and a field `U` that is clean there. `wordsMap N' N l top w` is the map
of the coordinates whose axis `κ` runs through the cells as the word `w κ` says, and
`wordsValue Φ U l top w` the value of `Φ` on the pull-back of `U` by it. `allCells K r` runs up and
down over all cells, `r` times; `oneCell M j` turns in the cell `j` all the time; `twoCells m j`
runs up and down over the cells `j` and `j + 1` all the time. `TileNumbers` are the equations
between the sides of the torus and these numbers.

## What it proves

1. `oneCell_closed`, `twoCells_closed`, `allCells_closed`: the three words are closed.
   `wordsMap_fit`, `wordsMap_admitted`: the map of four closed words fits and goes to the box.
2. `axis_formula`: ON ONE AXIS, the other three at any closed words, the value of the run is the
   mean over the tiles on one and on two cells (`tileMean`), up to the error of the closed law.
3. `abs_run_le`: THE FOUR AXES ONE AFTER THE OTHER. The value at the four runs is at most the
   weighted sum over four tiles (`tileAbs`, nested), up to 40 times the error of one axis.
4. `abs_runs_sub_le`: TWO FIELDS `U`, `U'` ON THE RUNS ARE COMPARED BY THEIR TILES. The difference
   of the values of `Φ` on their pull-backs by the four runs is at most the weighted sum of the
   differences on the tiles, boxes of one or two cells on every axis, up to 80 times the error of
   one axis.

## The proof

The value of `Φ` as a function of the word of one axis is a closed law (set 1222sz), so the formula
of a run (set 1222sx) holds on this axis for every choice of closed words on the other three. The
formula has the signs plus and minus; for the difference of two fields it is taken with absolute
values, and then the next axis is treated.

## The row

A box of the side of many cells is cut into boxes of one or two cells. On such a box a clean field
is small in one gauge, and there a function with a small slope has a small value; where the two
fields agree on a tile the two values are equal. So the difference of the actions of two clean
fields is read near the places where they differ, box by box.

## The constants at the values the hypotheses force

The weights of a tile sum are at most three on every axis, so the errors add up to
`1 + 3 + 9 + 27 = 40` times that of one axis for one field, and twice this for two. The error of one
axis is `r (4 K ^ 2 + 1) 2 (K + 2) l top c`, with `c` the number of the links of a layer times the
number of the exchange; all numbers but `c` and `r` are those of the box.

## The controls

`K = 0`: the run turns in one cell, it is the tile itself, and the formula is an identity. The
forged claim leaves the error out: a function that sees two changes in different cells at once has
different values on the runs and equal ones on all tiles.

## The field it works towards

The comparison of the actions of two clean fields of a level that agree off a box, for the chance of
a rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`ClosedWord`; `oneCell`; `twoCells`; `allCells`; `oneCell_closed`; `twoCells_closed`;
`allCells_closed`; `IsTile`; `isTile_closed`; `wordsMap`; `heightMap_wordsMap`; `heightBox`;
`wordsMap_mem_box`; `wordsMap_fit`; `wordsMap_admitted`; `TileNumbers`; `tileMean`; `wordsValue`;
`tileNumbers_pos`; `run_closed`; `axis_formula`; `tileAbs`; `abs_tileMean_le`; `tileAbs_le_add`;
`abs_le_tileAbs`; `abs_run_le`; `tileMean_sub`; `abs_runs_sub_le`.

## The domain of the statements

Every group with a length `IsLength` as in root 2983; tori whose sides are multiples of the period
of the run, at least sixteen cells on every axis and more than `2 K + 4`; every `Φ` with the three
properties; every pair of fields that are clean on the box.
-/

set_option autoImplicit false

namespace Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (IsLength)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheValueOfAWordThroughManyCellsIsASumOverTilesOnOneAndTwoCells4D (Arc arc_turns
  arc_repeats arc_hill arc_excursion two_cells_of_line turns_length repeats_length hill_length
  excursion_length turns hill repeats excursion tileOne tileTwo run_eq_sum_of_tiles)
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D

/-! ## Section 1. The words of the tiles and of the run are closed -/

section Closed

/-- A closed word of `n` runs through cells of `l` places. -/
def ClosedWord (l n : ℕ) (w : List (ℕ × Bool)) : Prop :=
  ∃ a b, Arc (Follows l) a b w ∧ Follows l b a ∧ w.length = n

/-- The word that turns in the cell `j` all the time. -/
def oneCell (M j : ℕ) : List (ℕ × Bool) := tileOne (fun j ↦ (j, true)) (fun j ↦ (j, false)) M j

/-- The word that runs up and down over the cells `j` and `j + 1` all the time. -/
def twoCells (m j : ℕ) : List (ℕ × Bool) := tileTwo (fun j ↦ (j, true)) (fun j ↦ (j, false)) m j

/-- The word that runs up and down over the cells `0, …, K` all the time. -/
def allCells (K r : ℕ) : List (ℕ × Bool) :=
  repeats (excursion (fun j ↦ (j, true)) (fun j ↦ (j, false)) K) r

theorem oneCell_closed (l : ℕ) {M : ℕ} (hM : 0 < M) (j : ℕ) :
    ClosedWord l (2 * M) (oneCell M j) := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  exact ⟨_, _, arc_turns ((runs_line l).top j) ((runs_line l).low j) n, (runs_line l).low j,
    turns_length _ _ _⟩

theorem twoCells_closed (l : ℕ) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ClosedWord l (2 * (2 * m)) (twoCells m j) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have t := two_cells_of_line (runs_line l) j
  exact ⟨_, _, arc_repeats t.ba (arc_hill t 1) n, t.ba,
    (repeats_length _ _).trans (by rw [hill_length]; omega)⟩

theorem allCells_closed (l K : ℕ) {r : ℕ} (hr : 0 < r) :
    ClosedWord l (2 * (r * (K + 1))) (allCells K r) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  exact ⟨_, _, arc_repeats ((runs_line l).low 0) (arc_excursion (runs_line l) K) n,
    (runs_line l).low 0, (repeats_length _ _).trans (by rw [excursion_length]; ring)⟩

/-- The words on one cell or on two cells that enter the formula of a run. -/
def IsTile (K m : ℕ) (x : List (ℕ × Bool)) : Prop :=
  (∃ j, j ≤ K ∧ x = oneCell (2 * m) j) ∨ ∃ j, j < K ∧ x = twoCells m j

theorem isTile_closed (l : ℕ) {K m : ℕ} (hm : 0 < m) {x : List (ℕ × Bool)} (h : IsTile K m x) :
    ClosedWord l (2 * (2 * m)) x := by
  rcases h with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
  · exact oneCell_closed l (by omega) j
  · exact twoCells_closed l hm j

end Closed

/-! ## Section 2. The map of four words -/

section Words

variable {N' N : Fin 4 → ℕ} {l : ℕ} {top : ℕ}

/-- The map of the coordinates whose four axes run through the cells as four words say. -/
def wordsMap (N' N : Fin 4 → ℕ) (l top : ℕ) (w : Fin 4 → List (ℕ × Bool)) : CoordMap N' N where
  val κ i := ((ringHeight (N' κ) l top (w κ) i : ℤ) : ZMod (N κ))
  dir κ i := moveOf (ringHeight (N' κ) l top (w κ) (i + 1) - ringHeight (N' κ) l top (w κ) i)

/-- Another word on one axis. -/
theorem heightMap_wordsMap (w : Fin 4 → List (ℕ × Bool)) (μ : Fin 4) (x : List (ℕ × Bool)) :
    heightMap (wordsMap N' N l top w) μ (ringHeight (N' μ) l top x) =
      wordsMap N' N l top (Function.update w μ x) := by
  refine coordMap_ext (funext fun κ ↦ ?_) (funext fun κ ↦ ?_)
  · by_cases hκ : κ = μ
    · subst hκ
      funext i
      rw [heightMap_val]
      change ((ringHeight (N' κ) l top x i : ℤ) : ZMod (N κ)) =
        ((ringHeight (N' κ) l top (Function.update w κ x κ) i : ℤ) : ZMod (N κ))
      rw [Function.update_self]
    · refine (onAxis_val_of_ne _ hκ _ _).trans ?_
      funext i
      change ((ringHeight (N' κ) l top (w κ) i : ℤ) : ZMod (N κ)) =
        ((ringHeight (N' κ) l top (Function.update w μ x κ) i : ℤ) : ZMod (N κ))
      rw [Function.update_of_ne hκ]
  · by_cases hκ : κ = μ
    · subst hκ
      funext i
      rw [heightMap_dir]
      change moveOf (ringHeight (N' κ) l top x (i + 1) - ringHeight (N' κ) l top x i) =
        moveOf (ringHeight (N' κ) l top (Function.update w κ x κ) (i + 1) -
          ringHeight (N' κ) l top (Function.update w κ x κ) i)
      rw [Function.update_self]
    · refine (onAxis_dir_of_ne _ hκ _ _).trans ?_
      funext i
      change moveOf (ringHeight (N' κ) l top (w κ) (i + 1) - ringHeight (N' κ) l top (w κ) i) =
        moveOf (ringHeight (N' κ) l top (Function.update w μ x κ) (i + 1) -
          ringHeight (N' κ) l top (Function.update w μ x κ) i)
      rw [Function.update_of_ne hκ]

/-- The box of the sites with heights between `0` and `top`. -/
def heightBox (N : Fin 4 → ℕ) (top : ℕ) : Set (Site4D N) :=
  {z | ∀ κ, ∃ h : ℤ, (0 ≤ h ∧ h ≤ top) ∧ z κ = (h : ZMod (N κ))}

theorem wordsMap_mem_box (hl : 0 < l) (w : Fin 4 → List (ℕ × Bool)) (x : Site4D N') :
    onSites (wordsMap N' N l top w) x ∈ heightBox N top := fun κ ↦
  ⟨ringHeight (N' κ) l top (w κ) (x κ), ringHeight_mem hl (Nat.cast_nonneg top) _ _, rfl⟩

variable [∀ κ, NeZero (N' κ)]

theorem wordsMap_fit (hl : 0 < l) {n : Fin 4 → ℕ} (hn : ∀ κ, n κ * l = N' κ)
    {w : Fin 4 → List (ℕ × Bool)} (hw : ∀ κ, ClosedWord l (n κ) (w κ)) :
    FitMap (wordsMap N' N l top w) := by
  intro κ i
  obtain ⟨a, b, h1, h2, h3⟩ := hw κ
  exact fits_moveOf (N κ) (ringHeight_gentle hl top h1 h2 (by rw [h3, hn κ]) i)

omit [∀ κ, NeZero (N' κ)] in
/-- With any height between `0` and `top` on one axis the map goes to the box. -/
theorem wordsMap_admitted (hl : 0 < l) (w : Fin 4 → List (ℕ × Bool)) (μ : Fin 4) :
    Admitted (wordsMap N' N l top w) μ (heightBox N top) fun z ↦ 0 ≤ z ∧ z ≤ top := by
  refine ⟨fun a b c ha hc h1 h2 ↦ ⟨ha.1.trans h1, h2.trans hc.2⟩, fun H _ hH x κ ↦ ?_⟩
  by_cases hκ : κ = μ
  · subst hκ
    exact ⟨H (x κ), hH (x κ), heightMap_val _ H (x κ)⟩
  · refine ⟨ringHeight (N' κ) l top (w κ) (x κ), ringHeight_mem hl (Nat.cast_nonneg top) _ _, ?_⟩
    exact congrFun (onAxis_val_of_ne _ hκ _ _) (x κ)

end Words

/-! ## Section 3. The formula of a run on one axis -/

section Axis

variable {N' N : Fin 4 → ℕ} [∀ κ, NeZero (N' κ)] {G : Type*} [Group G] {δ : G → ℝ}

/-- The numbers of the four axes: an axis of the torus has `4 m` runs through cells of `l` places,
    and the run up and down over the cells `0, …, K` fits `r` times. -/
structure TileNumbers (N' : Fin 4 → ℕ) (l K : ℕ) (m r : Fin 4 → ℕ) : Prop where
  sides : ∀ κ, 2 * (2 * m κ) * l = N' κ
  runs : ∀ κ, r κ * (K + 1) = 2 * m κ
  eight : ∀ κ, 8 ≤ 2 * m κ
  room : ∀ κ, K + 2 ≤ 2 * m κ

/-- The mean over the tiles that gives the value of a run. -/
def tileMean (K m : ℕ) (g : List (ℕ × Bool) → ℝ) : ℝ :=
  (g (oneCell (2 * m) 0) + ∑ j ∈ range K, (2 * g (twoCells m j) - g (oneCell (2 * m) j))) /
    ((K : ℝ) + 1)

/-- The value of `Φ` on the pull-back of `U` by four words. -/
def wordsValue (Φ : (Link4D N' → G) → ℝ) (U : Link4D N → G) (l top : ℕ)
    (w : Fin 4 → List (ℕ × Bool)) : ℝ := Φ (pullBack (wordsMap N' N l top w) U)

omit [∀ κ, NeZero (N' κ)] in
theorem tileNumbers_pos {l K : ℕ} {m r : Fin 4 → ℕ} (T : TileNumbers N' l K m r) (κ : Fin 4) :
    0 < m κ ∧ 0 < r κ := by
  have h1 := T.eight κ
  refine ⟨by omega, Nat.pos_of_ne_zero fun h ↦ ?_⟩
  have h2 := T.runs κ
  rw [h, Nat.zero_mul] at h2
  omega

omit [∀ κ, NeZero (N' κ)] in
theorem run_closed {l K : ℕ} {m r : Fin 4 → ℕ} (T : TileNumbers N' l K m r) (κ : Fin 4) :
    ClosedWord l (2 * (2 * m κ)) (allCells K (r κ)) := by
  have h := allCells_closed l K (tileNumbers_pos T κ).2
  rwa [T.runs κ] at h

/-- **THE FORMULA OF A RUN ON ONE AXIS**, the other three axes at any closed words. -/
theorem axis_formula (hδ : IsLength δ) {t η : ℝ} (h0 : 0 ≤ t) {D l K top : ℕ} (hl : D + 1 ≤ l)
    {Φ : (Link4D N' → G) → ℝ} (hΦ : LinkExchange δ (t + 4 * t) D η Φ)
    (hg : ∀ (g : Site4D N' → G) V, Φ (gaugeTransform4D g V) = Φ V)
    (ht : ∀ (v : Site4D N') V, Φ (pullBack (moveBy v) V) = Φ V) {U : Link4D N → G}
    (hU : CleanOn δ t (heightBox N top) U) {m r : Fin 4 → ℕ} (T : TileNumbers N' l K m r)
    {c : Fin 4 → ℝ} (hc0 : ∀ μ, 0 ≤ c μ) (hc : ∀ μ s, (layerLinks N' μ s).card * η ≤ c μ)
    {w : Fin 4 → List (ℕ × Bool)} (hw : ∀ κ, ClosedWord l (2 * (2 * m κ)) (w κ)) (μ : Fin 4) :
    |wordsValue Φ U l top (Function.update w μ (allCells K (r μ))) -
      tileMean K (m μ) (fun x ↦ wordsValue Φ U l top (Function.update w μ x))| ≤
        r μ * ((4 * (K : ℝ) ^ 2 + 1) * (((2 * (K + 2) * l * top : ℕ) : ℝ) * c μ)) := by
  have hl0 : 0 < l := by omega
  have h2 : 2 ≤ N' μ := by
    have h3 := T.eight μ
    calc 2 ≤ 2 * (2 * m μ) * 1 := by omega
      _ ≤ 2 * (2 * m μ) * l := Nat.mul_le_mul_left _ hl0
      _ = N' μ := T.sides μ
  have L := closedLaw_of_exchange hδ h0 hl hΦ hg ht hU (wordsMap_fit hl0 T.sides hw)
    (wordsMap_admitted hl0 w μ) (hc0 μ) (hc μ) (T.sides μ) h2 (2 * (K + 2))
  have e : (fun x ↦ heightValue Φ (wordsMap N' N l top w) U μ (ringHeight (N' μ) l top x)) =
      fun x ↦ wordsValue Φ U l top (Function.update w μ x) :=
    funext fun x ↦ congrArg (fun φ ↦ Φ (pullBack φ U)) (heightMap_wordsMap w μ x)
  rw [e] at L
  exact run_eq_sum_of_tiles L (runs_line l) rfl (T.eight μ) (T.room μ) le_rfl (T.runs μ)
    (mul_nonneg (Nat.cast_nonneg _) (hc0 μ))

end Axis

/-! ## Section 4. One axis after the other -/

section Four

/-- The weighted sum over the tiles with all weights positive. -/
def tileAbs (K m : ℕ) (b : List (ℕ × Bool) → ℝ) : ℝ :=
  (b (oneCell (2 * m) 0) + ∑ j ∈ range K, (2 * b (twoCells m j) + b (oneCell (2 * m) j))) /
    ((K : ℝ) + 1)

theorem abs_tileMean_le (K m : ℕ) (g : List (ℕ × Bool) → ℝ) :
    |tileMean K m g| ≤ tileAbs K m fun x ↦ |g x| := by
  have hK : (0 : ℝ) < (K : ℝ) + 1 := Nat.cast_add_one_pos K
  unfold tileMean tileAbs
  rw [abs_div, abs_of_pos hK]
  refine div_le_div_of_nonneg_right ?_ hK.le
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
  refine sum_le_sum fun j _ ↦ (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  exact le_of_eq (by rw [abs_mul, abs_of_pos two_pos])

/-- The weights add up to at most three. -/
theorem tileAbs_le_add {K m : ℕ} {b b' : List (ℕ × Bool) → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x, IsTile K m x → b x ≤ b' x + e) : tileAbs K m b ≤ tileAbs K m b' + 3 * e := by
  have hK : (0 : ℝ) < (K : ℝ) + 1 := Nat.cast_add_one_pos K
  have h1 : b (oneCell (2 * m) 0) + ∑ j ∈ range K, (2 * b (twoCells m j) + b (oneCell (2 * m) j)) ≤
      b' (oneCell (2 * m) 0) +
        ∑ j ∈ range K, (2 * b' (twoCells m j) + b' (oneCell (2 * m) j)) +
          3 * e * ((K : ℝ) + 1) := by
    have h2 : ∑ j ∈ range K, (2 * b (twoCells m j) + b (oneCell (2 * m) j)) ≤
        ∑ j ∈ range K, (2 * b' (twoCells m j) + b' (oneCell (2 * m) j) + 3 * e) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hj' := mem_range.mp hj
      have h3 := h _ (Or.inr ⟨j, hj', rfl⟩)
      have h4 := h _ (Or.inl ⟨j, hj'.le, rfl⟩)
      linarith only [h3, h4]
    rw [sum_add_distrib (g := fun _ ↦ 3 * e), sum_const, card_range, nsmul_eq_mul] at h2
    have h3 := h _ (Or.inl ⟨0, Nat.zero_le K, rfl⟩)
    linarith only [h2, h3, he]
  unfold tileAbs
  rw [div_add' _ _ _ hK.ne']
  exact div_le_div_of_nonneg_right h1 hK.le

variable {D : (Fin 4 → List (ℕ × Bool)) → ℝ} {l K : ℕ} {m r : Fin 4 → ℕ} {e : ℝ}

/-- One axis that has the run. -/
theorem abs_le_tileAbs (h : ∀ w μ, (∀ κ, ClosedWord l (2 * (2 * m κ)) (w κ)) →
      |D (Function.update w μ (allCells K (r μ))) -
        tileMean K (m μ) (fun x ↦ D (Function.update w μ x))| ≤ e)
    {w : Fin 4 → List (ℕ × Bool)} (hw : ∀ κ, ClosedWord l (2 * (2 * m κ)) (w κ)) (μ : Fin 4)
    (hμ : w μ = allCells K (r μ)) :
    |D w| ≤ tileAbs K (m μ) (fun x ↦ |D (Function.update w μ x)|) + e := by
  have h1 := h w μ hw
  rw [← hμ, Function.update_eq_self] at h1
  have h2 := abs_tileMean_le K (m μ) fun x ↦ D (Function.update w μ x)
  have h3 := abs_sub_abs_le_abs_sub (D w) (tileMean K (m μ) fun x ↦ D (Function.update w μ x))
  linarith only [h1, h2, h3]

/-- **THE FOUR AXES ONE AFTER THE OTHER.** If on every axis the value of the run is the mean over
    the tiles up to `e`, then the value at the four runs is at most the weighted sum over the values
    at four tiles, up to `40 e`. -/
theorem abs_run_le (he : 0 ≤ e) (hm : ∀ κ, 0 < m κ)
    (hr : ∀ κ, ClosedWord l (2 * (2 * m κ)) (allCells K (r κ)))
    (h : ∀ w μ, (∀ κ, ClosedWord l (2 * (2 * m κ)) (w κ)) →
      |D (Function.update w μ (allCells K (r μ))) -
        tileMean K (m μ) (fun x ↦ D (Function.update w μ x))| ≤ e) :
    |D fun κ ↦ allCells K (r κ)| ≤ tileAbs K (m 0) (fun x₀ ↦ tileAbs K (m 1) (fun x₁ ↦
      tileAbs K (m 2) (fun x₂ ↦ tileAbs K (m 3) (fun x₃ ↦ |D ![x₀, x₁, x₂, x₃]|)))) + 40 * e := by
  obtain ⟨W, hW⟩ : ∃ W : Fin 4 → List (ℕ × Bool), ∀ κ, W κ = allCells K (r κ) :=
    ⟨fun κ ↦ allCells K (r κ), fun _ ↦ rfl⟩
  have eW : (fun κ ↦ allCells K (r κ)) = W := (funext hW).symm
  have cW : ∀ κ, ClosedWord l (2 * (2 * m κ)) (W κ) := fun κ ↦ by
    rw [hW]
    exact hr κ
  have cu : ∀ {w : Fin 4 → List (ℕ × Bool)} (μ : Fin 4) {x : List (ℕ × Bool)},
      (∀ κ, ClosedWord l (2 * (2 * m κ)) (w κ)) → IsTile K (m μ) x →
        ∀ κ, ClosedWord l (2 * (2 * m κ)) (Function.update w μ x κ) := by
    intro w μ x hw hx κ
    by_cases hκ : κ = μ
    · subst hκ
      rw [Function.update_self]
      exact isTile_closed l (hm κ) hx
    · rw [Function.update_of_ne hκ]
      exact hw κ
  have s3 : ∀ x₀ x₁ x₂, IsTile K (m 0) x₀ → IsTile K (m 1) x₁ → IsTile K (m 2) x₂ →
      |D ![x₀, x₁, x₂, W 3]| ≤ tileAbs K (m 3) (fun x₃ ↦ |D ![x₀, x₁, x₂, x₃]|) + e := by
    intro x₀ x₁ x₂ h₀ h₁ h₂
    have c := cu 2 (cu 1 (cu 0 cW h₀) h₁) h₂
    have e1 : Function.update (Function.update (Function.update W 0 x₀) 1 x₁) 2 x₂ =
        ![x₀, x₁, x₂, W 3] := by
      funext κ
      fin_cases κ <;> rfl
    rw [e1] at c
    have h3 := abs_le_tileAbs h c 3 (hW 3)
    have e2 : ∀ x, Function.update ![x₀, x₁, x₂, W 3] 3 x = ![x₀, x₁, x₂, x] := by
      intro x
      funext κ
      fin_cases κ <;> rfl
    simp only [e2] at h3
    exact h3
  have s2 : ∀ x₀ x₁, IsTile K (m 0) x₀ → IsTile K (m 1) x₁ → |D ![x₀, x₁, W 2, W 3]| ≤
      tileAbs K (m 2) (fun x₂ ↦ tileAbs K (m 3) (fun x₃ ↦ |D ![x₀, x₁, x₂, x₃]|)) + 4 * e := by
    intro x₀ x₁ h₀ h₁
    have c := cu 1 (cu 0 cW h₀) h₁
    have e1 : Function.update (Function.update W 0 x₀) 1 x₁ = ![x₀, x₁, W 2, W 3] := by
      funext κ
      fin_cases κ <;> rfl
    rw [e1] at c
    have h3 := abs_le_tileAbs h c 2 (hW 2)
    have e2 : ∀ x, Function.update ![x₀, x₁, W 2, W 3] 2 x = ![x₀, x₁, x, W 3] := by
      intro x
      funext κ
      fin_cases κ <;> rfl
    simp only [e2] at h3
    have h4 := tileAbs_le_add he fun x₂ h₂ ↦ s3 x₀ x₁ x₂ h₀ h₁ h₂
    linarith only [h3, h4]
  have s1 : ∀ x₀, IsTile K (m 0) x₀ → |D ![x₀, W 1, W 2, W 3]| ≤
      tileAbs K (m 1) (fun x₁ ↦ tileAbs K (m 2) (fun x₂ ↦ tileAbs K (m 3)
        (fun x₃ ↦ |D ![x₀, x₁, x₂, x₃]|))) + 13 * e := by
    intro x₀ h₀
    have c := cu 0 cW h₀
    have e1 : Function.update W 0 x₀ = ![x₀, W 1, W 2, W 3] := by
      funext κ
      fin_cases κ <;> rfl
    rw [e1] at c
    have h3 := abs_le_tileAbs h c 1 (hW 1)
    have e2 : ∀ x, Function.update ![x₀, W 1, W 2, W 3] 1 x = ![x₀, x, W 2, W 3] := by
      intro x
      funext κ
      fin_cases κ <;> rfl
    simp only [e2] at h3
    have h4 := tileAbs_le_add (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) he) fun x₁ h₁ ↦
      s2 x₀ x₁ h₀ h₁
    linarith only [h3, h4]
  have h3 := abs_le_tileAbs h cW 0 (hW 0)
  have e2 : ∀ x, Function.update W 0 x = ![x, W 1, W 2, W 3] := by
    intro x
    funext κ
    fin_cases κ <;> rfl
  simp only [e2] at h3
  have h4 := tileAbs_le_add (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13) he) fun x₀ h₀ ↦ s1 x₀ h₀
  rw [eW]
  linarith only [h3, h4]

end Four

/-! ## Section 5. Two fields -/

section Two

variable {N' N : Fin 4 → ℕ} [∀ κ, NeZero (N' κ)] {G : Type*} [Group G] {δ : G → ℝ}

theorem tileMean_sub (K m : ℕ) (g g' : List (ℕ × Bool) → ℝ) :
    tileMean K m (fun x ↦ g x - g' x) = tileMean K m g - tileMean K m g' := by
  unfold tileMean
  rw [← sub_div]
  refine congrArg (· / ((K : ℝ) + 1)) ?_
  have h : ∑ j ∈ range K, (2 * (g (twoCells m j) - g' (twoCells m j)) -
      (g (oneCell (2 * m) j) - g' (oneCell (2 * m) j))) =
      ∑ j ∈ range K, (2 * g (twoCells m j) - g (oneCell (2 * m) j)) -
        ∑ j ∈ range K, (2 * g' (twoCells m j) - g' (oneCell (2 * m) j)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h]
  ring

/-- **TWO FIELDS ON THE RUNS ARE COMPARED BY THEIR TILES.** `U` and `U'` are clean on the box of the
    cells `0, …, K`. The difference of the values of `Φ` on their pull-backs by the four runs is at
    most the weighted sum of the differences on the tiles, boxes of one or two cells on every axis,
    up to `80 E`; `E` bounds the error of the closed law on every axis. -/
theorem abs_runs_sub_le (hδ : IsLength δ) {t η : ℝ} (h0 : 0 ≤ t) {D l K top : ℕ}
    (hl : D + 1 ≤ l) {Φ : (Link4D N' → G) → ℝ} (hΦ : LinkExchange δ (t + 4 * t) D η Φ)
    (hg : ∀ (g : Site4D N' → G) V, Φ (gaugeTransform4D g V) = Φ V)
    (ht : ∀ (v : Site4D N') V, Φ (pullBack (moveBy v) V) = Φ V) {U U' : Link4D N → G}
    (hU : CleanOn δ t (heightBox N top) U) (hU' : CleanOn δ t (heightBox N top) U')
    {m r : Fin 4 → ℕ} (T : TileNumbers N' l K m r) {c : Fin 4 → ℝ} {E : ℝ}
    (hc0 : ∀ μ, 0 ≤ c μ) (hc : ∀ μ s, (layerLinks N' μ s).card * η ≤ c μ)
    (hE : ∀ μ, r μ * ((4 * (K : ℝ) ^ 2 + 1) *
      (((2 * (K + 2) * l * top : ℕ) : ℝ) * c μ)) ≤ E) :
    |wordsValue Φ U l top (fun κ ↦ allCells K (r κ)) -
      wordsValue Φ U' l top (fun κ ↦ allCells K (r κ))| ≤
        tileAbs K (m 0) (fun x₀ ↦ tileAbs K (m 1) (fun x₁ ↦ tileAbs K (m 2) (fun x₂ ↦
          tileAbs K (m 3) (fun x₃ ↦ |wordsValue Φ U l top ![x₀, x₁, x₂, x₃] -
            wordsValue Φ U' l top ![x₀, x₁, x₂, x₃]|)))) + 80 * E := by
  have hE0 : 0 ≤ E := by
    refine le_trans ?_ (hE 0)
    have h1 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := sq_nonneg _
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith only [h1])
      (mul_nonneg (Nat.cast_nonneg _) (hc0 0)))
  have h := abs_run_le (D := fun w ↦ wordsValue Φ U l top w - wordsValue Φ U' l top w) (l := l)
    (K := K) (m := m) (r := r) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE0)
    (fun κ ↦ (tileNumbers_pos T κ).1) (run_closed T) (by
      intro w μ hw
      have h1 := abs_le.mp ((axis_formula hδ h0 hl hΦ hg ht hU T hc0 hc hw μ).trans (hE μ))
      have h2 := abs_le.mp ((axis_formula hδ h0 hl hΦ hg ht hU' T hc0 hc hw μ).trans (hE μ))
      rw [tileMean_sub]
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩)
  refine h.trans (le_of_eq ?_)
  ring

end Two

end

end Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
