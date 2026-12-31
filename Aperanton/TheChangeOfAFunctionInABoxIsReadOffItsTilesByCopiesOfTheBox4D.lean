/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
/-!
# The change of a function in a box is read off its tiles by copies of the box

Namespace `Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D`.

## What it binds

A function `Φ` of the link fields of a torus, unchanged by gauge transformations, translations and
reflections (`isoMap σ v` is a translation or a reflection on every axis), with the exchange for one
link between clean fields and THE EXCHANGE FOR A SET OF LINKS (`BoxExchange`): the change of `Φ`,
when the field moves on a set within `P` places of one site and is clean near it, reads the field
farther than `D` places from the set by at most `η'`, at any values there. Two fields `U`, `U'` that
are clean on the box of the height `P = (K + 1) l` and differ in its inner part only, farther than
`D + 1` places from its walls (`innerBox`).

## What it proves

1. `wordHeight_allCells`: THE HEIGHT OF THE RUN through all cells is a tent of the height `P` in
   every period. `tent_on_half`, `pullBack_run_on_copy`: ON EVERY HALF PERIOD THE RUN IS A
   TRANSLATION OR A REFLECTION (`copyMap`), so the pulled-back field shows there a copy of the box
   or a mirror image of it.
2. `inHalf_unique`, `exists_inHalf`, `card_copies`: the copies cover the torus, each site once;
   their number is the product of the numbers `2 r κ`.
3. `one_copy`: ONE COPY. Changing `U` into `U'` in one copy changes `Φ` as the change in the box
   itself does, up to `η'`, whatever the other copies are.
4. `copies_formula`: THE SUM OVER THE COPIES. The difference of the values of `Φ` on the pull-backs
   of `U'` and `U` by the run is the number of the copies times `Φ U' - Φ U`, up to `η'` for each
   copy.
5. `abs_sub_le_tiles`: THE CHANGE OF `Φ` IS READ OFF THE TILES: `Φ U' - Φ U` is at most the weighted
   sum of the differences on the tiles divided by the number of the copies, up to the errors of the
   exchange.

## The proof

The copies are changed one after the other. The change in one copy lies in the inner part of its
half period; near it the pulled-back field is the image of `U` under a translation or a reflection,
so the exchange for a set compares it with the change of the image, and `Φ` does not see the
translation or the reflection. The end theorem joins this with the formula of the tiles on four axes
(set 1222ta).

## The row

All fields of the tile formula are clean on the whole torus, although `U` is clean on one box only.
The volume of the torus stands on both sides: the number of the tiles' links and the number of the
copies grow alike, and what remains is a number for each place of the box.

## The constants at the values the hypotheses force

The error `η'` enters once, and the errors of the layers are divided by the number of the copies:
the number of the links of a layer is `4` times the volume over one side, so its quotient by the
number of the copies is a power of the height of the box.

## The controls

Equal fields: all sides are zero. A sum of functions of single squares has both exchanges with zero
for `D` at least one, and the formula of the copies is an identity. The forged claim counts one copy
only: the run shows at least sixteen.

## The field it works towards

The comparison of the actions of two clean fields of a level that agree off a box, with constants
that read neither the box nor the level, for the chance of a rough place at the next level and the
exchange of outsides (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2) (root
2935).

## The names it supplies

`rise_getD`; `fall_getD`; `excursion_getD`; `repeats_getD`; `tentHeight`; `wordHeight_allCells`;
`isoMap`; `isoMap_fit`; `InHalf`; `halfShift`; `tent_on_half`; `ringHeight_allCells`; `InCopy`;
`copyMap`; `pullBack_run_on_copy`; `NearSet`; `BoxExchange`; `innerBox`; `mem_of_pullBack_ne`;
`inHalf_of_within`; `inHalf_unique`; `exists_inHalf`; `halfStart`; `within_halfStart`;
`val_of_shift`; `copies`; `card_copies`; `mem_copies`; `within_shift`; `inCopy_of_ne`; `onCopies`;
`onCopies_in`; `onCopies_out`; `inCopy_unique`; `copy_room`; `one_copy`; `copies_formula`;
`abs_sub_le_tiles`.

## The domain of the statements

Every group with a length `IsLength` as in root 2983; tori whose sides are multiples of the period
of the run; every `Φ` with the listed properties; every pair of fields that are clean on the box and
agree on its rim and off it.
-/

set_option autoImplicit false

namespace Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (IsLength loop Clean clean_iff)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheValueOfAWordThroughManyCellsIsASumOverTilesOnOneAndTwoCells4D (rise fall turns
  repeats excursion rise_length fall_length excursion_length repeats_length)
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D

/-! ## Section 1. The height of the run through all cells -/

section Run

theorem rise_getD (p : ℕ → ℕ × Bool) (d : ℕ × Bool) :
    ∀ n s : ℕ, s < n → (rise p n).getD s d = p s := by
  intro n
  induction n with
  | zero => exact fun s hs ↦ absurd hs (Nat.not_lt_zero s)
  | succ n ih =>
    intro s hs
    change (rise p n ++ [p n]).getD s d = p s
    rcases Nat.lt_or_ge s n with h | h
    · rw [List.getD_append _ _ _ _ (by rw [rise_length]; exact h)]
      exact ih s h
    · have e : s = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [rise_length]; exact h), rise_length, e,
        Nat.sub_self]
      rfl

theorem fall_getD (q : ℕ → ℕ × Bool) (d : ℕ × Bool) :
    ∀ n s : ℕ, s < n → (fall q n).getD s d = q (n - 1 - s) := by
  intro n
  induction n with
  | zero => exact fun s hs ↦ absurd hs (Nat.not_lt_zero s)
  | succ n ih =>
    intro s hs
    cases s with
    | zero => rfl
    | succ s =>
      have e : n + 1 - 1 - (s + 1) = n - 1 - s := by omega
      rw [e]
      exact ih s (by omega)

/-- The letters of one run up and down. -/
theorem excursion_getD (p q : ℕ → ℕ × Bool) (d : ℕ × Bool) (K : ℕ) {s : ℕ}
    (hs : s < 2 * (K + 1)) :
    (excursion p q K).getD s d = if s ≤ K then p s else q (2 * K + 1 - s) := by
  have e : excursion p q K = rise p (K + 1) ++ fall q (K + 1) := by
    unfold excursion
    change rise p K ++ ([p K, q K] ++ fall q K) = (rise p K ++ [p K]) ++ (q K :: fall q K)
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [e]
  by_cases h : s ≤ K
  · rw [ite_eq_left h, List.getD_append _ _ _ _ (by rw [rise_length]; omega)]
    exact rise_getD p d _ _ (by omega)
  · rw [ite_eq_right h, List.getD_append_right _ _ _ _ (by rw [rise_length]; omega), rise_length,
      fall_getD q d _ _ (by omega)]
    exact congrArg q (by omega)

theorem repeats_getD (w : List (ℕ × Bool)) (d : ℕ × Bool) :
    ∀ r s : ℕ, s < r * w.length → (repeats w r).getD s d = w.getD (s % w.length) d := by
  intro r
  induction r with
  | zero => exact fun s hs ↦ absurd hs (by rw [Nat.zero_mul]; exact Nat.not_lt_zero s)
  | succ r ih =>
    intro s hs
    rw [Nat.add_mul, Nat.one_mul] at hs
    change (w ++ repeats w r).getD s d = _
    rcases Nat.lt_or_ge s w.length with h | h
    · rw [List.getD_append _ _ _ _ h, Nat.mod_eq_of_lt h]
    · rw [List.getD_append_right _ _ _ _ h, ih _ (by omega), Nat.mod_eq_sub_mod h]

/-- The height of the run: up through a box of the height `P` and back down. -/
def tentHeight (P u : ℕ) : ℤ := if u ≤ P then (u : ℤ) else 2 * (P : ℤ) - u

/-- **THE HEIGHT OF THE RUN THROUGH ALL CELLS.** -/
theorem wordHeight_allCells {l : ℕ} (hl : 0 < l) (K r : ℕ) {k : ℕ}
    (hk : k < r * (2 * ((K + 1) * l))) :
    wordHeight l (allCells K r) k = tentHeight ((K + 1) * l) (k % (2 * ((K + 1) * l))) := by
  obtain ⟨u, hu⟩ : ∃ u, u = k % (2 * ((K + 1) * l)) := ⟨_, rfl⟩
  have hP : 0 < (K + 1) * l := Nat.mul_pos (Nat.succ_pos K) hl
  have hu1 : u < 2 * ((K + 1) * l) := by
    rw [hu]
    exact Nat.mod_lt _ (by omega)
  have eP : 2 * ((K + 1) * l) = l * (2 * (K + 1)) := by ring
  have e1 : k / l % (2 * (K + 1)) = u / l := by
    rw [hu, eP, Nat.mod_mul_right_div_self]
  have e2 : k % l = u % l := by
    rw [hu, eP, Nat.mod_mul_right_mod]
  have h1 : k / l < r * (excursion (fun j : ℕ ↦ (j, true)) (fun j ↦ (j, false)) K).length := by
    rw [excursion_length, Nat.div_lt_iff_lt_mul hl]
    calc k < r * (2 * ((K + 1) * l)) := hk
      _ = r * (2 * (K + 1)) * l := by ring
  have h2 : u / l < 2 * (K + 1) := by
    rw [Nat.div_lt_iff_lt_mul hl]
    calc u < 2 * ((K + 1) * l) := hu1
      _ = 2 * (K + 1) * l := by ring
  obtain ⟨s, hs⟩ : ∃ s, s = u / l := ⟨_, rfl⟩
  have h2' : s < 2 * (K + 1) := by
    rw [hs]
    exact h2
  obtain ⟨v, hv⟩ : ∃ v, v = u % l := ⟨_, rfl⟩
  have h3 : l * s + v = u := by
    rw [hs, hv]
    exact Nat.div_add_mod u l
  have h4 : v < l := by
    rw [hv]
    exact Nat.mod_lt _ hl
  have e3 : wordHeight l (allCells K r) k =
      runHeight l (if s ≤ K then (s, true) else (2 * K + 1 - s, false)) v := by
    unfold wordHeight allCells
    rw [repeats_getD _ _ r _ h1, excursion_length, e1, e2, ← hs, ← hv,
      excursion_getD _ _ _ K h2']
  rw [e3, ← hu]
  unfold tentHeight
  by_cases h : s ≤ K
  · have h5 : u ≤ (K + 1) * l := by
      calc u ≤ l * s + l := by omega
        _ = (s + 1) * l := by ring
        _ ≤ (K + 1) * l := Nat.mul_le_mul_right l (by omega)
    rw [ite_eq_left h, ite_eq_left h5]
    change (s : ℤ) * l + (v : ℤ) = (u : ℤ)
    rw [← h3, Nat.cast_add, Nat.cast_mul]
    ring
  · obtain ⟨j, hj⟩ : ∃ j, 2 * K + 1 = s + j := ⟨2 * K + 1 - s, by omega⟩
    have e4 : 2 * K + 1 - s = j := by omega
    have e5 : 2 * (((K + 1) * l : ℕ) : ℤ) = ((s : ℤ) + j + 1) * l := by
      have h6 : 2 * ((K + 1) * l) = (s + j + 1) * l := by
        rw [← hj]
        ring
      calc 2 * (((K + 1) * l : ℕ) : ℤ) = ((2 * ((K + 1) * l) : ℕ) : ℤ) := by
            rw [Nat.cast_mul 2, Nat.cast_ofNat]
        _ = (((s + j + 1) * l : ℕ) : ℤ) := by rw [h6]
        _ = ((s : ℤ) + j + 1) * l := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have e6 : ((j : ℤ) + 1) * l - (v : ℤ) = 2 * (((K + 1) * l : ℕ) : ℤ) - (u : ℤ) := by
      rw [e5, ← h3, Nat.cast_add, Nat.cast_mul]
      ring
    rw [ite_eq_right h, e4]
    change ((j : ℤ) + 1) * l - (v : ℤ) = _
    by_cases h5 : u ≤ (K + 1) * l
    · -- the highest place
      have h7 : (K + 1) * l ≤ l * s := by
        rw [Nat.mul_comm l s]
        exact Nat.mul_le_mul_right l (by omega)
      have h8 : u = (K + 1) * l := by omega
      rw [ite_eq_left h5, e6, h8]
      ring
    · rw [ite_eq_right h5, e6]

end Run

/-! ## Section 2. The run is a translation or a reflection on every half period -/

section Copies

variable {N : Fin 4 → ℕ}

/-- A translation or a reflection of the torus on every axis. -/
def isoMap (σ : Fin 4 → Bool) (v : Site4D N) : CoordMap N N where
  val κ i := if σ κ then i + v κ else v κ - i
  dir κ _ := if σ κ then Move.up else Move.down

theorem isoMap_fit (σ : Fin 4 → Bool) (v : Site4D N) : FitMap (isoMap σ v) := by
  intro κ i
  change Fits (if σ κ then Move.up else Move.down) (if σ κ then i + v κ else v κ - i)
    (if σ κ then i + 1 + v κ else v κ - (i + 1))
  cases σ κ
  · change v κ - i = v κ - (i + 1) + 1
    ring
  · change i + 1 + v κ = i + v κ + 1
    ring

/-- The half period of a place: the number of the period, and whether the run goes up there. -/
def InHalf (P : ℕ) (a : ℕ × Bool) (k : ℕ) : Prop :=
  if a.2 then 2 * P * a.1 ≤ k ∧ k < 2 * P * a.1 + P
    else 2 * P * a.1 + P ≤ k ∧ k < 2 * P * a.1 + 2 * P

/-- The number that moves a half period onto the box. -/
def halfShift (n P : ℕ) (a : ℕ × Bool) : ZMod n :=
  if a.2 then -((2 * P * a.1 : ℕ) : ZMod n) else ((2 * P * a.1 + 2 * P : ℕ) : ZMod n)

/-- The height of the run at a place of a half period and at the next place, in the ring. -/
theorem tent_on_half {n P : ℕ} (hP : 0 < P) (a : ℕ × Bool) {k : ℕ} (hk : InHalf P a k) :
    ((tentHeight P (k % (2 * P)) : ℤ) : ZMod n) =
        (if a.2 then (k : ZMod n) + halfShift n P a else halfShift n P a - (k : ZMod n)) ∧
      ((tentHeight P ((k + 1) % (2 * P)) : ℤ) : ZMod n) =
        (if a.2 then ((k + 1 : ℕ) : ZMod n) + halfShift n P a
          else halfShift n P a - ((k + 1 : ℕ) : ZMod n)) ∧
      tentHeight P ((k + 1) % (2 * P)) - tentHeight P (k % (2 * P)) =
        if a.2 then 1 else -1 := by
  obtain ⟨j, b⟩ := a
  cases b
  · -- down
    obtain ⟨h1, h2⟩ : 2 * P * j + P ≤ k ∧ k < 2 * P * j + 2 * P := hk
    obtain ⟨u, hu⟩ : ∃ u, k = 2 * P * j + u := ⟨k - 2 * P * j, by omega⟩
    have hu1 : P ≤ u := by omega
    have hu2 : u < 2 * P := by omega
    have e1 : k % (2 * P) = u := by
      rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hu2]
    have t1 : tentHeight P u = 2 * (P : ℤ) - u := by
      unfold tentHeight
      by_cases h : u ≤ P
      · have h3 : u = P := by omega
        rw [ite_eq_left h, h3]
        ring
      · rw [ite_eq_right h]
    have t2 : tentHeight P ((k + 1) % (2 * P)) = 2 * (P : ℤ) - (u + 1 : ℕ) := by
      rcases Nat.lt_or_ge (u + 1) (2 * P) with h | h
      · have e2 : (k + 1) % (2 * P) = u + 1 := by
          rw [hu, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
        rw [e2]
        unfold tentHeight
        rw [ite_eq_right (by omega)]
      · have h3 : u + 1 = 2 * P := by omega
        have e2 : (k + 1) % (2 * P) = 0 := by
          rw [hu, Nat.add_assoc, h3, Nat.mul_add_mod, Nat.mod_self]
        rw [e2, h3]
        unfold tentHeight
        rw [ite_eq_left (Nat.zero_le P)]
        omega
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, t1, hu]
      change ((2 * (P : ℤ) - (u : ℤ) : ℤ) : ZMod n) =
        ((2 * P * j + 2 * P : ℕ) : ZMod n) - ((2 * P * j + u : ℕ) : ZMod n)
      push_cast
      ring
    · rw [t2, hu]
      change ((2 * (P : ℤ) - ((u + 1 : ℕ) : ℤ) : ℤ) : ZMod n) =
        ((2 * P * j + 2 * P : ℕ) : ZMod n) - ((2 * P * j + u + 1 : ℕ) : ZMod n)
      push_cast
      ring
    · rw [e1, t1, t2, Nat.cast_add, Nat.cast_one]
      change 2 * (P : ℤ) - ((u : ℤ) + 1) - (2 * (P : ℤ) - (u : ℤ)) = -1
      ring
  · -- up
    obtain ⟨h1, h2⟩ : 2 * P * j ≤ k ∧ k < 2 * P * j + P := hk
    obtain ⟨u, hu⟩ : ∃ u, k = 2 * P * j + u := ⟨k - 2 * P * j, by omega⟩
    have hu1 : u < P := by omega
    have e1 : k % (2 * P) = u := by
      rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have e2 : (k + 1) % (2 * P) = u + 1 := by
      rw [hu, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have t1 : tentHeight P u = u := by
      unfold tentHeight
      rw [ite_eq_left (by omega)]
    have t2 : tentHeight P (u + 1) = (u + 1 : ℕ) := by
      unfold tentHeight
      rw [ite_eq_left (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, t1, hu]
      change ((u : ℤ) : ZMod n) =
        ((2 * P * j + u : ℕ) : ZMod n) + -((2 * P * j : ℕ) : ZMod n)
      push_cast
      ring
    · rw [e2, t2, hu]
      change (((u + 1 : ℕ) : ℤ) : ZMod n) =
        ((2 * P * j + u + 1 : ℕ) : ZMod n) + -((2 * P * j : ℕ) : ZMod n)
      push_cast
      ring
    · rw [e1, e2, t1, t2, Nat.cast_add, Nat.cast_one]
      change (u : ℤ) + 1 - (u : ℤ) = 1
      ring

variable [∀ κ, NeZero (N κ)] {l K : ℕ} {m r : Fin 4 → ℕ}

/-- The height of the run on the ring of an axis. -/
theorem ringHeight_allCells (hl : 0 < l) (T : TileNumbers N l K m r) (κ : Fin 4) (i : ZMod (N κ))
    {k : ℕ} (hk : k % N κ = i.val) :
    ringHeight (N κ) l (((K + 1) * l : ℕ) : ℤ) (allCells K (r κ)) i =
      tentHeight ((K + 1) * l) (k % (2 * ((K + 1) * l))) := by
  have eN : N κ = r κ * (2 * ((K + 1) * l)) := by
    rw [← T.sides κ, ← T.runs κ]
    ring
  have h1 : i.val < r κ * (2 * ((K + 1) * l)) := by
    rw [← eN]
    exact ZMod.val_lt i
  unfold ringHeight
  rw [wordHeight_allCells hl K (r κ) h1, ← hk, eN, Nat.mod_mul_left_mod]
  refine min_eq_left ?_
  have hP : 0 < (K + 1) * l := Nat.mul_pos (Nat.succ_pos K) hl
  have h2 := Nat.mod_lt k (show 0 < 2 * ((K + 1) * l) by omega)
  obtain ⟨u, hu⟩ : ∃ u, u = k % (2 * ((K + 1) * l)) := ⟨_, rfl⟩
  rw [← hu] at h2 ⊢
  unfold tentHeight
  split_ifs with h
  · exact Nat.cast_le.mpr h
  · omega

/-- A site lies in the copy `χ` of the box: every coordinate is in the half period `χ κ`. -/
def InCopy (P : ℕ) (χ : Fin 4 → ℕ × Bool) (x : Site4D N) : Prop :=
  ∀ κ, InHalf P (χ κ) (x κ).val

/-- The translation or reflection that takes the copy `χ` onto the box. -/
def copyMap (N : Fin 4 → ℕ) (P : ℕ) (χ : Fin 4 → ℕ × Bool) : CoordMap N N :=
  isoMap (fun κ ↦ (χ κ).2) fun κ ↦ halfShift (N κ) P (χ κ)

/-- **ON A COPY THE RUN IS A TRANSLATION OR A REFLECTION.** -/
theorem pullBack_run_on_copy {G : Type*} [Group G] (hl : 0 < l) (T : TileNumbers N l K m r)
    {χ : Fin 4 → ℕ × Bool} {x : Site4D N} (hx : InCopy ((K + 1) * l) χ x) (U : Link4D N → G)
    (ν : Fin 4) :
    pullBack (wordsMap N N l ((K + 1) * l) fun κ ↦ allCells K (r κ)) U (x, ν) =
      pullBack (copyMap N ((K + 1) * l) χ) U (x, ν) := by
  have hP : 0 < (K + 1) * l := Nat.mul_pos (Nat.succ_pos K) hl
  have h0 : ∀ κ, (x κ).val % N κ = (x κ).val := fun κ ↦ Nat.mod_eq_of_lt (ZMod.val_lt _)
  have h1 : ∀ κ, ((x κ).val + 1) % N κ = (x κ + 1).val := fun κ ↦ (val_next _).symm
  have c0 : ∀ κ, (((x κ).val : ℕ) : ZMod (N κ)) = x κ := fun κ ↦ ZMod.natCast_zmod_val _
  have a0 : ∀ κ, (wordsMap N N l ((K + 1) * l) fun κ ↦ allCells K (r κ)).val κ (x κ) =
      (copyMap N ((K + 1) * l) χ).val κ (x κ) := by
    intro κ
    have h2 := (tent_on_half (n := N κ) hP (χ κ) (hx κ)).1
    rw [← ringHeight_allCells hl T κ (x κ) (h0 κ), c0] at h2
    exact h2
  have a1 : ∀ κ, (wordsMap N N l ((K + 1) * l) fun κ ↦ allCells K (r κ)).val κ (x κ + 1) =
      (copyMap N ((K + 1) * l) χ).val κ (x κ + 1) := by
    intro κ
    have h2 := (tent_on_half (n := N κ) hP (χ κ) (hx κ)).2.1
    rw [← ringHeight_allCells hl T κ (x κ + 1) (h1 κ), Nat.cast_add, Nat.cast_one, c0] at h2
    exact h2
  refine pullBack_congr U (funext a0) (funext fun κ ↦ ?_) ?_
  · change (wordsMap N N l ((K + 1) * l) fun κ ↦ allCells K (r κ)).val κ (shiftSite4D x ν κ) =
      (copyMap N ((K + 1) * l) χ).val κ (shiftSite4D x ν κ)
    by_cases hκ : κ = ν
    · subst hκ
      rw [shift_self_apply]
      exact a1 κ
    · rw [shift_apply_of_ne x hκ]
      exact a0 κ
  · have h2 := (tent_on_half (n := N ν) hP (χ ν) (hx ν)).2.2
    rw [← ringHeight_allCells hl T ν (x ν + 1) (h1 ν),
      ← ringHeight_allCells hl T ν (x ν) (h0 ν)] at h2
    refine (congrArg moveOf h2).trans ?_
    change moveOf (if (χ ν).2 then 1 else -1) = if (χ ν).2 then Move.up else Move.down
    cases (χ ν).2
    · rfl
    · rfl

end Copies

/-! ## Section 3. The change of a field in all copies of the box -/

section Change

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ}

/-- A site within `D` places of a site of a set of links. -/
def NearSet (D : ℕ) (A : Finset (Link4D N)) (y : Site4D N) : Prop :=
  ∃ e ∈ A, ∀ κ, Within D (e.1 κ) (y κ)

/-- **THE EXCHANGE FOR A SET OF LINKS** that lies within `P` places of one site. The change of `Φ`,
    when the field moves on such a set and is `t`-clean near it before and after, reads the field
    farther than `D` places from the set by at most `η`; there the field may have any values. -/
def BoxExchange (δ : G → ℝ) (t : ℝ) (D P : ℕ) (η : ℝ) (Φ : (Link4D N → G) → ℝ) : Prop :=
  ∀ (A : Finset (Link4D N)) (o : Site4D N) (V₀ V₁ W₀ W₁ : Link4D N → G),
    (∀ e ∈ A, ∀ κ, Within P (o κ) (e.1 κ)) → (∀ e, e ∉ A → V₁ e = V₀ e) →
      (∀ e, e ∉ A → W₁ e = W₀ e) →
        (∀ e' : Link4D N, NearSet D A e'.1 → W₀ e' = V₀ e' ∧ W₁ e' = V₁ e') →
          (∀ x μ ν, μ ≠ ν → NearSet D A x → δ (loop V₀ x μ ν) ≤ t ∧ δ (loop V₁ x μ ν) ≤ t) →
            |Φ V₁ - Φ V₀ - Φ W₁ + Φ W₀| ≤ η

/-- The sites of the box whose heights are farther than `D` places from its walls. -/
def innerBox (N : Fin 4 → ℕ) (P D : ℕ) : Set (Site4D N) :=
  {z | ∀ κ, ∃ h : ℕ, (D < h ∧ h + D < P) ∧ z κ = (h : ZMod (N κ))}

/-- Where the pull-backs of two fields differ, the image of the first site of the link lies in the
    set on which the fields differ. -/
theorem mem_of_pullBack_ne {φ : CoordMap N N} (hφ : FitMap φ) {A : Set (Site4D N)}
    {U U' : Link4D N → G}
    (h : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ A ∧ shiftSite4D z ν ∈ A) {x : Site4D N} {ν : Fin 4}
    (hne : pullBack φ U' (x, ν) ≠ pullBack φ U (x, ν)) : onSites φ x ∈ A := by
  by_contra hx
  refine hne ?_
  have g := goes_onSites hφ x ν
  change moveVal U' (φ.dir ν (x ν)) (onSites φ x) (onSites φ (shiftSite4D x ν)) ν =
    moveVal U (φ.dir ν (x ν)) (onSites φ x) (onSites φ (shiftSite4D x ν)) ν
  cases hd : φ.dir ν (x ν) with
  | up =>
    by_contra hc
    exact hx (h _ ν hc).1
  | stay => rfl
  | down =>
    rw [hd] at g
    have e1 : onSites φ x = shiftSite4D (onSites φ (shiftSite4D x ν)) ν := g
    by_contra hc
    refine hx ?_
    rw [e1]
    exact (h _ ν fun h1 ↦ hc (congrArg (fun u : G ↦ u⁻¹) h1)).2

/-- A place at a height of the inner part of a half period; its neighbours lie in it as well. -/
theorem inHalf_of_within {n P D a : ℕ} [NeZero n] {b : Bool} (hn : 2 * P * (a + 1) ≤ n)
    {i i' : ZMod n} {h : ℕ} (h1 : D < h) (h2 : h + D < P)
    (hi : i.val = if b then 2 * P * a + h else 2 * P * a + (2 * P - h)) (hw : Within D i i') :
    InHalf P (a, b) i'.val := by
  have hin := ZMod.val_lt i
  have hin' := ZMod.val_lt i'
  have eN : 2 * P * (a + 1) = 2 * P * a + 2 * P := by ring
  rw [eN] at hn
  have key : ∃ u, i'.val = 2 * P * a + u ∧ (b = true → u < P) ∧
      (b = false → P ≤ u ∧ u < 2 * P) := by
    obtain ⟨k, hk, e | e⟩ := hw
    · have e1 : i'.val = (i.val + k) % n := by
        rw [e, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
      cases b
      · have hi' : i.val = 2 * P * a + (2 * P - h) := hi
        rw [Nat.mod_eq_of_lt (by omega)] at e1
        exact ⟨2 * P - h + k, by omega, fun h ↦ absurd h Bool.false_ne_true,
          fun _ ↦ ⟨by omega, by omega⟩⟩
      · have hi' : i.val = 2 * P * a + h := hi
        rw [Nat.mod_eq_of_lt (by omega)] at e1
        exact ⟨h + k, by omega, fun _ ↦ by omega, fun h ↦ absurd h.symm Bool.false_ne_true⟩
    · have e1 : i.val = (i'.val + k) % n := by
        rw [e, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
      have e2 : i.val = i'.val + k := by
        rcases Nat.lt_or_ge (i'.val + k) n with h4 | h4
        · rwa [Nat.mod_eq_of_lt h4] at e1
        · exfalso
          rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at e1
          cases b
          · have hi' : i.val = 2 * P * a + (2 * P - h) := hi
            omega
          · have hi' : i.val = 2 * P * a + h := hi
            omega
      cases b
      · have hi' : i.val = 2 * P * a + (2 * P - h) := hi
        exact ⟨2 * P - h - k, by omega, fun h ↦ absurd h Bool.false_ne_true,
          fun _ ↦ ⟨by omega, by omega⟩⟩
      · have hi' : i.val = 2 * P * a + h := hi
        exact ⟨h - k, by omega, fun _ ↦ by omega, fun h ↦ absurd h.symm Bool.false_ne_true⟩
  obtain ⟨u, hu, hu1, hu2⟩ := key
  cases b
  · obtain ⟨h3, h4⟩ := hu2 rfl
    change 2 * P * a + P ≤ i'.val ∧ i'.val < 2 * P * a + 2 * P
    omega
  · have h3 := hu1 rfl
    change 2 * P * a ≤ i'.val ∧ i'.val < 2 * P * a + P
    omega

end Change

/-! ## Section 4. The copies cover the torus -/

section Cover

/-- A place lies in one half period only. -/
theorem inHalf_unique {P : ℕ} {a b : ℕ × Bool} {k : ℕ} (ha : InHalf P a k) (hb : InHalf P b k) :
    a = b := by
  have key : ∀ {c : ℕ × Bool}, InHalf P c k →
      k / (2 * P) = c.1 ∧ (k % (2 * P) < P ↔ c.2 = true) := by
    intro c hc
    obtain ⟨j, d⟩ := c
    have h1 : 2 * P * j ≤ k ∧ k < 2 * P * j + 2 * P := by
      cases d
      · have h : 2 * P * j + P ≤ k ∧ k < 2 * P * j + 2 * P := hc
        omega
      · have h : 2 * P * j ≤ k ∧ k < 2 * P * j + P := hc
        omega
    obtain ⟨u, hu⟩ : ∃ u, k = 2 * P * j + u := ⟨k - 2 * P * j, by omega⟩
    have hu1 : u < 2 * P := by omega
    have h2 : 0 < 2 * P := by omega
    have e1 : k / (2 * P) = j := by
      rw [hu, Nat.mul_add_div h2, Nat.div_eq_of_lt hu1, Nat.add_zero]
    have e2 : k % (2 * P) = u := by
      rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hu1]
    refine ⟨e1, ?_⟩
    rw [e2]
    cases d
    · have h : 2 * P * j + P ≤ k ∧ k < 2 * P * j + 2 * P := hc
      exact ⟨fun h2 ↦ absurd h2 (by omega), fun h2 ↦ absurd h2 Bool.false_ne_true⟩
    · have h : 2 * P * j ≤ k ∧ k < 2 * P * j + P := hc
      exact ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩
  obtain ⟨h1, h2⟩ := key ha
  obtain ⟨h3, h4⟩ := key hb
  exact Prod.ext (h1.symm.trans h3) (Bool.eq_iff_iff.mpr (h2.symm.trans h4))

/-- Every place lies in a half period. -/
theorem exists_inHalf {P : ℕ} (hP : 0 < P) {R k : ℕ} (hk : k < R * (2 * P)) :
    ∃ a : ℕ × Bool, a.1 < R ∧ InHalf P a k := by
  have h0 : 0 < 2 * P := by omega
  have h1 := Nat.div_add_mod k (2 * P)
  have h2 := Nat.mod_lt k h0
  have h3 : k / (2 * P) < R := (Nat.div_lt_iff_lt_mul h0).mpr hk
  obtain ⟨j, hj⟩ : ∃ j, j = k / (2 * P) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = k % (2 * P) := ⟨_, rfl⟩
  rw [← hj, ← hu] at h1
  rw [← hu] at h2
  rw [← hj] at h3
  rcases Nat.lt_or_ge u P with h | h
  · refine ⟨(j, true), h3, ?_⟩
    change 2 * P * j ≤ k ∧ k < 2 * P * j + P
    omega
  · refine ⟨(j, false), h3, ?_⟩
    change 2 * P * j + P ≤ k ∧ k < 2 * P * j + 2 * P
    omega

/-- The first place of a half period. -/
def halfStart (P : ℕ) (a : ℕ × Bool) : ℕ := if a.2 then 2 * P * a.1 else 2 * P * a.1 + P

theorem within_halfStart {n P : ℕ} [NeZero n] {a : ℕ × Bool} {i : ZMod n}
    (h : InHalf P a i.val) : Within P ((halfStart P a : ℕ) : ZMod n) i := by
  have h1 : halfStart P a ≤ i.val ∧ i.val ≤ halfStart P a + P := by
    obtain ⟨j, b⟩ := a
    cases b
    · have h2 : 2 * P * j + P ≤ i.val ∧ i.val < 2 * P * j + 2 * P := h
      change 2 * P * j + P ≤ i.val ∧ i.val ≤ 2 * P * j + P + P
      omega
    · have h2 : 2 * P * j ≤ i.val ∧ i.val < 2 * P * j + P := h
      change 2 * P * j ≤ i.val ∧ i.val ≤ 2 * P * j + P
      omega
  refine ⟨i.val - halfStart P a, by omega, Or.inl ?_⟩
  rw [← Nat.cast_add, Nat.add_sub_cancel' h1.1, ZMod.natCast_zmod_val]

/-- The place that a copy takes to the height `h`. -/
theorem val_of_shift {n P : ℕ} [NeZero n] {a : ℕ × Bool} (hn : 2 * P * (a.1 + 1) ≤ n) {i : ZMod n}
    {h : ℕ} (h0 : 0 < h) (h2 : h < P)
    (e : (if a.2 then i + halfShift n P a else halfShift n P a - i) = (h : ZMod n)) :
    i.val = if a.2 then 2 * P * a.1 + h else 2 * P * a.1 + (2 * P - h) := by
  obtain ⟨j, b⟩ := a
  have eN : 2 * P * (j + 1) = 2 * P * j + 2 * P := by ring
  have hn' : 2 * P * j + 2 * P ≤ n := by
    rw [← eN]
    exact hn
  cases b
  · have e1 : ((2 * P * j + 2 * P : ℕ) : ZMod n) - i = (h : ZMod n) := e
    have e3 : 2 * P * j + 2 * P = 2 * P * j + (2 * P - h) + h := by omega
    have e2 : i = ((2 * P * j + (2 * P - h) : ℕ) : ZMod n) := by
      rw [e3, Nat.cast_add _ h] at e1
      linear_combination (-1 : ZMod n) * e1
    change i.val = 2 * P * j + (2 * P - h)
    rw [e2]
    exact ZMod.val_natCast_of_lt (by omega)
  · have e1 : i + -((2 * P * j : ℕ) : ZMod n) = (h : ZMod n) := e
    have e2 : i = ((2 * P * j + h : ℕ) : ZMod n) := by
      rw [Nat.cast_add]
      linear_combination e1
    change i.val = 2 * P * j + h
    rw [e2]
    exact ZMod.val_natCast_of_lt (by omega)

/-- The copies of the box in the torus. -/
def copies (r : Fin 4 → ℕ) : Finset (Fin 4 → ℕ × Bool) :=
  Fintype.piFinset fun κ ↦ range (r κ) ×ˢ (univ : Finset Bool)

theorem card_copies (r : Fin 4 → ℕ) : (copies r).card = ∏ κ, 2 * r κ := by
  unfold copies
  rw [Fintype.card_piFinset]
  refine prod_congr rfl fun κ _ ↦ ?_
  rw [card_product, card_range, card_univ, Fintype.card_bool, Nat.mul_comm]

theorem mem_copies {r : Fin 4 → ℕ} {χ : Fin 4 → ℕ × Bool} :
    χ ∈ copies r ↔ ∀ κ, (χ κ).1 < r κ := by
  unfold copies
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun κ ↦ ?_
  rw [mem_product, mem_range]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩

variable {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)] {G : Type*} [Group G]

omit [∀ κ, NeZero (N κ)] in
theorem within_shift {D : ℕ} {a x : Site4D N} (h : ∀ κ, Within D (a κ) (x κ)) (μ κ : Fin 4) :
    Within (D + 1) (a κ) (shiftSite4D x μ κ) := by
  by_cases hκ : κ = μ
  · subst hκ
    rw [shift_self_apply]
    exact within_next (h κ)
  · rw [shift_apply_of_ne x hκ]
    exact within_mono (Nat.le_succ D) (h κ)

/-- **THE CHANGE IN A COPY LIES IN ITS INNER PART**, with all sites near it. -/
theorem inCopy_of_ne {D P : ℕ} {χ : Fin 4 → ℕ × Bool} (hχ : ∀ κ, 2 * P * ((χ κ).1 + 1) ≤ N κ)
    {U U' : Link4D N → G} (h : ∀ z ν, U' (z, ν) ≠ U (z, ν) →
      z ∈ innerBox N P D ∧ shiftSite4D z ν ∈ innerBox N P D) {e : Link4D N}
    (hne : pullBack (copyMap N P χ) U' e ≠ pullBack (copyMap N P χ) U e) {y : Site4D N}
    (hy : ∀ κ, Within D (e.1 κ) (y κ)) : InCopy P χ y := by
  obtain ⟨x, ν⟩ := e
  have h1 : onSites (copyMap N P χ) x ∈ innerBox N P D :=
    mem_of_pullBack_ne (isoMap_fit _ _) h hne
  intro κ
  obtain ⟨j, ⟨h2, h3⟩, h4⟩ := h1 κ
  exact inHalf_of_within (a := (χ κ).1) (b := (χ κ).2) (hχ κ) h2 h3
    (val_of_shift (hχ κ) (by omega) (by omega) h4) (hy κ)

end Cover

/-! ## Section 5. One copy after the other -/

section Sum

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- The field with the values of `V'` on the links that start in the copies of a set, and those of
    `V` elsewhere. -/
def onCopies (P : ℕ) (S : Finset (Fin 4 → ℕ × Bool)) (V V' : Link4D N → G) : Link4D N → G :=
  open Classical in fun e ↦ if ∃ χ ∈ S, InCopy P χ e.1 then V' e else V e

omit [Group G] in
theorem onCopies_in {P : ℕ} {S : Finset (Fin 4 → ℕ × Bool)} {V V' : Link4D N → G}
    {χ : Fin 4 → ℕ × Bool} (hχ : χ ∈ S) {e : Link4D N} (h : InCopy P χ e.1) :
    onCopies P S V V' e = V' e := by
  unfold onCopies
  exact ite_eq_left ⟨χ, hχ, h⟩

omit [Group G] in
theorem onCopies_out {P : ℕ} {S : Finset (Fin 4 → ℕ × Bool)} {V V' : Link4D N → G}
    {e : Link4D N} (h : ∀ χ ∈ S, ¬ InCopy P χ e.1) : onCopies P S V V' e = V e := by
  unfold onCopies
  refine ite_eq_right ?_
  rintro ⟨χ, h1, h2⟩
  exact h χ h1 h2

theorem inCopy_unique {P : ℕ} {χ χ' : Fin 4 → ℕ × Bool} {x : Site4D N} (h : InCopy P χ x)
    (h' : InCopy P χ' x) : χ = χ' := funext fun κ ↦ inHalf_unique (h κ) (h' κ)

variable [∀ κ, NeZero (N κ)] {δ : G → ℝ} {l K : ℕ} {m r : Fin 4 → ℕ}

omit [∀ κ, NeZero (N κ)] in
theorem copy_room (T : TileNumbers N l K m r) {χ : Fin 4 → ℕ × Bool} (hχ : χ ∈ copies r)
    (κ : Fin 4) : 2 * ((K + 1) * l) * ((χ κ).1 + 1) ≤ N κ := by
  have h1 : (χ κ).1 + 1 ≤ r κ := mem_copies.mp hχ κ
  calc 2 * ((K + 1) * l) * ((χ κ).1 + 1) ≤ 2 * ((K + 1) * l) * r κ := Nat.mul_le_mul_left _ h1
    _ = N κ := by
      rw [← T.sides κ, ← T.runs κ]
      ring

/-- **ONE COPY.** The change of the field in one copy changes `Φ` as the change of the field in the
    box itself does, up to `η`, whatever the other copies are. -/
theorem one_copy (hδ : IsLength δ) {t η : ℝ} (h0 : 0 ≤ t) {D : ℕ} (hl : 0 < l)
    (T : TileNumbers N l K m r) {Φ : (Link4D N → G) → ℝ}
    (hΦ : BoxExchange δ t D ((K + 1) * l) η Φ)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, Φ (pullBack (isoMap σ v) V) = Φ V)
    {U U' : Link4D N → G} (hU : CleanOn δ t (heightBox N ((K + 1) * l)) U)
    (hU' : CleanOn δ t (heightBox N ((K + 1) * l)) U')
    (hin : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) {V V' : Link4D N → G}
    (hV : V = pullBack (wordsMap N N l ((K + 1) * l) fun κ ↦ allCells K (r κ)) U)
    (hV' : V' = pullBack (wordsMap N N l ((K + 1) * l) fun κ ↦ allCells K (r κ)) U')
    {χ : Fin 4 → ℕ × Bool} (hχ : χ ∈ copies r) {S : Finset (Fin 4 → ℕ × Bool)} (hS : χ ∉ S) :
    |Φ (onCopies ((K + 1) * l) (insert χ S) V V') - Φ (onCopies ((K + 1) * l) S V V') -
      (Φ U' - Φ U)| ≤ η := by
  classical
  have fit : FitMap (wordsMap N N l ((K + 1) * l) fun κ ↦ allCells K (r κ)) :=
    wordsMap_fit hl T.sides (run_closed T)
  have cV : Clean δ t V := by
    rw [hV]
    exact (cleanOn_univ hδ).mp (cleanOn_pullBack hδ h0 hU fit fun x _ ↦ wordsMap_mem_box hl _ x)
  have cV' : Clean δ t V' := by
    rw [hV']
    exact (cleanOn_univ hδ).mp (cleanOn_pullBack hδ h0 hU' fit fun x _ ↦ wordsMap_mem_box hl _ x)
  have e0 : Φ (pullBack (copyMap N ((K + 1) * l) χ) U) = Φ U := hiso _ _ U
  have e1 : Φ (pullBack (copyMap N ((K + 1) * l) χ) U') = Φ U' := hiso _ _ U'
  have near : ∀ {e : Link4D N}, pullBack (copyMap N ((K + 1) * l) χ) U' e ≠
      pullBack (copyMap N ((K + 1) * l) χ) U e → ∀ y : Site4D N,
        (∀ κ, Within (D + 1) (e.1 κ) (y κ)) → InCopy ((K + 1) * l) χ y :=
    fun hne y hy ↦ inCopy_of_ne (copy_room T hχ) hin hne hy
  -- the values in the copy and off it
  have cp : ∀ e : Link4D N, InCopy ((K + 1) * l) χ e.1 →
      V e = pullBack (copyMap N ((K + 1) * l) χ) U e := by
    intro e hx
    rw [hV]
    exact pullBack_run_on_copy hl T hx U e.2
  have cp' : ∀ e : Link4D N, InCopy ((K + 1) * l) χ e.1 →
      V' e = pullBack (copyMap N ((K + 1) * l) χ) U' e := by
    intro e hx
    rw [hV']
    exact pullBack_run_on_copy hl T hx U' e.2
  have new : ∀ e : Link4D N, InCopy ((K + 1) * l) χ e.1 →
      onCopies ((K + 1) * l) (insert χ S) V V' e = V' e :=
    fun e hx ↦ onCopies_in (mem_insert_self χ S) hx
  have old : ∀ e : Link4D N, InCopy ((K + 1) * l) χ e.1 →
      onCopies ((K + 1) * l) S V V' e = V e := by
    intro e hx
    refine onCopies_out fun χ' h1 h2 ↦ hS ?_
    rw [inCopy_unique hx h2]
    exact h1
  have off : ∀ e : Link4D N, ¬ InCopy ((K + 1) * l) χ e.1 →
      onCopies ((K + 1) * l) (insert χ S) V V' e = onCopies ((K + 1) * l) S V V' e := by
    intro e hx
    by_cases h : ∃ χ' ∈ S, InCopy ((K + 1) * l) χ' e.1
    · obtain ⟨χ', h1, h2⟩ := h
      rw [onCopies_in (mem_insert_of_mem h1) h2, onCopies_in h1 h2]
    · have h1 : ∀ χ' ∈ S, ¬ InCopy ((K + 1) * l) χ' e.1 := fun χ' h2 h3 ↦ h ⟨χ', h2, h3⟩
      rw [onCopies_out h1]
      refine onCopies_out fun χ' h2 ↦ ?_
      rcases mem_insert.mp h2 with h3 | h3
      · rw [h3]
        exact hx
      · exact h1 χ' h3
  -- the links on which the field changes
  obtain ⟨A, hA⟩ : ∃ A : Finset (Link4D N), ∀ e, e ∈ A ↔
      pullBack (copyMap N ((K + 1) * l) χ) U' e ≠ pullBack (copyMap N ((K + 1) * l) χ) U e :=
    ⟨univ.filter fun e ↦ pullBack (copyMap N ((K + 1) * l) χ) U' e ≠
      pullBack (copyMap N ((K + 1) * l) χ) U e, fun e ↦
        ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨mem_univ e, h⟩⟩⟩
  have same : ∀ e, e ∉ A → pullBack (copyMap N ((K + 1) * l) χ) U' e =
      pullBack (copyMap N ((K + 1) * l) χ) U e := fun e he ↦
    by_contra fun h ↦ he ((hA e).mpr h)
  have h := hΦ A (fun κ ↦ ((halfStart ((K + 1) * l) (χ κ) : ℕ) : ZMod (N κ)))
    (onCopies ((K + 1) * l) S V V') (onCopies ((K + 1) * l) (insert χ S) V V')
    (pullBack (copyMap N ((K + 1) * l) χ) U) (pullBack (copyMap N ((K + 1) * l) χ) U')
    (fun e he κ ↦ within_halfStart
      (near ((hA e).mp he) e.1 (fun κ ↦ within_self _ (e.1 κ)) κ))
    (fun e he ↦ by
      by_cases hx : InCopy ((K + 1) * l) χ e.1
      · rw [new e hx, old e hx, cp e hx, cp' e hx]
        exact same e he
      · exact off e hx)
    same
    (fun e' he' ↦ by
      obtain ⟨e, he, hw⟩ := he'
      have hx := near ((hA e).mp he) e'.1 fun κ ↦ within_mono (Nat.le_succ D) (hw κ)
      exact ⟨((old e' hx).trans (cp e' hx)).symm, ((new e' hx).trans (cp' e' hx)).symm⟩)
    (fun x μ ν hne hx ↦ by
      obtain ⟨e, he, hw⟩ := hx
      have h1 := near ((hA e).mp he) x fun κ ↦ within_mono (Nat.le_succ D) (hw κ)
      have h2 : ∀ μ, InCopy ((K + 1) * l) χ (shiftSite4D x μ) := fun μ ↦
        near ((hA e).mp he) _ fun κ ↦ within_shift hw μ κ
      have h3 : loop (onCopies ((K + 1) * l) S V V') x μ ν = loop V x μ ν := by
        unfold loop
        rw [old (x, μ) h1, old (shiftSite4D x μ, ν) (h2 μ), old (shiftSite4D x ν, μ) (h2 ν),
          old (x, ν) h1]
      have h4 : loop (onCopies ((K + 1) * l) (insert χ S) V V') x μ ν = loop V' x μ ν := by
        unfold loop
        rw [new (x, μ) h1, new (shiftSite4D x μ, ν) (h2 μ), new (shiftSite4D x ν, μ) (h2 ν),
          new (x, ν) h1]
      rw [h3, h4]
      exact ⟨(clean_iff hδ).mp cV x μ ν hne, (clean_iff hδ).mp cV' x μ ν hne⟩)
  rw [e0, e1] at h
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  ring

/-- **THE SUM OVER THE COPIES.** Two fields are clean on the box and differ in its inner part only.
    The difference of the values of `Φ` on their pull-backs by the run is the number of the copies
    times the difference of `Φ` on the two fields, up to `η` for each copy. -/
theorem copies_formula (hδ : IsLength δ) {t η : ℝ} (h0 : 0 ≤ t) {D : ℕ} (hl : 0 < l)
    (T : TileNumbers N l K m r) {Φ : (Link4D N → G) → ℝ}
    (hΦ : BoxExchange δ t D ((K + 1) * l) η Φ)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, Φ (pullBack (isoMap σ v) V) = Φ V)
    {U U' : Link4D N → G} (hU : CleanOn δ t (heightBox N ((K + 1) * l)) U)
    (hU' : CleanOn δ t (heightBox N ((K + 1) * l)) U')
    (hin : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) :
    |wordsValue Φ U' l ((K + 1) * l) (fun κ ↦ allCells K (r κ)) -
      wordsValue Φ U l ((K + 1) * l) (fun κ ↦ allCells K (r κ)) -
        ((∏ κ, 2 * r κ : ℕ) : ℝ) * (Φ U' - Φ U)| ≤ ((∏ κ, 2 * r κ : ℕ) : ℝ) * η := by
  classical
  obtain ⟨V, hV⟩ : ∃ V, V = pullBack (wordsMap N N l ((K + 1) * l) fun κ ↦ allCells K (r κ)) U :=
    ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V', V' =
    pullBack (wordsMap N N l ((K + 1) * l) fun κ ↦ allCells K (r κ)) U' := ⟨_, rfl⟩
  have key : ∀ S : Finset (Fin 4 → ℕ × Bool), S ⊆ copies r →
      |Φ (onCopies ((K + 1) * l) S V V') - Φ V - (S.card : ℝ) * (Φ U' - Φ U)| ≤
        (S.card : ℝ) * η := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have e1 : onCopies ((K + 1) * l) ∅ V V' = V :=
        funext fun e ↦ onCopies_out fun χ h ↦ absurd h (notMem_empty χ)
      exact le_of_eq (by
        rw [e1, sub_self, card_empty, Nat.cast_zero, zero_mul, zero_mul, sub_self, abs_zero])
    | insert χ S hχ ih =>
      intro hS
      have h3 := abs_le.mp (one_copy hδ h0 hl T hΦ hiso hU hU' hin hV hV'
        (hS (mem_insert_self χ S)) hχ)
      have h4 := abs_le.mp (ih fun a ha ↦ hS (mem_insert_of_mem ha))
      rw [card_insert_of_notMem hχ, Nat.cast_add, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith only [h3.1, h4.1], by linarith only [h3.2, h4.2]⟩
  have h := key (copies r) (Subset.refl _)
  have eN : ∀ κ, N κ = r κ * (2 * ((K + 1) * l)) := by
    intro κ
    rw [← T.sides κ, ← T.runs κ]
    ring
  have e1 : onCopies ((K + 1) * l) (copies r) V V' = V' := by
    funext e
    have h1 : ∀ κ, ∃ a : ℕ × Bool, a.1 < r κ ∧ InHalf ((K + 1) * l) a (e.1 κ).val := fun κ ↦
      exists_inHalf (Nat.mul_pos (Nat.succ_pos K) hl) (by
        rw [← eN κ]
        exact ZMod.val_lt _)
    choose χ h2 h3 using h1
    exact onCopies_in (mem_copies.mpr h2) h3
  rw [e1, card_copies, hV, hV'] at h
  exact h

end Sum

/-! ## Section 6. The change of a function by the change of its field in a box -/

section Main

variable {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)] {G : Type*} [Group G] {δ : G → ℝ} {l K : ℕ}
  {m r : Fin 4 → ℕ}

/-- **THE CHANGE OF `Φ` IS READ OFF THE TILES.** Two fields are clean on a box of `K + 1` cells on
    every axis and differ in its inner part only. Then the difference of the values of `Φ` is at
    most the weighted sum of the differences on the tiles, boxes of one or two cells on every axis,
    divided by the number of the copies of the box in the torus, up to the errors of the
    exchange. -/
theorem abs_sub_le_tiles (hδ : IsLength δ) {t η η' : ℝ} (h0 : 0 ≤ t) {D : ℕ} (hl : D + 1 ≤ l)
    (T : TileNumbers N l K m r) {Φ : (Link4D N → G) → ℝ}
    (hΦ : LinkExchange δ (t + 4 * t) D η Φ) (hΦ' : BoxExchange δ t D ((K + 1) * l) η' Φ)
    (hg : ∀ (g : Site4D N → G) V, Φ (gaugeTransform4D g V) = Φ V)
    (ht : ∀ (v : Site4D N) V, Φ (pullBack (moveBy v) V) = Φ V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, Φ (pullBack (isoMap σ v) V) = Φ V)
    {U U' : Link4D N → G} (hU : CleanOn δ t (heightBox N ((K + 1) * l)) U)
    (hU' : CleanOn δ t (heightBox N ((K + 1) * l)) U')
    (hin : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) {c : Fin 4 → ℝ} {E : ℝ}
    (hc0 : ∀ μ, 0 ≤ c μ) (hc : ∀ μ s, (layerLinks N μ s).card * η ≤ c μ)
    (hE : ∀ μ, r μ * ((4 * (K : ℝ) ^ 2 + 1) *
      (((2 * (K + 2) * l * ((K + 1) * l) : ℕ) : ℝ) * c μ)) ≤ E) :
    |Φ U' - Φ U| ≤ (tileAbs K (m 0) (fun x₀ ↦ tileAbs K (m 1) (fun x₁ ↦ tileAbs K (m 2) (fun x₂ ↦
      tileAbs K (m 3) (fun x₃ ↦ |wordsValue Φ U' l ((K + 1) * l) ![x₀, x₁, x₂, x₃] -
        wordsValue Φ U l ((K + 1) * l) ![x₀, x₁, x₂, x₃]|)))) + 80 * E) /
          ((∏ κ, 2 * r κ : ℕ) : ℝ) + η' := by
  have hl0 : 0 < l := by omega
  have h1 := copies_formula hδ h0 hl0 T hΦ' hiso hU hU' hin
  have h2 := abs_runs_sub_le hδ h0 hl hΦ hg ht hU' hU T hc0 hc hE
  have hR : (0 : ℝ) < ((∏ κ, 2 * r κ : ℕ) : ℝ) := by
    refine Nat.cast_pos.mpr (prod_pos fun κ _ ↦ ?_)
    have h3 := (tileNumbers_pos T κ).2
    omega
  obtain ⟨R, hRe⟩ : ∃ R : ℝ, R = ((∏ κ, 2 * r κ : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hRe] at h1 hR ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = wordsValue Φ U' l ((K + 1) * l) (fun κ ↦ allCells K (r κ)) -
      wordsValue Φ U l ((K + 1) * l) (fun κ ↦ allCells K (r κ)) := ⟨_, rfl⟩
  rw [← hX] at h1 h2
  have h3 : |R * (Φ U' - Φ U)| ≤ |X| + R * η' := by
    have h4 := abs_sub_abs_le_abs_sub (R * (Φ U' - Φ U)) X
    rw [abs_sub_comm] at h1
    linarith only [h4, h1]
  rw [abs_mul, abs_of_pos hR] at h3
  rw [div_add' _ _ _ hR.ne', le_div_iff₀ hR]
  linarith only [h2, h3]

end Main

end

end Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
