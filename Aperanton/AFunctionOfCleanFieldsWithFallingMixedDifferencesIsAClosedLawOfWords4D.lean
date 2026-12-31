/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
import Aperanton.TheValueOfAWordThroughManyCellsIsASumOverTilesOnOneAndTwoCells4D
/-!
# A function of clean fields with falling mixed differences is a closed law of words

Namespace `Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D`.

## What it binds

A function `Φ` of the link fields of a torus with four sides, with values in any group, that is
unchanged by gauge transformations and by translations. THE EXCHANGE FOR ONE LINK (`LinkExchange`):
the change of `Φ`, when one link of a clean field moves, reads the field farther than `D` places
from the link by at most `η`. A field `U` that is clean on a box of a second torus, and its
pull-backs by maps of the coordinates whose axis `μ` runs through the cells of the box as a closed
word says: a letter is a cell of `l > D` places and a direction (`runHeight`, `Follows`,
`wordHeight`).

## What it proves

1. `abs_mixed_le_card`: ONE LINK AFTER THE OTHER, IN TWO SURROUNDINGS. Two clean fields that agree
   near a set of links move there in the same way by a small length; the two changes of `Φ` differ
   by at most the number of the links times `η`.
2. `layer_exchange`: the same for one step of one layer of a map, by the set 1222sy.
3. `height_exchange`: FROM ONE HEIGHT TO ANOTHER ONE, in two surroundings: the changes of `Φ` differ
   by at most the sum of the differences of the heights times the number of the links of a layer
   times `η`.
4. `closedLaw_of_exchange`: `Φ` IS A CLOSED LAW OF THE WORDS in the sense of set 1222sx
   (`ClosedLaw`), for arcs of at most `B` letters, with the error `B l top c`, where `top` is the
   height of the box and `c` the number of the links of a layer times `η`. With `runs_line` the
   formula of the tiles applies.

## The proof

A step of one layer moves every link of the layer by one square of the field after a gauge
transformation, and all fields in between are clean; so the exchange is asked of single links
between clean fields only. Two heights are joined by such steps: a highest place where the first
height is above the second one can be lowered (`exists_lowerable`). Two arcs with the same ends and
the same length differ in their inner letters only, and one letter is longer than `D`; so the steps
of the first arc are the same in both surroundings.

## The row

The error counts the links of one layer once. After a sum over the four axes it is divided by the
number of the copies of the box in the torus, and the torus drops out. A bound with the square of
the changed set, as the exchange of outsides gives it for one set, reads the torus here.

## The constants at the values the hypotheses force

`t + 4 t` is the cleanness of the fields in between: every link is off by at most `t`, a square by
at most `4 t` more. The axis has at least two places. `B l top` is the area between two arcs of `B`
letters in a box of the height `top`.

## The controls

`η = 0` (a sum of functions of single links and squares, `D` at least one): the law has no error.
The forged claim that the law has no error at every `η` is refused.

## The field it works towards

The comparison of the actions of two clean fields of a level that agree off a box, with constants
that read neither the box nor the level, for the chance of a rough place at the next level and the
exchange of outsides (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2) (root
2935).

## The names it supplies

`moveOf`; `moveOf_one`; `moveOf_zero`; `moveOf_neg_one`; `fits_moveOf`; `Gentle`; `heightMap`;
`heightMap_fit`; `heightMap_val`; `heightMap_dir`; `lowers_heightMap`; `Within`; `within_self`;
`within_next`; `within_mono`; `LinkExchange`; `mixLinks`; `mixLinks_mem`; `mixLinks_notMem`;
`mixLinks_clean`; `abs_mixed_le_card`; `layerLinks`; `mem_layerLinks`; `heightValue`;
`heightMap_congr`; `clean_gauge`; `layer_exchange`; `exists_lowerable`; `gentle_lowered`;
`sum_natAbs_lowered`; `Admitted`; `height_exchange`; `runHeight`; `Follows`; `runHeight_step`;
`runHeight_nonneg`; `runs_line`; `arc_length_pos`; `arc_getD_zero`; `arc_getD_last`;
`arc_getD_next`; `wordHeight`; `wordHeight_next`; `ringHeight`; `val_next`; `ringHeight_gentle`;
`ringHeight_mem`; `wordHeight_append_left`; `wordHeight_append_right`; `ringHeight_left`;
`ringHeight_right`; `ringHeight_turn`; `coordMap_ext`; `heightValue_moved`; `sum_natAbs_le`;
`closedLaw_of_exchange`.

## The domain of the statements

Every group with a length `IsLength` as in root 2983; tori with any four sides, the axis `μ` a
multiple of the length of a cell; every `Φ` with the three properties.
-/

set_option autoImplicit false

namespace Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (IsLength loop Clean clean_iff)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheValueOfAWordThroughManyCellsIsASumOverTilesOnOneAndTwoCells4D (Arc arc_append
  ClosedLaw LineOfCells)

/-! ## Section 1. Maps of an axis given by a height -/

section Heights

/-- The move that belongs to a step of a height. -/
def moveOf (z : ℤ) : Move :=
  if z = 1 then Move.up else if z = -1 then Move.down else Move.stay

theorem moveOf_one : moveOf 1 = Move.up := rfl

theorem moveOf_zero : moveOf 0 = Move.stay := rfl

theorem moveOf_neg_one : moveOf (-1) = Move.down := rfl

theorem fits_moveOf (n : ℕ) {a b : ℤ} (h : |b - a| ≤ 1) :
    Fits (moveOf (b - a)) (a : ZMod n) (b : ZMod n) := by
  have h1 := abs_le.mp h
  have h2 : b - a = 1 ∨ b - a = 0 ∨ b - a = -1 := by omega
  rcases h2 with h2 | h2 | h2
  · rw [h2, moveOf_one]
    have h3 : b = a + 1 := by omega
    change (b : ZMod n) = (a : ZMod n) + 1
    rw [h3, Int.cast_add, Int.cast_one]
  · rw [h2, moveOf_zero]
    have h3 : b = a := by omega
    change (b : ZMod n) = (a : ZMod n)
    rw [h3]
  · rw [h2, moveOf_neg_one]
    have h3 : a = b + 1 := by omega
    change (a : ZMod n) = (b : ZMod n) + 1
    rw [h3, Int.cast_add, Int.cast_one]

/-- A height on a ring of places that changes by at most one from place to place. -/
def Gentle {n : ℕ} (H : ZMod n → ℤ) : Prop := ∀ i, |H (i + 1) - H i| ≤ 1

variable {N' N : Fin 4 → ℕ} {μ : Fin 4}

/-- The map whose axis `μ` runs through the places given by a height. -/
def heightMap (φ : CoordMap N' N) (μ : Fin 4) (H : ZMod (N' μ) → ℤ) : CoordMap N' N :=
  onAxis φ μ (fun i ↦ (H i : ZMod (N μ))) fun i ↦ moveOf (H (i + 1) - H i)

theorem heightMap_fit {φ : CoordMap N' N} (hφ : FitMap φ) {H : ZMod (N' μ) → ℤ}
    (hH : Gentle H) : FitMap (heightMap φ μ H) :=
  onAxis_fit hφ μ fun i ↦ fits_moveOf (N μ) (hH i)

theorem heightMap_val (φ : CoordMap N' N) (H : ZMod (N' μ) → ℤ) (i : ZMod (N' μ)) :
    (heightMap φ μ H).val μ i = (H i : ZMod (N μ)) :=
  congrFun (onAxis_val_self φ μ _ _) i

theorem heightMap_dir (φ : CoordMap N' N) (H : ZMod (N' μ) → ℤ) (i : ZMod (N' μ)) :
    (heightMap φ μ H).dir μ i = moveOf (H (i + 1) - H i) :=
  congrFun (onAxis_dir_self φ μ _ _) i

/-- **LOWERING A HEIGHT AT ONE PLACE** is a step of one layer. -/
theorem lowers_heightMap (φ : CoordMap N' N) {H : ZMod (N' μ) → ℤ} {s : ZMod (N' μ)}
    (h1 : ∀ i : ZMod (N' μ), i + 1 ≠ i) (hH : Gentle H)
    (hH' : Gentle (Function.update H s (H s - 1))) :
    Lowers (heightMap φ μ H) (heightMap φ μ (Function.update H s (H s - 1))) μ s where
  val_other κ hκ := (onAxis_val_of_ne φ hκ _ _).trans (onAxis_val_of_ne φ hκ _ _).symm
  dir_other κ hκ := (onAxis_dir_of_ne φ hκ _ _).trans (onAxis_dir_of_ne φ hκ _ _).symm
  val_off i hi := by
    rw [heightMap_val, heightMap_val, Function.update_of_ne hi]
  dir_off i hi hi' := by
    rw [heightMap_dir, heightMap_dir, Function.update_of_ne hi, Function.update_of_ne hi']
  val_at := by
    rw [heightMap_val, heightMap_val, Function.update_self, Int.cast_sub, Int.cast_one,
      sub_add_cancel]
  dir_at := by
    have h2 := abs_le.mp (hH s)
    have h3 := hH' s
    rw [Function.update_self, Function.update_of_ne (h1 s)] at h3
    have h4 := abs_le.mp h3
    rw [heightMap_dir, heightMap_dir, Function.update_self, Function.update_of_ne (h1 s)]
    have h5 : H (s + 1) - H s = 0 ∨ H (s + 1) - H s = -1 := by omega
    rcases h5 with h5 | h5
    · have h6 : H (s + 1) - (H s - 1) = 1 := by omega
      rw [h5, h6]
      exact Or.inl ⟨rfl, rfl⟩
    · have h6 : H (s + 1) - (H s - 1) = 0 := by omega
      rw [h5, h6]
      exact Or.inr ⟨rfl, rfl⟩
  dir_before i hi := by
    have hne : i ≠ s := fun h ↦ h1 i (hi.trans h.symm)
    have h2 := abs_le.mp (hH i)
    have h3 := hH' i
    rw [hi, Function.update_self, Function.update_of_ne hne] at h3
    have h4 := abs_le.mp h3
    rw [hi] at h2
    rw [heightMap_dir, heightMap_dir, hi, Function.update_self, Function.update_of_ne hne]
    have h5 : H s - H i = 1 ∨ H s - H i = 0 := by omega
    rcases h5 with h5 | h5
    · have h6 : H s - 1 - H i = 0 := by omega
      rw [h5, h6]
      exact Or.inl ⟨rfl, rfl⟩
    · have h6 : H s - 1 - H i = -1 := by omega
      rw [h5, h6]
      exact Or.inr ⟨rfl, rfl⟩

end Heights

/-! ## Section 2. One link after the other in two surroundings -/

section Links

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ}

/-- Two places of a ring that are at most `D` steps apart. -/
def Within {n : ℕ} (D : ℕ) (a b : ZMod n) : Prop := ∃ k : ℕ, k ≤ D ∧ (b = a + k ∨ a = b + k)

theorem within_self {n : ℕ} (D : ℕ) (a : ZMod n) : Within D a a :=
  ⟨0, Nat.zero_le D, Or.inl (by rw [Nat.cast_zero, add_zero])⟩

theorem within_next {n : ℕ} {D : ℕ} {a b : ZMod n} (h : Within D a b) :
    Within (D + 1) a (b + 1) := by
  obtain ⟨k, hk, h | h⟩ := h
  · exact ⟨k + 1, Nat.succ_le_succ hk, Or.inl (by rw [h, Nat.cast_add, Nat.cast_one, add_assoc])⟩
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · refine ⟨1, Nat.succ_le_succ (Nat.zero_le D), Or.inl ?_⟩
      rw [h, h0, Nat.cast_zero, add_zero, Nat.cast_one]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨j, by omega, Or.inr ?_⟩
      rw [h, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (j : ZMod n) 1]

theorem within_mono {n : ℕ} {D D' : ℕ} (hD : D ≤ D') {a b : ZMod n} (h : Within D a b) :
    Within D' a b := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk.trans hD, h⟩

/-- **THE EXCHANGE FOR ONE LINK**: the change of `Φ`, when one link of a `t`-clean field moves,
    reads the field farther than `D` places from the link by at most `η`. -/
def LinkExchange (δ : G → ℝ) (t : ℝ) (D : ℕ) (η : ℝ) (Φ : (Link4D N → G) → ℝ) : Prop :=
  ∀ (e : Link4D N) (V₀ V₁ W₀ W₁ : Link4D N → G), Clean δ t V₀ → Clean δ t V₁ → Clean δ t W₀ →
    Clean δ t W₁ → (∀ e', e' ≠ e → V₁ e' = V₀ e') → (∀ e', e' ≠ e → W₁ e' = W₀ e') →
      (∀ e' : Link4D N, (∀ κ, Within D (e.1 κ) (e'.1 κ)) → W₀ e' = V₀ e') → W₁ e = V₁ e →
        |Φ V₁ - Φ V₀ - Φ W₁ + Φ W₀| ≤ η

/-- The field with the values of `V'` on a set of links and those of `V` off it. -/
def mixLinks (V V' : Link4D N → G) (S : Finset (Link4D N)) : Link4D N → G :=
  open Classical in fun e ↦ if e ∈ S then V' e else V e

omit [Group G] in
theorem mixLinks_mem (V V' : Link4D N → G) {S : Finset (Link4D N)} {e : Link4D N} (h : e ∈ S) :
    mixLinks V V' S e = V' e := by
  unfold mixLinks
  exact ite_eq_left h

omit [Group G] in
theorem mixLinks_notMem (V V' : Link4D N → G) {S : Finset (Link4D N)} {e : Link4D N}
    (h : e ∉ S) : mixLinks V V' S e = V e := by
  unfold mixLinks
  exact ite_eq_right h

theorem mixLinks_clean (hδ : IsLength δ) {t r : ℝ} {V V' : Link4D N → G} (hr : 0 ≤ r)
    (hV : Clean δ t V) (h : ∀ e, δ (V' e * (V e)⁻¹) ≤ r) (S : Finset (Link4D N)) :
    Clean δ (t + 4 * r) (mixLinks V V' S) := by
  refine hV.of_close hδ fun e ↦ ?_
  by_cases he : e ∈ S
  · rw [mixLinks_mem V V' he]
    exact h e
  · rw [mixLinks_notMem V V' he]
    exact (hδ.self _).le.trans hr

/-- **ONE LINK AFTER THE OTHER, IN TWO SURROUNDINGS.** A clean field `V` moves to `V'` on the links
    of a set `S`, and a clean field `W` to `W'` on the same links; near every link of `S` the two
    pairs are the same. Then the two changes of `Φ` differ by at most the number of the links of
    `S` times `η`. -/
theorem abs_mixed_le_card (hδ : IsLength δ) {t r η : ℝ} {D : ℕ} {Φ : (Link4D N → G) → ℝ}
    (hΦ : LinkExchange δ (t + 4 * r) D η Φ) {V V' W W' : Link4D N → G} (hr : 0 ≤ r)
    (hV : Clean δ t V) (hW : Clean δ t W) (h : ∀ e, δ (V' e * (V e)⁻¹) ≤ r)
    (h' : ∀ e, δ (W' e * (W e)⁻¹) ≤ r) (S : Finset (Link4D N)) (hS : ∀ e, e ∉ S → V' e = V e)
    (hS' : ∀ e, e ∉ S → W' e = W e)
    (near : ∀ e ∈ S, ∀ e' : Link4D N, (∀ κ, Within D (e.1 κ) (e'.1 κ)) →
      W e' = V e' ∧ W' e' = V' e') :
    |Φ V' - Φ V - Φ W' + Φ W| ≤ S.card * η := by
  classical
  have key : ∀ T : Finset (Link4D N), T ⊆ S →
      |Φ (mixLinks V V' T) - Φ V - Φ (mixLinks W W' T) + Φ W| ≤ T.card * η := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have e1 : mixLinks V V' ∅ = V := funext fun e ↦ mixLinks_notMem V V' (notMem_empty e)
      have e2 : mixLinks W W' ∅ = W := funext fun e ↦ mixLinks_notMem W W' (notMem_empty e)
      exact le_of_eq (by
        rw [e1, e2, sub_self, zero_sub, neg_add_cancel, abs_zero, card_empty, Nat.cast_zero,
          zero_mul])
    | insert a T ha ih =>
      intro hT
      have haS : a ∈ S := hT (mem_insert_self a T)
      have hTS : T ⊆ S := fun e he ↦ hT (mem_insert_of_mem he)
      have off : ∀ (X X' : Link4D N → G) (e' : Link4D N), e' ≠ a →
          mixLinks X X' (insert a T) e' = mixLinks X X' T e' := by
        intro X X' e' he'
        by_cases h1 : e' ∈ T
        · rw [mixLinks_mem X X' h1, mixLinks_mem X X' (mem_insert_of_mem h1)]
        · rw [mixLinks_notMem X X' h1,
            mixLinks_notMem X X' fun h2 ↦ (mem_insert.mp h2).elim he' h1]
      have same : ∀ e' : Link4D N, (∀ κ, Within D (a.1 κ) (e'.1 κ)) →
          mixLinks W W' T e' = mixLinks V V' T e' := by
        intro e' he'
        obtain ⟨h1, h2⟩ := near a haS e' he'
        by_cases h3 : e' ∈ T
        · rw [mixLinks_mem W W' h3, mixLinks_mem V V' h3, h2]
        · rw [mixLinks_notMem W W' h3, mixLinks_notMem V V' h3, h1]
      have at_a : mixLinks W W' (insert a T) a = mixLinks V V' (insert a T) a := by
        rw [mixLinks_mem W W' (mem_insert_self a T), mixLinks_mem V V' (mem_insert_self a T)]
        exact (near a haS a fun κ ↦ within_self D (a.1 κ)).2
      have h3 := abs_le.mp (hΦ a (mixLinks V V' T) (mixLinks V V' (insert a T))
        (mixLinks W W' T) (mixLinks W W' (insert a T)) (mixLinks_clean hδ hr hV h T)
        (mixLinks_clean hδ hr hV h _) (mixLinks_clean hδ hr hW h' T)
        (mixLinks_clean hδ hr hW h' _) (off V V') (off W W') same at_a)
      have h4 := abs_le.mp (ih hTS)
      rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith only [h3.1, h4.1], by linarith only [h3.2, h4.2]⟩
  have e1 : mixLinks V V' S = V' := by
    funext e
    by_cases he : e ∈ S
    · exact mixLinks_mem V V' he
    · exact (mixLinks_notMem V V' he).trans (hS e he).symm
  have e2 : mixLinks W W' S = W' := by
    funext e
    by_cases he : e ∈ S
    · exact mixLinks_mem W W' he
    · exact (mixLinks_notMem W W' he).trans (hS' e he).symm
  have h5 := key S (Subset.refl S)
  rwa [e1, e2] at h5

end Links

/-! ## Section 3. One layer after the other in two surroundings -/

section Layers

variable {N' N : Fin 4 → ℕ} [∀ κ, NeZero (N' κ)] {G : Type*} [Group G] {δ : G → ℝ} {μ : Fin 4}

/-- The links that start on one layer. -/
def layerLinks (N' : Fin 4 → ℕ) [∀ κ, NeZero (N' κ)] (μ : Fin 4) (s : ZMod (N' μ)) :
    Finset (Link4D N') :=
  open Classical in univ.filter fun e ↦ e.1 μ = s

theorem mem_layerLinks {s : ZMod (N' μ)} {e : Link4D N'} : e ∈ layerLinks N' μ s ↔ e.1 μ = s := by
  classical
  unfold layerLinks
  rw [mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ e, h⟩⟩

/-- The value of `Φ` on a field whose axis `μ` runs through a height. -/
def heightValue (Φ : (Link4D N' → G) → ℝ) (φ : CoordMap N' N) (U : Link4D N → G) (μ : Fin 4)
    (H : ZMod (N' μ) → ℤ) : ℝ := Φ (pullBack (heightMap φ μ H) U)

omit [∀ κ, NeZero (N' κ)] in
/-- Two heights that agree at the two ends of a link give the same map there. -/
theorem heightMap_congr (φ : CoordMap N' N) (U : Link4D N → G) {H K : ZMod (N' μ) → ℤ}
    {e : Link4D N'} (h1 : K (e.1 μ) = H (e.1 μ)) (h2 : K (e.1 μ + 1) = H (e.1 μ + 1)) :
    pullBack (heightMap φ μ K) U e = pullBack (heightMap φ μ H) U e := by
  obtain ⟨x, ν⟩ := e
  have s1 : ∀ y : Site4D N', K (y μ) = H (y μ) →
      onSites (heightMap φ μ K) y = onSites (heightMap φ μ H) y := by
    intro y hy
    funext κ
    by_cases hκ : κ = μ
    · subst hκ
      change (heightMap φ κ K).val κ (y κ) = (heightMap φ κ H).val κ (y κ)
      rw [heightMap_val, heightMap_val, hy]
    · exact congrFun ((onAxis_val_of_ne φ hκ _ _).trans (onAxis_val_of_ne φ hκ _ _).symm) (y κ)
  refine pullBack_congr U (s1 x h1) (s1 _ ?_) ?_
  · by_cases hν : μ = ν
    · subst hν
      rw [shift_self_apply]
      exact h2
    · rw [shift_apply_of_ne x hν]
      exact h1
  · by_cases hν : ν = μ
    · subst hν
      rw [heightMap_dir, heightMap_dir]
      exact congrArg moveOf (congrArg₂ (· - ·) h2 h1)
    · exact congrFun ((onAxis_dir_of_ne φ hν _ _).trans (onAxis_dir_of_ne φ hν _ _).symm) (x ν)

omit [∀ κ, NeZero (N' κ)] in
/-- A gauge transform of a clean field is clean. -/
theorem clean_gauge (hδ : IsLength δ) {t : ℝ} (g : Site4D N' → G) {V : Link4D N' → G}
    (hV : Clean δ t V) : Clean δ t (gaugeTransform4D g V) := fun p ↦ by
  rw [plaquetteHolonomy4D_gaugeTransform, hδ.conj]
  exact hV p

/-- **ONE LAYER IN TWO SURROUNDINGS.** Two heights agree within `D + 1` places of `s` and are
    lowered there by one step. The two changes of `Φ` differ by at most the number of the links of a
    layer times `η`. -/
theorem layer_exchange (hδ : IsLength δ) {t η : ℝ} (h0 : 0 ≤ t) {D : ℕ}
    {Φ : (Link4D N' → G) → ℝ} (hΦ : LinkExchange δ (t + 4 * t) D η Φ)
    (hg : ∀ (g : Site4D N' → G) V, Φ (gaugeTransform4D g V) = Φ V) {A : Set (Site4D N)}
    {U : Link4D N → G} (hU : CleanOn δ t A U) {φ : CoordMap N' N} (hφ : FitMap φ)
    (h1 : ∀ i : ZMod (N' μ), i + 1 ≠ i) {H K : ZMod (N' μ) → ℤ} {s : ZMod (N' μ)}
    (hH : Gentle H) (hH' : Gentle (Function.update H s (H s - 1))) (hK : Gentle K)
    (hK' : Gentle (Function.update K s (K s - 1)))
    (near : ∀ i, Within (D + 1) s i → K i = H i)
    (aH : ∀ x, onSites (heightMap φ μ H) x ∈ A)
    (aH' : ∀ x, onSites (heightMap φ μ (Function.update H s (H s - 1))) x ∈ A)
    (aK : ∀ x, onSites (heightMap φ μ K) x ∈ A)
    (aK' : ∀ x, onSites (heightMap φ μ (Function.update K s (K s - 1))) x ∈ A) :
    |heightValue Φ φ U μ (Function.update H s (H s - 1)) - heightValue Φ φ U μ H -
      heightValue Φ φ U μ (Function.update K s (K s - 1)) + heightValue Φ φ U μ K| ≤
        (layerLinks N' μ s).card * η := by
  have hs : K s = H s := near s (within_self _ s)
  have near' : ∀ i, Within (D + 1) s i →
      Function.update K s (K s - 1) i = Function.update H s (H s - 1) i := by
    intro i hi
    by_cases h : i = s
    · rw [h, Function.update_self, Function.update_self, hs]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact near i hi
  -- the two gauge transformations are the same
  have eg : layerGauge U (heightMap φ μ (Function.update K s (K s - 1))) μ s =
      layerGauge U (heightMap φ μ (Function.update H s (H s - 1))) μ s := by
    funext x
    by_cases hx : x μ = s
    · rw [layerGauge_at U hx, layerGauge_at U hx]
      refine congrArg (fun z ↦ U (z, μ)) (funext fun κ ↦ ?_)
      by_cases hκ : κ = μ
      · subst hκ
        change (heightMap φ κ _).val κ (x κ) = (heightMap φ κ _).val κ (x κ)
        rw [heightMap_val, heightMap_val, hx, near' s (within_self _ s)]
      · exact congrFun ((onAxis_val_of_ne φ hκ _ _).trans (onAxis_val_of_ne φ hκ _ _).symm) (x κ)
    · rw [layerGauge_off U hx, layerGauge_off U hx]
  have fH := heightMap_fit hφ hH
  have fH' := heightMap_fit hφ hH'
  have fK := heightMap_fit hφ hK
  have fK' := heightMap_fit hφ hK'
  have LH := lowers_heightMap φ h1 hH hH'
  have LK := lowers_heightMap φ h1 hK hK'
  have mH := length_lowered hδ h0 hU fH fH' LH (h1 s) aH aH'
  have mK := length_lowered hδ h0 hU fK fK' LK (h1 s) aK aK'
  have clean : ∀ {ψ : CoordMap N' N}, FitMap ψ → (∀ x, onSites ψ x ∈ A) → ∀ g : Site4D N' → G,
      Clean δ t (gaugeTransform4D g (pullBack ψ U)) := by
    intro ψ hψ aψ g
    have c1 : Clean δ t (pullBack ψ U) :=
      (cleanOn_univ hδ).mp (cleanOn_pullBack hδ h0 hU hψ fun x _ ↦ aψ x)
    exact clean_gauge hδ g c1
  have h2 := abs_mixed_le_card hδ hΦ h0 (clean fH aH _) (clean fK aK _) (fun e ↦ (mH e).1)
    (fun e ↦ (mK e).1) (layerLinks N' μ s)
    (fun e he ↦ (mH e).2 fun h ↦ he (mem_layerLinks.mpr h))
    (fun e he ↦ (mK e).2 fun h ↦ he (mem_layerLinks.mpr h)) (by
      intro e he e' he'
      have hw : Within D s (e'.1 μ) := by
        rw [← mem_layerLinks.mp he]
        exact he' μ
      have w1 := within_mono (Nat.le_succ D) hw
      have w2 := within_next hw
      refine ⟨?_, heightMap_congr φ U (near' _ w1) (near' _ w2)⟩
      change layerGauge U _ μ s e'.1 * pullBack (heightMap φ μ K) U e' *
        (layerGauge U _ μ s (shiftSite4D e'.1 e'.2))⁻¹ = layerGauge U _ μ s e'.1 *
          pullBack (heightMap φ μ H) U e' * (layerGauge U _ μ s (shiftSite4D e'.1 e'.2))⁻¹
      rw [eg, heightMap_congr φ U (near _ w1) (near _ w2)])
  rw [hg, hg] at h2
  exact h2

end Layers

/-! ## Section 4. From one height to another one in two surroundings -/

section Chain

variable {N' N : Fin 4 → ℕ} [∀ κ, NeZero (N' κ)] {G : Type*} [Group G] {δ : G → ℝ} {μ : Fin 4}

/-- **THE HIGHEST PLACE CAN BE LOWERED.** Two gentle heights on a ring; at some place the first one
    is above the second one. Then there is such a place where the first one can be lowered by one
    step and stays gentle. -/
theorem exists_lowerable {n : ℕ} [NeZero n] (h1 : ∀ i : ZMod n, i + 1 ≠ i) {H K : ZMod n → ℤ}
    (hH : Gentle H) (hK : Gentle K) (h : ∃ i, K i < H i) :
    ∃ s, K s < H s ∧ H (s + 1) ≤ H s ∧ H (s - 1) ≤ H s ∧
      Gentle (Function.update H s (H s - 1)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  obtain ⟨s, hs, hmax⟩ := exists_max_image (univ.filter fun i ↦ K i < H i) H
    ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
  have hs' : K s < H s := (mem_filter.mp hs).2
  have hmax' : ∀ i, K i < H i → H i ≤ H s := fun i hi ↦
    hmax i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  have up : H (s + 1) ≤ H s := by
    by_contra hlt
    have a1 := abs_le.mp (hK s)
    have a2 := hmax' (s + 1) (by omega)
    omega
  have dn : H (s - 1) ≤ H s := by
    by_contra hlt
    have a1 := abs_le.mp (hK (s - 1))
    rw [sub_add_cancel] at a1
    have a2 := hmax' (s - 1) (by omega)
    omega
  refine ⟨s, hs', up, dn, fun i ↦ ?_⟩
  have b1 := abs_le.mp (hH i)
  by_cases hi : i = s
  · rw [hi, Function.update_self, Function.update_of_ne (h1 s)]
    rw [hi] at b1
    exact abs_le.mpr ⟨by omega, by omega⟩
  · by_cases hi' : i + 1 = s
    · have e : i = s - 1 := eq_sub_of_add_eq hi'
      rw [Function.update_of_ne hi, hi', Function.update_self]
      rw [hi'] at b1
      rw [e] at b1 ⊢
      exact abs_le.mpr ⟨by omega, by omega⟩
    · rw [Function.update_of_ne hi, Function.update_of_ne hi']
      exact hH i

/-- A height that agrees with `H` at `s` and at its two neighbours can be lowered with it. -/
theorem gentle_lowered {n : ℕ} (h1 : ∀ i : ZMod n, i + 1 ≠ i) {H K : ZMod n → ℤ} {s : ZMod n}
    (hK : Gentle K) (e0 : K s = H s) (e1 : K (s + 1) = H (s + 1)) (e2 : K (s - 1) = H (s - 1))
    (u : H (s + 1) ≤ H s) (d : H (s - 1) ≤ H s) :
    Gentle (Function.update K s (K s - 1)) := by
  intro i
  have b1 := abs_le.mp (hK i)
  by_cases hi : i = s
  · rw [hi, Function.update_self, Function.update_of_ne (h1 s)]
    rw [hi] at b1
    exact abs_le.mpr ⟨by omega, by omega⟩
  · by_cases hi' : i + 1 = s
    · have e : i = s - 1 := eq_sub_of_add_eq hi'
      rw [Function.update_of_ne hi, hi', Function.update_self]
      rw [hi'] at b1
      rw [e] at b1 ⊢
      exact abs_le.mpr ⟨by omega, by omega⟩
    · rw [Function.update_of_ne hi, Function.update_of_ne hi']
      exact hK i

/-- The height that is lowered comes nearer by one. -/
theorem sum_natAbs_lowered {n : ℕ} [NeZero n] {H K : ZMod n → ℤ} {s : ZMod n} (hs : K s < H s)
    {m : ℕ} (hm : ∑ i, (K i - H i).natAbs = m + 1) :
    ∑ i, (K i - Function.update H s (H s - 1) i).natAbs = m := by
  classical
  rw [← add_sum_erase univ _ (mem_univ s)] at hm ⊢
  have e1 : ∑ i ∈ univ.erase s, (K i - Function.update H s (H s - 1) i).natAbs =
      ∑ i ∈ univ.erase s, (K i - H i).natAbs :=
    sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [e1, Function.update_self]
  omega

/-- What is asked of the heights: they are gentle, and the maps go to a set on which the field is
    clean. `P` is a property of integers that holds between two of them. -/
def Admitted (φ : CoordMap N' N) (μ : Fin 4) (A : Set (Site4D N)) (P : ℤ → Prop) : Prop :=
  (∀ a b c, P a → P c → a ≤ b → b ≤ c → P b) ∧
    ∀ H : ZMod (N' μ) → ℤ, Gentle H → (∀ i, P (H i)) → ∀ x, onSites (heightMap φ μ H) x ∈ A

/-- **FROM ONE HEIGHT TO ANOTHER ONE, IN TWO SURROUNDINGS.** `H₀` goes to `H₁` and `K₀` to `K₁`.
    Where `H₀` and `H₁` differ, `K₀` agrees with `H₀` and `K₁` with `H₁` within `D + 1` places;
    where they agree, `K₀` and `K₁` agree. Then the two changes of `Φ` differ by at most the sum of
    the differences of the heights times `c`, the number of the links of a layer times `η`. -/
theorem height_exchange (hδ : IsLength δ) {t η : ℝ} (h0 : 0 ≤ t) {D : ℕ}
    {Φ : (Link4D N' → G) → ℝ} (hΦ : LinkExchange δ (t + 4 * t) D η Φ)
    (hg : ∀ (g : Site4D N' → G) V, Φ (gaugeTransform4D g V) = Φ V) {A : Set (Site4D N)}
    {U : Link4D N → G} (hU : CleanOn δ t A U) {φ : CoordMap N' N} (hφ : FitMap φ)
    (h1 : ∀ i : ZMod (N' μ), i + 1 ≠ i) {P : ℤ → Prop} (hP : Admitted φ μ A P) {c : ℝ}
    (hc : ∀ s, (layerLinks N' μ s).card * η ≤ c) (m : ℕ) :
    ∀ H₀ H₁ K₀ K₁ : ZMod (N' μ) → ℤ, Gentle H₀ → Gentle H₁ → Gentle K₀ → Gentle K₁ →
      (∀ i, P (H₀ i)) → (∀ i, P (H₁ i)) → (∀ i, P (K₀ i)) → (∀ i, P (K₁ i)) →
      (∀ s, H₁ s ≠ H₀ s → ∀ i, Within (D + 1) s i → K₀ i = H₀ i ∧ K₁ i = H₁ i) →
      (∀ s, H₁ s = H₀ s → K₁ s = K₀ s) → ∑ i, (H₁ i - H₀ i).natAbs = m →
        |heightValue Φ φ U μ H₁ - heightValue Φ φ U μ H₀ -
          heightValue Φ φ U μ K₁ + heightValue Φ φ U μ K₀| ≤ m * c := by
  classical
  induction m with
  | zero =>
    intro H₀ H₁ K₀ K₁ _ _ _ _ _ _ _ _ _ off hm
    have e1 : H₁ = H₀ := funext fun i ↦ by
      have h2 := (sum_eq_zero_iff.mp hm) i (mem_univ i)
      omega
    have e2 : K₁ = K₀ := funext fun i ↦ off i (congrFun e1 i)
    exact le_of_eq (by
      rw [e1, e2, sub_self, zero_sub, neg_add_cancel, abs_zero, Nat.cast_zero, zero_mul])
  | succ m ih =>
    -- the case in which the first height is above the second one at some place
    have step : ∀ H₀ H₁ K₀ K₁ : ZMod (N' μ) → ℤ, Gentle H₀ → Gentle H₁ → Gentle K₀ → Gentle K₁ →
        (∀ i, P (H₀ i)) → (∀ i, P (H₁ i)) → (∀ i, P (K₀ i)) → (∀ i, P (K₁ i)) →
        (∀ s, H₁ s ≠ H₀ s → ∀ i, Within (D + 1) s i → K₀ i = H₀ i ∧ K₁ i = H₁ i) →
        (∀ s, H₁ s = H₀ s → K₁ s = K₀ s) → ∑ i, (H₁ i - H₀ i).natAbs = m + 1 →
          (∃ i, H₁ i < H₀ i) → |heightValue Φ φ U μ H₁ - heightValue Φ φ U μ H₀ -
            heightValue Φ φ U μ K₁ + heightValue Φ φ U μ K₀| ≤ ((m + 1 : ℕ) : ℝ) * c := by
      intro H₀ H₁ K₀ K₁ gH₀ gH₁ gK₀ gK₁ pH₀ pH₁ pK₀ pK₁ near off hm hex
      obtain ⟨s, hs, up, dn, gH'⟩ := exists_lowerable h1 gH₀ gH₁ hex
      have n0 := near s hs.ne
      have w1 : Within (D + 1) s (s + 1) := within_next (within_self D s)
      have w2 : Within (D + 1) s (s - 1) :=
        ⟨1, Nat.succ_le_succ (Nat.zero_le D), Or.inr (by rw [Nat.cast_one, sub_add_cancel])⟩
      have k0 := (n0 s (within_self _ s)).1
      have k1 := (n0 s (within_self _ s)).2
      have gK' := gentle_lowered h1 gK₀ k0 (n0 _ w1).1 (n0 _ w2).1 up dn
      have pH' : ∀ i, P (Function.update H₀ s (H₀ s - 1) i) := by
        intro i
        by_cases hi : i = s
        · rw [hi, Function.update_self]
          exact hP.1 (H₁ s) _ (H₀ s) (pH₁ s) (pH₀ s) (by omega) (by omega)
        · rw [Function.update_of_ne hi]
          exact pH₀ i
      have pK' : ∀ i, P (Function.update K₀ s (K₀ s - 1) i) := by
        intro i
        by_cases hi : i = s
        · rw [hi, Function.update_self, k0]
          exact hP.1 (H₁ s) _ (H₀ s) (pH₁ s) (pH₀ s) (by omega) (by omega)
        · rw [Function.update_of_ne hi]
          exact pK₀ i
      have a1 := layer_exchange hδ h0 hΦ hg hU hφ h1 gH₀ gH' gK₀ gK' (fun i hi ↦ (n0 i hi).1)
        (hP.2 _ gH₀ pH₀) (hP.2 _ gH' pH') (hP.2 _ gK₀ pK₀) (hP.2 _ gK' pK')
      have a2 := ih (Function.update H₀ s (H₀ s - 1)) H₁ (Function.update K₀ s (K₀ s - 1)) K₁
        gH' gH₁ gK' gK₁ pH' pH₁ pK' pK₁ (by
          intro s' hs' i hi
          have old : H₁ s' ≠ H₀ s' := by
            by_cases h2 : s' = s
            · rw [h2]
              exact hs.ne
            · rwa [Function.update_of_ne h2] at hs'
          have n1 := near s' old i hi
          refine ⟨?_, n1.2⟩
          by_cases h2 : i = s
          · rw [h2, Function.update_self, Function.update_self, k0]
          · rw [Function.update_of_ne h2, Function.update_of_ne h2]
            exact n1.1) (by
          intro s' hs'
          by_cases h2 : s' = s
          · rw [h2, Function.update_self] at hs'
            rw [h2, Function.update_self, k0, k1]
            exact hs'
          · rw [Function.update_of_ne h2] at hs' ⊢
            exact off s' hs') (sum_natAbs_lowered hs hm)
      have a3 := abs_le.mp (a1.trans (hc s))
      have a4 := abs_le.mp a2
      rw [Nat.cast_add, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith only [a3.1, a4.1], by linarith only [a3.2, a4.2]⟩
    intro H₀ H₁ K₀ K₁ gH₀ gH₁ gK₀ gK₁ pH₀ pH₁ pK₀ pK₁ near off hm
    by_cases hex : ∃ i, H₁ i < H₀ i
    · exact step H₀ H₁ K₀ K₁ gH₀ gH₁ gK₀ gK₁ pH₀ pH₁ pK₀ pK₁ near off hm hex
    · have hex' : ∃ i, H₀ i < H₁ i := by
        by_contra hno
        have e1 : ∀ i, H₁ i = H₀ i := fun i ↦ by
          have h2 : ¬H₁ i < H₀ i := fun h ↦ hex ⟨i, h⟩
          have h3 : ¬H₀ i < H₁ i := fun h ↦ hno ⟨i, h⟩
          omega
        have h2 : ∑ i, (H₁ i - H₀ i).natAbs = 0 :=
          sum_eq_zero fun i _ ↦ by rw [e1 i, sub_self, Int.natAbs_zero]
        omega
      have hm' : ∑ i, (H₀ i - H₁ i).natAbs = m + 1 := by
        rw [← hm]
        exact sum_congr rfl fun i _ ↦ by rw [← Int.natAbs_neg, neg_sub]
      have h2 := step H₁ H₀ K₁ K₀ gH₁ gH₀ gK₁ gK₀ pH₁ pH₀ pK₁ pK₀
        (fun s hs i hi ↦ (near s hs.symm i hi).symm) (fun s hs ↦ (off s hs.symm).symm) hm' hex'
      have h3 := abs_le.mp h2
      exact abs_le.mpr ⟨by linarith only [h3.2], by linarith only [h3.1]⟩

end Chain

/-! ## Section 5. The height of a word of runs through cells -/

section Words

/-- The height at the place `r` of a run through a cell with `l` places: a letter is a cell and
    whether it is run through upwards. -/
def runHeight (l : ℕ) (a : ℕ × Bool) (r : ℕ) : ℤ :=
  if a.2 then (a.1 : ℤ) * l + r else ((a.1 : ℤ) + 1) * l - r

/-- One run can follow another one: it begins where the other one ends. -/
def Follows (l : ℕ) (a b : ℕ × Bool) : Prop := runHeight l a l = runHeight l b 0

theorem runHeight_step (l : ℕ) (a : ℕ × Bool) (r : ℕ) :
    |runHeight l a (r + 1) - runHeight l a r| ≤ 1 := by
  obtain ⟨j, d⟩ := a
  cases d
  · change |((j : ℤ) + 1) * l - ((r + 1 : ℕ) : ℤ) - (((j : ℤ) + 1) * l - (r : ℤ))| ≤ 1
    rw [Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith only, by linarith only⟩
  · change |(j : ℤ) * l + ((r + 1 : ℕ) : ℤ) - ((j : ℤ) * l + (r : ℤ))| ≤ 1
    rw [Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith only, by linarith only⟩

theorem runHeight_nonneg {l r : ℕ} (hr : r ≤ l) (a : ℕ × Bool) : 0 ≤ runHeight l a r := by
  obtain ⟨j, d⟩ := a
  have h1 : (0 : ℤ) ≤ (j : ℤ) * l := mul_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg l)
  have h2 : (r : ℤ) ≤ l := Nat.cast_le.mpr hr
  cases d
  · change 0 ≤ ((j : ℤ) + 1) * l - (r : ℤ)
    linarith only [h1, h2]
  · change 0 ≤ (j : ℤ) * l + (r : ℤ)
    have h3 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
    linarith only [h1, h3]

/-- The runs through the cells `0, 1, 2, …` are a line of cells. -/
theorem runs_line (l : ℕ) :
    LineOfCells (Follows l) (fun j ↦ (j, true)) fun j ↦ (j, false) where
  up j := by
    change (j : ℤ) * l + (l : ℤ) = ((j + 1 : ℕ) : ℤ) * l + ((0 : ℕ) : ℤ)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  down j := by
    change (((j + 1 : ℕ) : ℤ) + 1) * l - (l : ℤ) = ((j : ℤ) + 1) * l - ((0 : ℕ) : ℤ)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  top j := by
    change (j : ℤ) * l + (l : ℤ) = ((j : ℤ) + 1) * l - ((0 : ℕ) : ℤ)
    rw [Nat.cast_zero]
    ring
  low j := by
    change ((j : ℤ) + 1) * l - (l : ℤ) = (j : ℤ) * l + ((0 : ℕ) : ℤ)
    rw [Nat.cast_zero]
    ring

variable {Λ : Type*} {R : Λ → Λ → Prop}

theorem arc_length_pos {a b : Λ} {w : List Λ} (h : Arc R a b w) : 0 < w.length := by
  cases h with
  | one => exact Nat.one_pos
  | cons _ _ => exact Nat.succ_pos _

theorem arc_getD_zero {a b : Λ} {w : List Λ} (h : Arc R a b w) (d : Λ) : w.getD 0 d = a := by
  cases h with
  | one => rfl
  | cons _ _ => rfl

theorem arc_getD_last {a b : Λ} {w : List Λ} (h : Arc R a b w) (d : Λ) :
    w.getD (w.length - 1) d = b := by
  induction h with
  | one a => rfl
  | cons _ h2 ih =>
    have h3 := arc_length_pos h2
    rename_i w' _
    obtain ⟨n, hn⟩ : ∃ n, w'.length = n + 1 := ⟨w'.length - 1, by omega⟩
    rw [List.length_cons, Nat.add_sub_cancel, hn]
    rw [hn, Nat.add_sub_cancel] at ih
    exact ih

theorem arc_getD_next {a b : Λ} {w : List Λ} (h : Arc R a b w) (d : Λ) :
    ∀ s, s + 1 < w.length → R (w.getD s d) (w.getD (s + 1) d) := by
  induction h with
  | one a =>
    intro s hs
    exact absurd hs (by rw [List.length_singleton]; omega)
  | cons h1 h2 ih =>
    intro s hs
    cases s with
    | zero =>
      exact (congrArg (R _) (arc_getD_zero h2 d)).mpr h1
    | succ s =>
      rw [List.length_cons] at hs
      exact ih s (by omega)

/-- The height of a word at a place. -/
def wordHeight (l : ℕ) (w : List (ℕ × Bool)) (k : ℕ) : ℤ :=
  runHeight l (w.getD (k / l) (0, true)) (k % l)

/-- The next place of a closed word. -/
theorem wordHeight_next {l : ℕ} (hl : 0 < l) {a b : ℕ × Bool} {w : List (ℕ × Bool)}
    (hw : Arc (Follows l) a b w) (hba : Follows l b a) {k : ℕ} (hk : k < w.length * l) :
    wordHeight l w ((k + 1) % (w.length * l)) =
      runHeight l (w.getD (k / l) (0, true)) (k % l + 1) := by
  have h1 := Nat.div_add_mod k l
  have h2 := Nat.mod_lt k hl
  have h3 : k / l < w.length := (Nat.div_lt_iff_lt_mul hl).mpr hk
  obtain ⟨s, hs⟩ : ∃ s, s = k / l := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = k % l := ⟨_, rfl⟩
  rw [← hs, ← hr] at h1 ⊢
  rw [← hr] at h2
  rw [← hs] at h3
  rcases Nat.lt_or_ge (r + 1) l with h4 | h4
  · -- inside a run
    have e1 : k + 1 = l * s + (r + 1) := by omega
    have h5 : l * s + l ≤ w.length * l := by
      calc l * s + l = (s + 1) * l := by ring
        _ ≤ w.length * l := Nat.mul_le_mul_right l h3
    have e2 : (k + 1) % (w.length * l) = l * s + (r + 1) := by
      rw [Nat.mod_eq_of_lt (by omega), e1]
    unfold wordHeight
    rw [e2, Nat.mul_add_div hl, Nat.mul_add_mod, Nat.div_eq_of_lt h4, Nat.mod_eq_of_lt h4,
      Nat.add_zero]
  · have e0 : r + 1 = l := by omega
    have e1 : k + 1 = l * (s + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [e0]
    rcases Nat.lt_or_ge (s + 1) w.length with h5 | h5
    · -- the next run of the word
      have h6 : l * (s + 1) < w.length * l := by
        rw [Nat.mul_comm l (s + 1)]
        exact Nat.mul_lt_mul_of_pos_right h5 hl
      unfold wordHeight
      rw [e1, Nat.mod_eq_of_lt h6, Nat.mul_div_cancel_left _ hl, Nat.mul_mod_right]
      exact Eq.symm (arc_getD_next hw (0, true) s h5)
    · -- the word closes
      have e2 : s + 1 = w.length := by omega
      have e3 : s = w.length - 1 := by omega
      unfold wordHeight
      rw [e1, e2, Nat.mul_comm l w.length, Nat.mod_self, Nat.zero_div, Nat.zero_mod,
        arc_getD_zero hw, e3, arc_getD_last hw]
      exact Eq.symm hba

end Words

/-! ## Section 6. The height of a closed word on a ring of places -/

section Rings

variable {n : ℕ} [NeZero n]

/-- The height of a word on a ring of places, cut off at `top`. -/
def ringHeight (n l : ℕ) (top : ℤ) (w : List (ℕ × Bool)) (i : ZMod n) : ℤ :=
  min (wordHeight l w i.val) top

theorem val_next (i : ZMod n) : (i + 1).val = (i.val + 1) % n := by
  have h : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast]

/-- The height of a closed word changes by at most one from place to place. -/
theorem ringHeight_gentle {l : ℕ} (hl : 0 < l) (top : ℤ) {a b : ℕ × Bool}
    {w : List (ℕ × Bool)} (hw : Arc (Follows l) a b w) (hba : Follows l b a)
    (hn : w.length * l = n) : Gentle (ringHeight n l top w) := by
  intro i
  have hi : i.val < w.length * l := by
    rw [hn]
    exact ZMod.val_lt i
  have h1 := wordHeight_next hl hw hba hi
  have h2 := abs_le.mp
    (runHeight_step l (w.getD (i.val / l) (0, true)) (i.val % l))
  rw [hn] at h1
  unfold ringHeight
  rw [val_next, h1]
  change |min _ top - min (runHeight l (w.getD (i.val / l) (0, true)) (i.val % l)) top| ≤ 1
  exact abs_le.mpr ⟨by omega, by omega⟩

omit [NeZero n] in
theorem ringHeight_mem {l : ℕ} (hl : 0 < l) {top : ℤ} (h0 : 0 ≤ top) (w : List (ℕ × Bool))
    (i : ZMod n) : 0 ≤ ringHeight n l top w i ∧ ringHeight n l top w i ≤ top :=
  ⟨le_min (runHeight_nonneg (Nat.mod_lt _ hl).le _) h0, min_le_right _ _⟩

/-- In the first part of a word its height is the one of this part. -/
theorem wordHeight_append_left {l : ℕ} (hl : 0 < l) (x y : List (ℕ × Bool)) {k : ℕ}
    (hk : k < x.length * l) : wordHeight l (x ++ y) k = wordHeight l x k := by
  unfold wordHeight
  rw [List.getD_append x y (0, true) (k / l) ((Nat.div_lt_iff_lt_mul hl).mpr hk)]

/-- In the second part of a word its height is the one of that part. -/
theorem wordHeight_append_right {l : ℕ} (hl : 0 < l) (x y : List (ℕ × Bool)) (k : ℕ) :
    wordHeight l (x ++ y) (x.length * l + k) = wordHeight l y k := by
  have e1 : (x.length * l + k) / l = x.length + k / l := by
    rw [Nat.mul_comm, Nat.mul_add_div hl]
  have e2 : (x.length * l + k) % l = k % l := by
    rw [Nat.mul_comm, Nat.mul_add_mod]
  unfold wordHeight
  rw [e1, e2, List.getD_append_right x y (0, true) (x.length + k / l) (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

omit [NeZero n] in
theorem ringHeight_left {l : ℕ} (hl : 0 < l) (top : ℤ) (x y : List (ℕ × Bool)) {i : ZMod n}
    (hi : i.val < x.length * l) :
    ringHeight n l top (x ++ y) i = min (wordHeight l x i.val) top :=
  congrArg (fun z ↦ min z top) (wordHeight_append_left hl x y hi)

omit [NeZero n] in
theorem ringHeight_right {l : ℕ} (hl : 0 < l) (top : ℤ) (x y : List (ℕ × Bool)) {i : ZMod n}
    {k : ℕ} (hi : i.val = x.length * l + k) :
    ringHeight n l top (x ++ y) i = min (wordHeight l y k) top := by
  unfold ringHeight
  rw [hi, wordHeight_append_right hl]

/-- **THE WORD READ FROM ANOTHER PLACE** is the word moved round the ring. -/
theorem ringHeight_turn {l : ℕ} (hl : 0 < l) (top : ℤ) (x y : List (ℕ × Bool))
    (hn : (x.length + y.length) * l = n) (i : ZMod n) :
    ringHeight n l top (y ++ x) i =
      ringHeight n l top (x ++ y) (i + ((x.length * l : ℕ) : ZMod n)) := by
  have hi := ZMod.val_lt i
  rw [Nat.add_mul] at hn
  have e0 : (i + ((x.length * l : ℕ) : ZMod n)).val = (i.val + x.length * l) % n := by
    have h : i + ((x.length * l : ℕ) : ZMod n) = ((i.val + x.length * l : ℕ) : ZMod n) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h, ZMod.val_natCast]
  unfold ringHeight
  refine congrArg (fun z ↦ min z top) ?_
  rw [e0]
  rcases Nat.lt_or_ge i.val (y.length * l) with h1 | h1
  · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm, wordHeight_append_right hl,
      wordHeight_append_left hl y x h1]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
    have e1 : (i.val + x.length * l) % n = k := by
      have h2 : i.val + x.length * l = k + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1, hk, wordHeight_append_right hl, wordHeight_append_left hl x y (by omega)]

end Rings

/-! ## Section 7. The closed law -/

section Law

variable {N' N : Fin 4 → ℕ} [∀ κ, NeZero (N' κ)] {G : Type*} [Group G] {δ : G → ℝ} {μ : Fin 4}

omit [∀ κ, NeZero (N' κ)] in
theorem coordMap_ext {φ ψ : CoordMap N' N} (h1 : φ.val = ψ.val) (h2 : φ.dir = ψ.dir) : φ = ψ := by
  obtain ⟨v, d⟩ := φ
  obtain ⟨v', d'⟩ := ψ
  change v = v' at h1
  change d = d' at h2
  rw [h1, h2]

omit [∀ κ, NeZero (N' κ)] in
/-- A height that is moved round the ring has the same value. -/
theorem heightValue_moved {Φ : (Link4D N' → G) → ℝ}
    (ht : ∀ (v : Site4D N') V, Φ (pullBack (moveBy v) V) = Φ V) (φ : CoordMap N' N)
    (U : Link4D N → G) (H : ZMod (N' μ) → ℤ) (c : ZMod (N' μ)) :
    heightValue Φ φ U μ (fun i ↦ H (i + c)) = heightValue Φ φ U μ H := by
  have e : heightMap φ μ (fun i ↦ H (i + c)) =
      compMap (heightMap φ μ H) (moveBy (Pi.single μ c)) := by
    refine coordMap_ext ?_ ?_
    · funext κ i
      change (heightMap φ μ fun i ↦ H (i + c)).val κ i =
        (heightMap φ μ H).val κ (i + (Pi.single μ c : Site4D N') κ)
      by_cases hκ : κ = μ
      · subst hκ
        rw [Pi.single_eq_same, heightMap_val, heightMap_val]
      · rw [Pi.single_eq_of_ne hκ, add_zero]
        exact congrFun ((onAxis_val_of_ne φ hκ _ _).trans (onAxis_val_of_ne φ hκ _ _).symm) i
    · funext κ i
      change (heightMap φ μ fun i ↦ H (i + c)).dir κ i =
        (heightMap φ μ H).dir κ (i + (Pi.single μ c : Site4D N') κ)
      by_cases hκ : κ = μ
      · subst hκ
        rw [Pi.single_eq_same, heightMap_dir, heightMap_dir, add_right_comm i 1 c]
      · rw [Pi.single_eq_of_ne hκ, add_zero]
        exact congrFun ((onAxis_dir_of_ne φ hκ _ _).trans (onAxis_dir_of_ne φ hκ _ _).symm) i
  unfold heightValue
  rw [e, ← pullBack_comp _ (moveBy_fit _), ht]

theorem sum_natAbs_le {n k : ℕ} [NeZero n] {top : ℕ} {H K : ZMod n → ℤ}
    (hH : ∀ i, 0 ≤ H i ∧ H i ≤ top) (hK : ∀ i, 0 ≤ K i ∧ K i ≤ top)
    (h : ∀ i : ZMod n, k ≤ i.val → K i = H i) : ∑ i, (K i - H i).natAbs ≤ k * top := by
  classical
  have h1 : ∀ i : ZMod n, (K i - H i).natAbs ≤ if i.val < k then top else 0 := by
    intro i
    have a1 := hH i
    have a2 := hK i
    by_cases hi : i.val < k
    · rw [ite_eq_left hi]
      omega
    · rw [ite_eq_right hi, h i (by omega), sub_self, Int.natAbs_zero]
  refine (sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right top ?_
  calc (univ.filter fun i : ZMod n ↦ i.val < k).card
      ≤ (range k).card := card_le_card_of_injOn (fun i ↦ i.val)
        (fun i hi ↦ mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp hi)).2))
        ((ZMod.val_injective n).injOn)
    _ = k := card_range k

/-- **A FUNCTION WITH THE EXCHANGE FOR ONE LINK IS A CLOSED LAW OF THE WORDS.** `Φ` is a function of
    the link fields of a torus that is unchanged by gauge transformations and by translations and
    has the exchange for one link at clean fields. Then its value on the pull-back of a clean field
    by the words of runs through cells of `l > D` places is a closed law. Its error is a number of
    places times a height times the number of the links of a layer times `η`. -/
theorem closedLaw_of_exchange (hδ : IsLength δ) {t η : ℝ} (h0 : 0 ≤ t) {D l : ℕ}
    (hl : D + 1 ≤ l) {Φ : (Link4D N' → G) → ℝ} (hΦ : LinkExchange δ (t + 4 * t) D η Φ)
    (hg : ∀ (g : Site4D N' → G) V, Φ (gaugeTransform4D g V) = Φ V)
    (ht : ∀ (v : Site4D N') V, Φ (pullBack (moveBy v) V) = Φ V) {A : Set (Site4D N)}
    {U : Link4D N → G} (hU : CleanOn δ t A U) {φ : CoordMap N' N} (hφ : FitMap φ) {top : ℕ}
    (hA : Admitted φ μ A fun z ↦ 0 ≤ z ∧ z ≤ top) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ s, (layerLinks N' μ s).card * η ≤ c) {n₂ : ℕ} (hn : n₂ * l = N' μ)
    (h2 : 2 ≤ N' μ) (B : ℕ) :
    ClosedLaw (Follows l) (fun w ↦ heightValue Φ φ U μ (ringHeight (N' μ) l top w)) n₂ B
      (((B * l * top : ℕ) : ℝ) * c) where
  turn {_ _ _ _ x y} _ _ _ _ hxy := by
    have e : ringHeight (N' μ) l top (y ++ x) = fun i ↦
        ringHeight (N' μ) l top (x ++ y) (i + ((x.length * l : ℕ) : ZMod (N' μ))) :=
      funext fun i ↦ ringHeight_turn (by omega) top x y (by rw [hxy, hn]) i
    exact ((congrArg (heightValue Φ φ U μ) e).trans (heightValue_moved ht φ U
      (ringHeight (N' μ) l (top : ℤ) (x ++ y)) ((x.length * l : ℕ) : ZMod (N' μ)))).symm
  swap {_ _ _ _ _ _ x x' y y'} hx hx' hy hy' r1 r2 r3 r4 hB lx ly hxy := by
    have hl0 : 0 < l := by omega
    have h1 : ∀ i : ZMod (N' μ), i + 1 ≠ i := by
      intro i h
      have h3 : ((1 : ℕ) : ZMod (N' μ)) = 0 := by
        rw [Nat.cast_one]
        exact add_left_cancel (h.trans (add_zero i).symm)
      have h4 := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 _).mp h3)
      omega
    have px := arc_length_pos hx
    have py := arc_length_pos hy
    have hN : x.length * l + y.length * l = N' μ := by rw [← Nat.add_mul, hxy, hn]
    have pyl : l ≤ y.length * l := Nat.le_mul_of_pos_left l py
    have gentle : ∀ {e f : ℕ × Bool} {w : List (ℕ × Bool)}, Arc (Follows l) e f w →
        Follows l f e → w.length = x.length + y.length →
          Gentle (ringHeight (N' μ) l (top : ℤ) w) := fun hw hf lw ↦
      ringHeight_gentle hl0 _ hw hf (by rw [lw, hxy, hn])
    have mem : ∀ (w : List (ℕ × Bool)) (i : ZMod (N' μ)),
        0 ≤ ringHeight (N' μ) l (top : ℤ) w i ∧ ringHeight (N' μ) l (top : ℤ) w i ≤ top :=
      fun w i ↦ ringHeight_mem hl0 (Nat.cast_nonneg top) w i
    -- where the first words differ
    have far : ∀ s : ZMod (N' μ), ringHeight (N' μ) l (top : ℤ) (x' ++ y) s ≠
        ringHeight (N' μ) l (top : ℤ) (x ++ y) s → l ≤ s.val ∧ s.val + l < x.length * l := by
      intro s hs
      by_contra hno
      refine hs ?_
      rcases Nat.lt_or_ge s.val (x.length * l) with h3 | h3
      · rw [ringHeight_left hl0 _ x' y (by rw [lx]; exact h3), ringHeight_left hl0 _ x y h3]
        refine congrArg (fun z ↦ min z (top : ℤ)) ?_
        unfold wordHeight
        refine congrArg (fun a' ↦ runHeight l a' (s.val % l)) ?_
        rcases Nat.lt_or_ge s.val l with h4 | h4
        · rw [Nat.div_eq_of_lt h4, arc_getD_zero hx, arc_getD_zero hx']
        · have h5 : s.val / l = x.length - 1 := by
            have h6 : s.val / l < x.length := (Nat.div_lt_iff_lt_mul hl0).mpr h3
            have h7 : x.length - 1 ≤ s.val / l := by
              rw [Nat.le_div_iff_mul_le hl0, Nat.sub_mul, Nat.one_mul]
              omega
            exact le_antisymm (Nat.le_sub_one_of_lt h6) h7
          rw [h5, arc_getD_last hx, ← lx, arc_getD_last hx']
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
        rw [ringHeight_right hl0 _ x' y (by rw [lx]; exact hk), ringHeight_right hl0 _ x y hk]
    have small := sum_natAbs_le (k := x.length * l) (mem (x ++ y)) (mem (x' ++ y)) (by
      intro i hi
      by_contra hno
      have h3 := (far i hno).2
      omega)
    have key := height_exchange hδ h0 hΦ hg hU hφ h1 hA hc _ (ringHeight (N' μ) l top (x ++ y))
      (ringHeight (N' μ) l top (x' ++ y)) (ringHeight (N' μ) l top (x ++ y'))
      (ringHeight (N' μ) l top (x' ++ y'))
      (gentle (arc_append hx r1 hy) r2 (List.length_append ..))
      (gentle (arc_append hx' r1 hy) r2 (by rw [List.length_append, lx]))
      (gentle (arc_append hx r3 hy') r4 (by rw [List.length_append, ly]))
      (gentle (arc_append hx' r3 hy') r4 (by rw [List.length_append, lx, ly]))
      (mem _) (mem _) (mem _) (mem _) (by
        intro s hs i hi
        obtain ⟨f1, f2⟩ := far s hs
        have hsN := ZMod.val_lt s
        have hiN := ZMod.val_lt i
        have h3 : i.val < x.length * l := by
          obtain ⟨k, hk, h | h⟩ := hi
          · have e1 : i.val = (s.val + k) % N' μ := by
              rw [h, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
            rw [e1, Nat.mod_eq_of_lt (by omega)]
            omega
          · have e1 : s.val = (i.val + k) % N' μ := by
              rw [h, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
            rcases Nat.lt_or_ge (i.val + k) (N' μ) with h4 | h4
            · rw [Nat.mod_eq_of_lt h4] at e1
              omega
            · rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at e1
              omega
        exact ⟨by rw [ringHeight_left hl0 _ x y' h3, ringHeight_left hl0 _ x y h3],
          by rw [ringHeight_left hl0 _ x' y' (by rw [lx]; exact h3),
            ringHeight_left hl0 _ x' y (by rw [lx]; exact h3)]⟩) (by
        intro s hs
        rcases Nat.lt_or_ge s.val (x.length * l) with h3 | h3
        · rw [ringHeight_left hl0 _ x' y (by rw [lx]; exact h3),
            ringHeight_left hl0 _ x y h3] at hs
          rw [ringHeight_left hl0 _ x' y' (by rw [lx]; exact h3),
            ringHeight_left hl0 _ x y' h3]
          exact hs
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
          rw [ringHeight_right hl0 _ x' y' (by rw [lx]; exact hk),
            ringHeight_right hl0 _ x y' hk]) rfl
    have big := key.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small.trans
      (Nat.mul_le_mul_right top (Nat.mul_le_mul_right l hB)))) hc0)
    have h3 := abs_le.mp big
    have goal : |heightValue Φ φ U μ (ringHeight (N' μ) l top (x ++ y)) -
        heightValue Φ φ U μ (ringHeight (N' μ) l top (x' ++ y)) -
          heightValue Φ φ U μ (ringHeight (N' μ) l top (x ++ y')) +
            heightValue Φ φ U μ (ringHeight (N' μ) l top (x' ++ y'))| ≤
              ((B * l * top : ℕ) : ℝ) * c :=
      abs_le.mpr ⟨by linarith only [h3.2], by linarith only [h3.1]⟩
    exact goal

end Law

end

end Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
