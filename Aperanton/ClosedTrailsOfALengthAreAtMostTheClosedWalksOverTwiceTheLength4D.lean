/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClosedWalksWithNoBacktrackingOnTheTorusOfSideFour4D
import Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D

/-!
# Closed trails of a length are at most the closed walks with no backtracking over twice the length

## What it binds
`closedWalks`, `ClosedNB`, `Closes`, `Follows`, `revStep`, `stepSrc`, `stepDst` and the numbers
`card_closedWalks_four_values` of root 2029; `Chained` of root 2027 (a walk from a site to a
site: every step starts where the step before it ends).

## The statement it supplies
A closed trail is a list of steps `g` with `Chained a g a` for a site `a` and with different
links, `(g.map Prod.fst).Nodup`. Its `2 n` lists, the `n` rotations of `g` and the `n` rotations
of the walk in the other direction, are different closed walks with no backtracking of the
length `n`, and all of them have the set of links of `g`. Hence, for a finite set `S` of closed
trails of the length `n` of which no two have the same set of links,

    2 n · card S   ≤   card (closedWalks M n)

(`two_mul_length_mul_card_trails_le`, `card_trails_le_div`). On the slice of side four, with
the numbers of root 2029: `card S ≤ 240` at the length four, `2560` at six, `47640` at eight
(`card_trails_four_le_240`, `card_trails_six_le_2560`, `card_trails_eight_le_47640`), and
`2 (m + 1) · card S ≤ 64 · 6 · 5^m` at every length `m + 1` (`card_trails_four_succ_le`).

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its form with the bar `1/50` (root 1994): the index set of the sum of squares of root 2015
is a set of closed trails with different sets of links (root 2027), and the sums over it and
over the closed trails left out are taken length by length with these ceilings.

## What it proves
* `revStep_revStep`, `stepSrc_revStep`, `stepDst_revStep`, `follows_revStep`: the step in the
  other direction, and the relation of two consecutive steps read backwards.
* `closes_iff_isChain`, `closedNB_cons_iff`, `closedNB_iff_chain`: a list is closed with no
  backtracking exactly when its cycle is a chain of the relation `Follows`.
* `closedNB_rotate`, `closedNB_revWalk`: a rotation and the walk in the other direction of a
  closed walk with no backtracking are closed with no backtracking.
* `closes_of_chained`, `closedNB_of_chained`: a closed trail is closed with no backtracking.
* `rotate_injOn`, `rotate_ne_rotate_revWalk`, `card_orbit`: the `2 n` lists of a closed trail
  are different.
* `linkSet_rotate`, `linkSet_revWalk`, `linkSet_of_mem_orbit`: they have the set of links of
  the trail.

## From which hypotheses
None beyond those written: the members of `S` are closed trails of one length and no two of
them have the same set of links.

## The domain of the theorems
Every slice `M : Fin 3 → ℕ` (of sides not zero where `closedWalks` enters); the slice
`fun _ ↦ 2 * 2` in the numbers.
-/

set_option autoImplicit false

namespace Aperanton.ClosedTrailsOnTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulCTS (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-! ## Section 1. The step in the other direction -/

section Steps

variable {M : Fin 3 → ℕ}

theorem revStep_revStep (s : Step M) : revStep (revStep s) = s := by
  rcases s with ⟨e, b⟩
  cases b <;> rfl

theorem revStep_fst (s : Step M) : (revStep s).1 = s.1 := rfl

theorem revStep_ne (s : Step M) : revStep s ≠ s := by
  rcases s with ⟨e, b⟩
  intro h
  have h2 := congrArg Prod.snd h
  cases b <;> simp [revStep] at h2

theorem revStep_injective : Function.Injective (revStep : Step M → Step M) := fun a b h ↦ by
  have h2 := congrArg revStep h
  rwa [revStep_revStep, revStep_revStep] at h2

theorem stepSrc_revStep (s : Step M) : stepSrc (revStep s) = stepDst s := by
  rcases s with ⟨e, b⟩
  cases b <;> rfl

theorem stepDst_revStep (s : Step M) : stepDst (revStep s) = stepSrc s := by
  rcases s with ⟨e, b⟩
  cases b <;> rfl

/-- Two consecutive steps read backwards: the second in the other direction may be followed by
the first in the other direction. -/
theorem follows_revStep (a b : Step M) : Follows (revStep b) (revStep a) ↔ Follows a b := by
  unfold Follows
  rw [stepDst_revStep, stepSrc_revStep, revStep_revStep]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, fun e ↦ h2 e.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, fun e ↦ h2 e.symm⟩

end Steps

/-! ## Section 2. Rotations and the other direction of a closed walk with no backtracking -/

section Chains

variable {M : Fin 3 → ℕ}

theorem closes_iff_isChain (s0 : Step M) : ∀ (l : List (Step M)) (s : Step M),
    Closes s0 s l ↔ List.IsChain Follows (s :: (l ++ [s0]))
  | [], s => by
      rw [List.nil_append, List.isChain_pair]
      exact Iff.rfl
  | t :: l, s => by
      rw [List.cons_append, List.isChain_cons_cons, ← closes_iff_isChain s0 l t]
      exact Iff.rfl

theorem closedNB_cons_iff (s : Step M) (l : List (Step M)) :
    ClosedNB (s :: l) ↔ List.IsChain Follows (s :: (l ++ [s])) :=
  closes_iff_isChain s l s

/-- A list of steps is closed with no backtracking exactly when its cycle is a chain of the
relation of consecutive steps. -/
theorem closedNB_iff_chain : ∀ g : List (Step M),
    ClosedNB g ↔ Cycle.Chain Follows (g : Cycle (Step M))
  | [] => ⟨fun _ ↦ by rw [Cycle.coe_nil]; exact Cycle.Chain.nil _, fun _ ↦ trivial⟩
  | s :: l => by
      rw [Cycle.chain_coe_cons]
      exact closedNB_cons_iff s l

/-- A rotation of a closed walk with no backtracking is closed with no backtracking. -/
theorem closedNB_rotate (g : List (Step M)) (k : ℕ) : ClosedNB (g.rotate k) ↔ ClosedNB g := by
  have e : ((g.rotate k : List (Step M)) : Cycle (Step M)) = (g : Cycle (Step M)) :=
    Cycle.coe_eq_coe.mpr (List.IsRotated.forall g k)
  rw [closedNB_iff_chain, closedNB_iff_chain, e]

/-- The walk in the other direction: the steps in the reverse order, each in the other
direction. -/
def revWalk (g : List (Step M)) : List (Step M) := (g.map revStep).reverse

theorem length_revWalk (g : List (Step M)) : (revWalk g).length = g.length := by
  simp [revWalk]

theorem revWalk_cons (s : Step M) (l : List (Step M)) :
    revWalk (s :: l) = revWalk l ++ [revStep s] := by
  simp [revWalk]

/-- The walk in the other direction of a closed walk with no backtracking is closed with no
backtracking. -/
theorem closedNB_revWalk (g : List (Step M)) : ClosedNB (revWalk g) ↔ ClosedNB g := by
  cases g with
  | nil => exact Iff.rfl
  | cons s l =>
      have e1 : ((revWalk (s :: l) : List (Step M)) : Cycle (Step M)) =
          ((revStep s :: revWalk l : List (Step M)) : Cycle (Step M)) := by
        rw [revWalk_cons]
        exact (Cycle.coe_cons_eq_coe_append (revWalk l) (revStep s)).symm
      have e2 : revStep s :: (revWalk l ++ [revStep s]) =
          ((s :: (l ++ [s])).map revStep).reverse := by
        simp [revWalk]
      rw [closedNB_iff_chain, e1, Cycle.chain_coe_cons, e2, List.isChain_reverse,
        List.isChain_map, closedNB_cons_iff]
      constructor
      · intro h
        exact h.imp fun a b hab ↦ (follows_revStep a b).mp hab
      · intro h
        exact h.imp fun a b hab ↦ (follows_revStep a b).mpr hab

end Chains

/-! ## Section 3. A closed trail is closed with no backtracking -/

section Trails

variable {M : Fin 3 → ℕ}

theorem closes_of_chained (s0 : Step M) : ∀ (l : List (Step M)) (s : Step M),
    Chained (stepDst s) l (stepSrc s0) → ((s :: l).map Prod.fst).Nodup →
      (∀ t ∈ s :: l, s0 ≠ revStep t) → Closes s0 s l
  | [], s, h, _, h0 => ⟨h, h0 s (List.mem_cons.mpr (Or.inl rfl))⟩
  | t :: l, s, h, hnd, h0 => by
      obtain ⟨h1, h2⟩ := h
      have hnd' : s.1 ∉ (t :: l).map Prod.fst ∧ ((t :: l).map Prod.fst).Nodup := by
        simpa only [List.map_cons, List.nodup_cons] using hnd
      refine ⟨⟨h1.symm, ?_⟩, closes_of_chained s0 l t h2 hnd'.2 fun u hu ↦
        h0 u (List.mem_cons_of_mem _ hu)⟩
      intro e
      apply hnd'.1
      rw [List.map_cons, e]
      exact List.mem_cons.mpr (Or.inl rfl)

/-- **A closed trail is closed with no backtracking.** -/
theorem closedNB_of_chained {a : Site3D M} : ∀ {g : List (Step M)}, Chained a g a →
    (g.map Prod.fst).Nodup → ClosedNB g
  | [], _, _ => trivial
  | s :: l, h, hnd => by
      obtain ⟨rfl, h2⟩ := h
      refine closes_of_chained s l s h2 hnd fun t ht ↦ ?_
      intro e
      rcases List.mem_cons.mp ht with h1 | ht'
      · rw [h1] at e
        exact revStep_ne s e.symm
      · have hnd' : s.1 ∉ l.map Prod.fst ∧ (l.map Prod.fst).Nodup := by
          simpa only [List.map_cons, List.nodup_cons] using hnd
        apply hnd'.1
        rw [e]
        exact List.mem_map.mpr ⟨t, ht', rfl⟩

end Trails

/-! ## Section 4. The lists of a closed trail -/

section Orbit

variable {M : Fin 3 → ℕ}

/-- The set of the links of a walk. -/
def linkSet (g : List (Step M)) : Finset (Link3D M) := (g.map Prod.fst).toFinset

theorem linkSet_rotate (g : List (Step M)) (k : ℕ) : linkSet (g.rotate k) = linkSet g := by
  ext e
  simp only [linkSet, List.mem_toFinset, List.mem_map, List.mem_rotate]

theorem linkSet_revWalk (g : List (Step M)) : linkSet (revWalk g) = linkSet g := by
  ext e
  simp only [linkSet, revWalk, List.mem_toFinset, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨s, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨revStep u, ⟨u, hu, rfl⟩, rfl⟩

theorem nodup_revWalk {g : List (Step M)} (h : g.Nodup) : (revWalk g).Nodup :=
  List.nodup_reverse.mpr (h.map revStep_injective)

/-- The rotations of a list with no repeated member by fewer places than its length are
different. -/
theorem rotate_injOn {α : Type*} {l : List α} (hl : l.Nodup) :
    Set.InjOn (fun k ↦ l.rotate k) (Finset.range l.length : Set ℕ) := by
  intro i hi j hj h
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases hl.rotate_congr_iff.mp h with h1 | h1
  · rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
  · rw [h1] at hi
    exact absurd hi (Nat.not_lt_zero _)

/-- No rotation of a walk with different links is a rotation of the walk in the other
direction. -/
theorem rotate_ne_rotate_revWalk {g : List (Step M)} (hnd : (g.map Prod.fst).Nodup)
    (hg : g ≠ []) (i j : ℕ) : g.rotate i ≠ (revWalk g).rotate j := by
  intro h
  obtain ⟨s, l, rfl⟩ := List.exists_cons_of_ne_nil hg
  have h1 : s ∈ (s :: l).rotate i := List.mem_rotate.mpr (List.mem_cons.mpr (Or.inl rfl))
  rw [h, List.mem_rotate] at h1
  simp only [revWalk, List.mem_reverse, List.mem_map] at h1
  obtain ⟨u, hu, hus⟩ := h1
  have h2 : u = s :=
    List.inj_on_of_nodup_map hnd hu (List.mem_cons.mpr (Or.inl rfl)) (by rw [← hus]; rfl)
  rw [h2] at hus
  exact revStep_ne s hus

/-- The lists of a walk: its rotations and the rotations of the walk in the other
direction. -/
def orbit (g : List (Step M)) : Finset (List (Step M)) :=
  ((Finset.range g.length).image fun k ↦ g.rotate k) ∪
    ((Finset.range g.length).image fun k ↦ (revWalk g).rotate k)

/-- **A walk of `n` different links has `2 n` lists.** -/
theorem card_orbit {g : List (Step M)} (hnd : (g.map Prod.fst).Nodup) :
    (orbit g).card = 2 * g.length := by
  have hg : g.Nodup := List.Nodup.of_map _ hnd
  have h1 : ((Finset.range g.length).image fun k ↦ g.rotate k).card = g.length := by
    rw [Finset.card_image_of_injOn (rotate_injOn hg), Finset.card_range]
  have h2 : ((Finset.range g.length).image fun k ↦ (revWalk g).rotate k).card = g.length := by
    have h := rotate_injOn (nodup_revWalk hg)
    rw [length_revWalk] at h
    rw [Finset.card_image_of_injOn h, Finset.card_range]
  have hd : Disjoint ((Finset.range g.length).image fun k ↦ g.rotate k)
      ((Finset.range g.length).image fun k ↦ (revWalk g).rotate k) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, hij⟩ := Finset.mem_image.mp hx'
    have hne : g ≠ [] := by
      rintro rfl
      simp at hi
    exact rotate_ne_rotate_revWalk hnd hne i j hij.symm
  rw [orbit, Finset.card_union_of_disjoint hd, h1, h2]
  ring

theorem linkSet_of_mem_orbit {g x : List (Step M)} (hx : x ∈ orbit g) :
    linkSet x = linkSet g := by
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
    exact linkSet_rotate g k
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
    rw [linkSet_rotate, linkSet_revWalk]

end Orbit

/-! ## Section 5. The classes of closed trails of a length -/

section Count

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

theorem orbit_subset_closedWalks {n : ℕ} {g : List (Step M)} (hn : g.length = n)
    (hc : ClosedNB g) : orbit g ⊆ closedWalks M n := by
  intro x hx
  rw [mem_closedWalks]
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨by rw [List.length_rotate, hn], (closedNB_rotate g k).mpr hc⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨by rw [List.length_rotate, length_revWalk, hn],
      (closedNB_rotate _ k).mpr ((closedNB_revWalk g).mpr hc)⟩

/-- For a finite set of closed walks with no backtracking of the length `n`, each with
different links and no two with the same set of links, `2 n` times its number is at most the
number of the closed walks with no backtracking of the length `n`. -/
theorem two_mul_length_mul_card_le {n : ℕ} (S : Finset (List (Step M)))
    (hS : ∀ g ∈ S, g.length = n ∧ ClosedNB g ∧ (g.map Prod.fst).Nodup)
    (hd : ∀ g ∈ S, ∀ g' ∈ S, linkSet g = linkSet g' → g = g') :
    2 * n * S.card ≤ (closedWalks M n).card := by
  have hdis : (S : Set (List (Step M))).PairwiseDisjoint orbit := by
    intro g hg g' hg' hne
    change Disjoint (orbit g) (orbit g')
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hne (hd g (Finset.mem_coe.mp hg) g' (Finset.mem_coe.mp hg')
      ((linkSet_of_mem_orbit hx).symm.trans (linkSet_of_mem_orbit hx')))
  have hsub : S.biUnion orbit ⊆ closedWalks M n := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := Finset.mem_biUnion.mp hx
    exact orbit_subset_closedWalks (hS g hg).1 (hS g hg).2.1 hxg
  have h2 : ∑ g ∈ S, (orbit g).card = ∑ _g ∈ S, 2 * n :=
    Finset.sum_congr rfl fun g hg ↦ by rw [card_orbit (hS g hg).2.2, (hS g hg).1]
  have hcard : (S.biUnion orbit).card = 2 * n * S.card := by
    rw [Finset.card_biUnion hdis, h2, Finset.sum_const, smul_eq_mul]
    exact mul_comm _ _
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- **The classes of closed trails of a length.** For a finite set of closed trails of the
length `n` of which no two have the same set of links, `2 n` times its number is at most the
number of the closed walks with no backtracking of the length `n`. -/
theorem two_mul_length_mul_card_trails_le {n : ℕ} (S : Finset (List (Step M)))
    (hS : ∀ g ∈ S, g.length = n ∧ (∃ a, Chained a g a) ∧ (g.map Prod.fst).Nodup)
    (hd : ∀ g ∈ S, ∀ g' ∈ S,
      (g.map Prod.fst).toFinset = (g'.map Prod.fst).toFinset → g = g') :
    2 * n * S.card ≤ (closedWalks M n).card :=
  two_mul_length_mul_card_le S
    (fun g hg ↦ by
      obtain ⟨a, ha⟩ := (hS g hg).2.1
      exact ⟨(hS g hg).1, closedNB_of_chained ha (hS g hg).2.2, (hS g hg).2.2⟩)
    hd

theorem card_trails_le_div {n : ℕ} (hn : 0 < n) (S : Finset (List (Step M)))
    (hS : ∀ g ∈ S, g.length = n ∧ (∃ a, Chained a g a) ∧ (g.map Prod.fst).Nodup)
    (hd : ∀ g ∈ S, ∀ g' ∈ S,
      (g.map Prod.fst).toFinset = (g'.map Prod.fst).toFinset → g = g') :
    S.card ≤ (closedWalks M n).card / (2 * n) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr
    (le_of_eq_of_le (mul_comm _ _) (two_mul_length_mul_card_trails_le S hS hd))

end Count

/-! ## Section 6. The slice of side four -/

section SideFour

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- The closed trails of the length four with different sets of links on the slice of side four
number at most `240`. -/
theorem card_trails_four_le_240 (S : Finset (List (Step M4)))
    (hS : ∀ g ∈ S, g.length = 4 ∧ (∃ a, Chained a g a) ∧ (g.map Prod.fst).Nodup)
    (hd : ∀ g ∈ S, ∀ g' ∈ S,
      (g.map Prod.fst).toFinset = (g'.map Prod.fst).toFinset → g = g') :
    S.card ≤ 240 := by
  have h := two_mul_length_mul_card_trails_le S hS hd
  rw [card_closedWalks_four_values.2.1] at h
  omega

/-- Those of the length six number at most `2560`. -/
theorem card_trails_six_le_2560 (S : Finset (List (Step M4)))
    (hS : ∀ g ∈ S, g.length = 6 ∧ (∃ a, Chained a g a) ∧ (g.map Prod.fst).Nodup)
    (hd : ∀ g ∈ S, ∀ g' ∈ S,
      (g.map Prod.fst).toFinset = (g'.map Prod.fst).toFinset → g = g') :
    S.card ≤ 2560 := by
  have h := two_mul_length_mul_card_trails_le S hS hd
  rw [card_closedWalks_four_values.2.2.1] at h
  omega

/-- Those of the length eight number at most `47640`. -/
theorem card_trails_eight_le_47640 (S : Finset (List (Step M4)))
    (hS : ∀ g ∈ S, g.length = 8 ∧ (∃ a, Chained a g a) ∧ (g.map Prod.fst).Nodup)
    (hd : ∀ g ∈ S, ∀ g' ∈ S,
      (g.map Prod.fst).toFinset = (g'.map Prod.fst).toFinset → g = g') :
    S.card ≤ 47640 := by
  have h := two_mul_length_mul_card_trails_le S hS hd
  rw [card_closedWalks_four_values.2.2.2.1] at h
  omega

/-- At every length `m + 1`: `2 (m + 1)` times the number of the closed trails with different
sets of links is at most `64 · 6 · 5 ^ m`. -/
theorem card_trails_four_succ_le (m : ℕ) (S : Finset (List (Step M4)))
    (hS : ∀ g ∈ S, g.length = m + 1 ∧ (∃ a, Chained a g a) ∧ (g.map Prod.fst).Nodup)
    (hd : ∀ g ∈ S, ∀ g' ∈ S,
      (g.map Prod.fst).toFinset = (g'.map Prod.fst).toFinset → g = g') :
    2 * (m + 1) * S.card ≤ 64 * (6 * 5 ^ m) := by
  have h := two_mul_length_mul_card_trails_le S hS hd
  have h2 := card_closedWalks_succ_le (M := M4) m
  rw [card_site_four] at h2
  exact h.trans h2

end SideFour

end

end Aperanton.ClosedTrailsOnTheSlice4D
