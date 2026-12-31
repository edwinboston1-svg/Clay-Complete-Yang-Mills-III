/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
import Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D

/-!
# The rough places of all levels are counted by the new ones when small clusters are bypassed

Namespace
`Aperanton.RoughPlacesOfAllLevelsAreCountedByTheNewOnesWhenSmallClustersAreBypassed4D`.

## What it binds

`fineBlock4D`, the block of a site of a doubled box, and `siteInfDist`, the largest coordinate
distance on a torus; `siteInfDist_fineBlock4D_le_half_add_one` (root 953): the distance of two
blocks is at most half of the distance of the sites, up to one half; `card_ball_siteInfDist_le`
(root 2019): at most `(2 r + 1)⁴` sites lie within `r` of a site.

## What it holds

A chain of block steps has marked places on every level, for instance the plaquettes whose deficit
is above a threshold. A step carries a marked place on to the next coarser level near its block.

1. A LADDER OF LEVELS: `PlaceLadder`, places with a distance on every level and a map to the next
   coarser level that halves distances; `PlaceLadder.up`; after `i` steps a distance is divided by
   `2 ^ i` up to one (`PlaceLadder.two_pow_mul_dist_up_le`, `PlaceLadder.dist_up_le_one`,
   `PlaceLadder.two_pow_lt_dist`).
2. PLACES THAT ARE CARRIED ON, NEVER ALONE, AND NEW PLACES: `PlaceLadder.CarriedOn`,
   `PlaceLadder.newTrace` (with `PlaceLadder.mem_newTrace_succ`, `PlaceLadder.next_mem_newTrace`,
   `PlaceLadder.card_newTrace_le`); behind a place that is carried on stands a new place of the
   levels between or a place of the level `m` that was carried on (`PlaceLadder.exists_origin`).
3. EVERY SURVIVOR HAS TWO PLACES BEHIND IT: `PlaceLadder.Apart`, `PlaceLadder.apartCount`
   (`PlaceLadder.card_le_apartCount`, `PlaceLadder.exists_apart_card_eq`, `card_le_of_relation`):
   the largest number of places at mutual distances of at least `D`. A place that is still carried
   on after `i` steps, `2 ^ i ≥ s₂`, has itself and its companion behind it, two places far apart
   that have come together; so that number is halved in `i` steps, up to the new places
   (`PlaceLadder.two_mul_card_le_of_old`, `PlaceLadder.two_mul_apartCount_le`), and it is bounded
   by all places of an earlier level and the new ones (`PlaceLadder.apartCount_le`). All places are
   at most a number times those far apart (`PlaceLadder.card_le_mul_apartCount`).
4. THE SUM OVER ALL LEVELS: `sum_le_of_halving`, `PlaceLadder.sum_card_carried_le`.
5. CLUSTERS, WITHOUT A HYPOTHESIS ON THE MARKS: marks at a distance of at most `ℓ` are joined
   (`PlaceLadder.Joined`, `PlaceLadder.joined_symm`, `PlaceLadder.mem_of_joined`); the clusters
   with two places at a distance of at least `2 s₁` are wide (`PlaceLadder.wide`,
   `PlaceLadder.mem_wide`), the others are bypassed; a place of a wide cluster has a companion there
   at a distance between `s₁` and `s₁ + ℓ` (`PlaceLadder.exists_first_far`,
   `PlaceLadder.exists_company_of_mem_wide`). A mark is new if no place of a wide cluster of the
   finer level has its image within `R` of it (`PlaceLadder.fresh`, `PlaceLadder.mem_fresh_succ`,
   `PlaceLadder.carriedOn_wide`). Then, for ALL sets `M j` of marks
   (`PlaceLadder.sum_card_marks_le`):

       Σ_(j < N) |M j| ≤ (1 + 6 k B²) Σ_(j < N) |new places of the level j| ,

   `4 R + 7 ≤ s₁`, `s₁ + ℓ ≤ 2 ^ k`, `B` a bound of the number of places at a distance below `s₁`
   from a place: the number in front does not read the number `N` of the levels.
6. THE BOXES OF A CHAIN OF BLOCK STEPS: `boxLadder`, `sum_card_marks_box_le`: the same for sets of
   sites of boxes with doubled sides, with `B = (2 s₁)⁴`.
7. THE CONTROL: `pointLadder`, `marks_alone_are_not_counted`: without the bypass one place that
   reproduces itself is a place of every level with no new one after the first.

## From which hypotheses

The three inequalities between the numbers `R`, `ℓ`, `s₁`, `k`, `B`. No field, no measure and no
weight enters; the sets of marks are any finite sets.

## The names that this module holds

`PlaceLadder`; `PlaceLadder.up`; `PlaceLadder.two_pow_mul_dist_up_le`;
`PlaceLadder.dist_up_le_one`; `PlaceLadder.two_pow_lt_dist`; `PlaceLadder.CarriedOn`;
`PlaceLadder.newTrace`; `PlaceLadder.mem_newTrace_succ`; `PlaceLadder.next_mem_newTrace`;
`PlaceLadder.card_newTrace_le`; `PlaceLadder.exists_origin`; `PlaceLadder.Apart`;
`PlaceLadder.apartCount`; `PlaceLadder.card_le_apartCount`; `PlaceLadder.exists_apart_card_eq`;
`card_le_of_relation`; `PlaceLadder.two_mul_card_le_of_old`; `PlaceLadder.two_mul_apartCount_le`;
`PlaceLadder.apartCount_le`; `PlaceLadder.card_le_mul_apartCount`; `sum_le_of_halving`;
`PlaceLadder.sum_card_carried_le`; `PlaceLadder.Joined`; `PlaceLadder.joined_symm`;
`PlaceLadder.mem_of_joined`; `PlaceLadder.wide`; `PlaceLadder.mem_wide`;
`PlaceLadder.exists_first_far`; `PlaceLadder.exists_company_of_mem_wide`; `PlaceLadder.fresh`;
`PlaceLadder.mem_fresh_succ`; `PlaceLadder.carriedOn_wide`; `PlaceLadder.sum_card_marks_le`;
`boxLadder`; `sum_card_marks_box_le`; `pointLadder`; `marks_alone_are_not_counted`.

## The domain of the statement

Every ladder of levels with a distance that the map to the next level halves; every chain of boxes
of four dimensions with doubled sides and every number of levels.

## The proof

A place `q` that is carried on at the level `m + i` and has no new place behind it has a place `p`
of the level `m` whose image lies within `2 R + 1` of it, because the errors `R` of the steps are
halved in every later step. `p` was carried on, so it has a companion `p'` with
`s₁ ≤ dist p p' ≤ s₂`, whose image is a neighbour of the image of `p` as soon as `2 ^ i ≥ s₂`. For
places `q` at mutual distances of at least `D ≥ 4 R + 7` the images of the pairs stay apart, so the
pairs do, and all `2 |S|` places are far apart at the level `m`. The rest is a geometric sum.

## The constants at the values the hypotheses force

A step of range `3` that reads a coarse plaquette has `R = 5` for its trace, so `s₁ ≥ 27`; with `ℓ =
4 s₁` one has `k = 8` and `B = 54⁴`, so the number in front is about `3.5 · 10¹⁵`. AGAINST THE
QUANTITY IT IS DIVIDED BY: it is a number, and it is used against a sharpness: with a loss of
`C log κ` for each marked place and an energy of at least `c κ` for each new one all losses of all
levels are paid as soon as `κ / log κ` is above a multiple of it.

## The controls

No marks: both sides are zero. One mark at the finest level: its cluster is bypassed, the sum is
one. Two marks at a distance `ℓ ≥ 2 s₁`: they are carried on to the next level without a new one, so
the number in front is above one: the forged claim, with the number one, is false there.
`marks_alone_are_not_counted`: with every cluster carried on no number serves.

## The row

The searches of 2026-12-27 over the library, by sums over a range of levels of the cardinals of sets
and by the names of the modules, find no statement on the places of all levels together. The bounds
on rough places in the library are for one level at a time: `RoughCellSetJointBound4D` (root 861),
roots 2761 and 2893; root 2860 is on one step.

## The field it works towards

The cleaning bound of the weight of a level with numbers free of the level (`CleanedWeightLe`, root
2860), which the one-step theorem reads as the frequency of rough fields in a fibre, for the second
premise of the end theorem of SU(2) (root 2769). A loss of `C log κ` for each rough place of each
level is then paid by the energy of the new places once and does not add up over the levels
(`AUDIT_ONE_STEP_1226.md`, section 7, 1 (c) and (g)). The block step that bypasses small clusters
is described in the last section of `ANSWERS_AND_ROUTE.md`.
-/

set_option autoImplicit false

namespace Aperanton.RoughPlacesOfAllLevelsAreCountedByTheNewOnesWhenSmallClustersAreBypassed4D

open Aperanton.LatticeGaugeModel4D (Site4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_self siteInfDist_symm
  siteInfDist_triangle)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
  (card_ball_siteInfDist_le)

noncomputable section

/-! ## Section 1. A ladder of levels -/

/-- Places on levels, the level `0` the finest: a distance on every level and a map to the next
    coarser level that halves the distances up to one half. -/
structure PlaceLadder (X : ℕ → Type*) where
  dist : (j : ℕ) → X j → X j → ℕ
  self : ∀ (j : ℕ) (p : X j), dist j p p = 0
  symm : ∀ (j : ℕ) (p q : X j), dist j p q = dist j q p
  tri : ∀ (j : ℕ) (p q r : X j), dist j p r ≤ dist j p q + dist j q r
  next : (j : ℕ) → X j → X (j + 1)
  half : ∀ (j : ℕ) (p q : X j), 2 * dist (j + 1) (next j p) (next j q) ≤ dist j p q + 1

variable {X : ℕ → Type*} (L : PlaceLadder X)

/-- The place of the level `m + i` above a place of the level `m`. -/
def PlaceLadder.up (m : ℕ) : (i : ℕ) → X m → X (m + i)
  | 0, p => p
  | i + 1, p => L.next (m + i) (up m i p)

/-- After `i` steps a distance is divided by `2 ^ i`, up to one. -/
theorem PlaceLadder.two_pow_mul_dist_up_le (m i : ℕ) (p q : X m) :
    2 ^ i * L.dist (m + i) (L.up m i p) (L.up m i q) + 1 ≤ L.dist m p q + 2 ^ i := by
  induction i with
  | zero =>
    change 2 ^ 0 * L.dist m p q + 1 ≤ L.dist m p q + 2 ^ 0
    rw [pow_zero, one_mul]
  | succ i ih =>
    have h := L.half (m + i) (L.up m i p) (L.up m i q)
    have h2 := Nat.mul_le_mul_left (2 ^ i) h
    change 2 ^ (i + 1) * L.dist (m + i + 1) (L.next (m + i) (L.up m i p))
      (L.next (m + i) (L.up m i q)) + 1 ≤ L.dist m p q + 2 ^ (i + 1)
    calc 2 ^ (i + 1) * L.dist (m + i + 1) (L.next (m + i) (L.up m i p))
          (L.next (m + i) (L.up m i q)) + 1
        = 2 ^ i * (2 * L.dist (m + i + 1) (L.next (m + i) (L.up m i p))
            (L.next (m + i) (L.up m i q))) + 1 := by
          rw [pow_succ, mul_assoc]
      _ ≤ 2 ^ i * (L.dist (m + i) (L.up m i p) (L.up m i q) + 1) + 1 := Nat.add_le_add_right h2 1
      _ = 2 ^ i * L.dist (m + i) (L.up m i p) (L.up m i q) + 1 + 2 ^ i := by ring
      _ ≤ L.dist m p q + 2 ^ i + 2 ^ i := Nat.add_le_add_right ih _
      _ = L.dist m p q + 2 ^ (i + 1) := by ring

/-- Places at a distance of at most `2 ^ i` are neighbours or equal after `i` steps. -/
theorem PlaceLadder.dist_up_le_one {m i : ℕ} {p q : X m} (h : L.dist m p q ≤ 2 ^ i) :
    L.dist (m + i) (L.up m i p) (L.up m i q) ≤ 1 := by
  have h1 := L.two_pow_mul_dist_up_le m i p q
  by_contra hc
  have h2 : 2 ≤ L.dist (m + i) (L.up m i p) (L.up m i q) := by omega
  have h3 := Nat.mul_le_mul_left (2 ^ i) h2
  omega

/-- Places whose images after `i` steps have a distance of at least two are farther apart than
    `2 ^ i`. -/
theorem PlaceLadder.two_pow_lt_dist {m i : ℕ} {p q : X m}
    (h : 2 ≤ L.dist (m + i) (L.up m i p) (L.up m i q)) : 2 ^ i < L.dist m p q := by
  have h1 := L.two_pow_mul_dist_up_le m i p q
  have h2 := Nat.mul_le_mul_left (2 ^ i) h
  omega

/-! ## Section 2. Places that are carried on, never alone, and new places -/

/-- THE PLACES THAT ARE CARRIED ON.  `A j` are the places of the level `j` that the next step
    carries on, `F j` new places of the level `j`.  A place of `A (j + 1)` is new or lies within `R`
    of the image of a place of `A j`; and no place is carried on alone: it has a companion in `A j`
    at a distance between `s₁` and `s₂`. -/
structure PlaceLadder.CarriedOn (A F : (j : ℕ) → Finset (X j)) (R s₁ s₂ : ℕ) : Prop where
  origin : ∀ (j : ℕ), ∀ q ∈ A (j + 1),
    q ∈ F (j + 1) ∨ ∃ p ∈ A j, L.dist (j + 1) q (L.next j p) ≤ R
  company : ∀ (j : ℕ), ∀ p ∈ A j, ∃ p' ∈ A j, s₁ ≤ L.dist j p p' ∧ L.dist j p p' ≤ s₂

/-- The images at the level `m + i` of the new places of the levels `m + 1` to `m + i`. -/
def PlaceLadder.newTrace [∀ j, DecidableEq (X j)] (F : (j : ℕ) → Finset (X j)) (m : ℕ) :
    (i : ℕ) → Finset (X (m + i))
  | 0 => ∅
  | i + 1 => (newTrace F m i).image (L.next (m + i)) ∪ F (m + i + 1)

theorem PlaceLadder.mem_newTrace_succ [∀ j, DecidableEq (X j)] {F : (j : ℕ) → Finset (X j)}
    {m i : ℕ} {q : X (m + i + 1)} (h : q ∈ F (m + i + 1)) : q ∈ L.newTrace F m (i + 1) := by
  change q ∈ (L.newTrace F m i).image (L.next (m + i)) ∪ F (m + i + 1)
  exact Finset.mem_union_right _ h

theorem PlaceLadder.next_mem_newTrace [∀ j, DecidableEq (X j)] {F : (j : ℕ) → Finset (X j)}
    {m i : ℕ} {g : X (m + i)} (h : g ∈ L.newTrace F m i) :
    L.next (m + i) g ∈ L.newTrace F m (i + 1) := by
  change L.next (m + i) g ∈ (L.newTrace F m i).image (L.next (m + i)) ∪ F (m + i + 1)
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem PlaceLadder.card_newTrace_le [∀ j, DecidableEq (X j)] (F : (j : ℕ) → Finset (X j))
    (m i : ℕ) :
    (L.newTrace F m i).card ≤ ∑ l ∈ Finset.range i, (F (m + l + 1)).card := by
  induction i with
  | zero =>
    change (∅ : Finset (X m)).card ≤ _
    rw [Finset.card_empty]
    exact Nat.zero_le _
  | succ i ih =>
    rw [Finset.sum_range_succ]
    change ((L.newTrace F m i).image (L.next (m + i)) ∪ F (m + i + 1)).card ≤ _
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans ih) _)

/-- WHAT STANDS BEHIND A PLACE: a place that is carried on at the level `m + i` lies within
    `2 R + 1` of the image of a new place of the levels between, or of a place that was carried on
    at the level `m`. -/
theorem PlaceLadder.exists_origin [∀ j, DecidableEq (X j)] {A F : (j : ℕ) → Finset (X j)}
    {R s₁ s₂ : ℕ} (h : L.CarriedOn A F R s₁ s₂) (m i : ℕ) : ∀ q ∈ A (m + i),
      (∃ g ∈ L.newTrace F m i, L.dist (m + i) q g ≤ 2 * R + 1) ∨
        ∃ p ∈ A m, L.dist (m + i) q (L.up m i p) ≤ 2 * R + 1 := by
  induction i with
  | zero =>
    intro q hq
    refine Or.inr ⟨q, hq, ?_⟩
    change L.dist m q q ≤ 2 * R + 1
    rw [L.self]
    exact Nat.zero_le _
  | succ i ih =>
    intro q hq
    rcases h.origin (m + i) q hq with hF | ⟨p, hp, hd⟩
    · refine Or.inl ⟨q, L.mem_newTrace_succ hF, ?_⟩
      change L.dist (m + i + 1) q q ≤ 2 * R + 1
      rw [L.self]
      exact Nat.zero_le _
    · rcases ih p hp with ⟨g, hg, hg2⟩ | ⟨p₀, hp₀, hg2⟩
      · refine Or.inl ⟨L.next (m + i) g, L.next_mem_newTrace hg, ?_⟩
        have h1 := L.half (m + i) p g
        have h2 := L.tri (m + i + 1) q (L.next (m + i) p) (L.next (m + i) g)
        change L.dist (m + i + 1) q (L.next (m + i) g) ≤ 2 * R + 1
        omega
      · refine Or.inr ⟨p₀, hp₀, ?_⟩
        have h1 := L.half (m + i) p (L.up m i p₀)
        have h2 := L.tri (m + i + 1) q (L.next (m + i) p) (L.next (m + i) (L.up m i p₀))
        change L.dist (m + i + 1) q (L.next (m + i) (L.up m i p₀)) ≤ 2 * R + 1
        omega

/-! ## Section 3. Places far apart, and the two ancestors of a survivor -/

/-- A set of places at mutual distances of at least `D`. -/
def PlaceLadder.Apart (D j : ℕ) (S : Finset (X j)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → D ≤ L.dist j p q

/-- The largest number of places of `A` at mutual distances of at least `D`. -/
def PlaceLadder.apartCount (D j : ℕ) (A : Finset (X j)) : ℕ := by
  classical exact (A.powerset.filter fun S ↦ L.Apart D j S).sup Finset.card

theorem PlaceLadder.card_le_apartCount {D j : ℕ} {A S : Finset (X j)} (hS : S ⊆ A)
    (h : L.Apart D j S) :
    S.card ≤ L.apartCount D j A := by
  classical
  unfold apartCount
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, h⟩)

theorem PlaceLadder.exists_apart_card_eq (D j : ℕ) (A : Finset (X j)) :
    ∃ S ⊆ A, L.Apart D j S ∧ S.card = L.apartCount D j A := by
  classical
  have h0 : (A.powerset.filter fun S ↦ L.Apart D j S).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset A,
      fun p hp ↦ absurd hp (Finset.notMem_empty p)⟩⟩
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup _ h0 Finset.card
  refine ⟨S, Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2, ?_⟩
  unfold apartCount
  exact h.symm

/-- A relation that gives every member of `S` a partner in `T`, no partner to two of them. -/
theorem card_le_of_relation {α β : Type*} {S : Finset α} {T : Finset β} (r : α → β → Prop)
    (h : ∀ q ∈ S, ∃ g ∈ T, r q g)
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, ∀ g ∈ T, r q g → r q' g → q = q') : S.card ≤ T.card := by
  choose f hf hr using h
  calc S.card = S.attach.card := Finset.card_attach.symm
    _ ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun q ↦ f q.1 q.2) (fun q _ ↦ hf q.1 q.2) ?_
      intro q _ q' _ e
      have e' : f q.1 q.2 = f q'.1 q'.2 := e
      refine Subtype.ext (hinj q.1 q.2 q'.1 q'.2 _ (hf q.1 q.2) (hr q.1 q.2) ?_)
      rw [e']
      exact hr q'.1 q'.2

/-- EVERY SURVIVOR HAS TWO PLACES BEHIND IT, itself and its companion of the level `m`; for
    survivors far apart these are all far apart. -/
theorem PlaceLadder.two_mul_card_le_of_old {A F : (j : ℕ) → Finset (X j)} {R s₁ s₂ D m i : ℕ}
    (h : L.CarriedOn A F R s₁ s₂) (hD : 4 * R + 7 ≤ D) (hs : D ≤ s₁) (hi : s₂ ≤ 2 ^ i)
    {S : Finset (X (m + i))} (hA : L.Apart D (m + i) S)
    (hold : ∀ q ∈ S, ∃ p ∈ A m, L.dist (m + i) q (L.up m i p) ≤ 2 * R + 1) :
    2 * S.card ≤ L.apartCount D m (A m) := by
  classical
  choose P hP hPd using hold
  choose P' hP' hP₁ hP₂ using fun (q : X (m + i)) (hq : q ∈ S) ↦ h.company m (P q hq) (hP q hq)
  obtain ⟨f, hf⟩ : ∃ f : S × Bool → X m, f = fun a ↦
      bif a.2 then P' a.1.1 a.1.2 else P a.1.1 a.1.2 := ⟨_, rfl⟩
  have hf0 : ∀ a : S, f (a, false) = P a.1 a.2 := fun a ↦ congrFun hf (a, false)
  have hf1 : ∀ a : S, f (a, true) = P' a.1 a.2 := fun a ↦ congrFun hf (a, true)
  have hmem : ∀ a, f a ∈ A m := by
    rintro ⟨a, u⟩
    cases u
    · rw [hf0]
      exact hP a.1 a.2
    · rw [hf1]
      exact hP' a.1 a.2
  have hnear : ∀ (a : S) (u : Bool), L.dist (m + i) a.1 (L.up m i (f (a, u))) ≤ 2 * R + 2 := by
    intro a u
    have h1 := hPd a.1 a.2
    cases u
    · rw [hf0]
      omega
    · rw [hf1]
      have h2 := L.dist_up_le_one (i := i) ((hP₂ a.1 a.2).trans hi)
      have h3 := L.tri (m + i) a.1 (L.up m i (P a.1 a.2)) (L.up m i (P' a.1 a.2))
      omega
  have hkey : ∀ (a : S) (u : Bool) (b : S) (v : Bool), (a, u) ≠ (b, v) →
      D ≤ L.dist m (f (a, u)) (f (b, v)) := by
    intro a u b v hab
    by_cases hq : a = b
    · subst hq
      have h1 := hP₁ a.1 a.2
      cases u <;> cases v
      · exact absurd rfl hab
      · rw [hf0, hf1]
        exact hs.trans h1
      · rw [hf0, hf1, L.symm]
        exact hs.trans h1
      · exact absurd rfl hab
    · have hq' : a.1 ≠ b.1 := fun e ↦ hq (Subtype.ext e)
      have h1 := hA a.1 a.2 b.1 b.2 hq'
      have h2 := hnear a u
      have h3 := hnear b v
      have h4 := L.tri (m + i) a.1 (L.up m i (f (a, u))) b.1
      have h5 := L.tri (m + i) (L.up m i (f (a, u))) (L.up m i (f (b, v))) b.1
      rw [L.symm (m + i) (L.up m i (f (b, v))) b.1] at h5
      have h6 : 2 ≤ L.dist (m + i) (L.up m i (f (a, u))) (L.up m i (f (b, v))) := by omega
      have h7 := L.two_pow_lt_dist h6
      have h8 := (hs.trans (hP₁ a.1 a.2)).trans ((hP₂ a.1 a.2).trans hi)
      omega
  have hinj : Function.Injective f := by
    rintro ⟨a, u⟩ ⟨b, v⟩ e
    by_contra hne
    have h1 := hkey a u b v hne
    rw [e, L.self] at h1
    omega
  have hcard : (Finset.univ.image f).card = 2 * S.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_bool, mul_comm]
  rw [← hcard]
  refine L.card_le_apartCount (fun x hx ↦ ?_) ?_
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact hmem a
  · intro x hx y hy hxy
    obtain ⟨⟨a, u⟩, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨b, v⟩, -, rfl⟩ := Finset.mem_image.mp hy
    exact hkey a u b v fun e ↦ hxy (by rw [e])

/-- THE NUMBER OF PLACES FAR APART IS HALVED in `i` steps, `2 ^ i ≥ s₂`, up to the new places. -/
theorem PlaceLadder.two_mul_apartCount_le {A F : (j : ℕ) → Finset (X j)} {R s₁ s₂ D i : ℕ}
    (h : L.CarriedOn A F R s₁ s₂) (hD : 4 * R + 7 ≤ D) (hs : D ≤ s₁)
    (hi : s₂ ≤ 2 ^ i) (m : ℕ) :
    2 * L.apartCount D (m + i) (A (m + i)) ≤
      L.apartCount D m (A m) + 2 * ∑ l ∈ Finset.range i, (F (m + l + 1)).card := by
  classical
  obtain ⟨S, hS, hA, hc⟩ := L.exists_apart_card_eq D (m + i) (A (m + i))
  rw [← hc]
  have h0 : (S.filter fun q ↦ ∃ g ∈ L.newTrace F m i, L.dist (m + i) q g ≤ 2 * R + 1).card ≤
      (L.newTrace F m i).card := by
    refine card_le_of_relation (fun q g ↦ L.dist (m + i) q g ≤ 2 * R + 1)
      (fun q hq ↦ (Finset.mem_filter.mp hq).2) ?_
    intro q hq q' hq' g _ h2 h3
    change L.dist (m + i) q g ≤ 2 * R + 1 at h2
    change L.dist (m + i) q' g ≤ 2 * R + 1 at h3
    by_contra hne
    have h4 := hA q (Finset.mem_filter.mp hq).1 q' (Finset.mem_filter.mp hq').1 hne
    have h5 := L.tri (m + i) q g q'
    rw [L.symm (m + i) g q'] at h5
    omega
  have h1 := h0.trans (L.card_newTrace_le F m i)
  have h2 : 2 * (S.filter fun q ↦
      ¬ ∃ g ∈ L.newTrace F m i, L.dist (m + i) q g ≤ 2 * R + 1).card ≤
      L.apartCount D m (A m) := by
    refine L.two_mul_card_le_of_old h hD hs hi (fun p hp q hq hpq ↦
      hA p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq) fun q hq ↦ ?_
    exact (L.exists_origin h m i q (hS (Finset.mem_filter.mp hq).1)).resolve_left
      (Finset.mem_filter.mp hq).2
  have h3 := Finset.card_filter_add_card_filter_not (s := S) fun q ↦
    ∃ g ∈ L.newTrace F m i, L.dist (m + i) q g ≤ 2 * R + 1
  omega

/-- The places far apart of a level `j = m + i` against all places of the level `m` and the new
    ones. -/
theorem PlaceLadder.apartCount_le {A F : (j : ℕ) → Finset (X j)}
    {R s₁ s₂ D m i j : ℕ}
    (h : L.CarriedOn A F R s₁ s₂) (hD : 4 * R + 7 ≤ D) (hj : m + i = j) :
    L.apartCount D j (A j) ≤
      (A m).card + ∑ l ∈ Finset.range i, (F (m + l + 1)).card := by
  classical
  subst hj
  obtain ⟨S, hS, hA, hc⟩ := L.exists_apart_card_eq D (m + i) (A (m + i))
  rw [← hc]
  refine le_trans (card_le_of_relation (T := (A m).image (L.up m i) ∪ L.newTrace F m i)
    (fun q g ↦ L.dist (m + i) q g ≤ 2 * R + 1) (fun q hq ↦ ?_) ?_)
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le (L.card_newTrace_le F m i)))
  · rcases L.exists_origin h m i q (hS hq) with ⟨g, hg, hd⟩ | ⟨p, hp, hd⟩
    · exact ⟨g, Finset.mem_union_right _ hg, hd⟩
    · exact ⟨L.up m i p, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), hd⟩
  · intro q hq q' hq' g _ h2 h3
    change L.dist (m + i) q g ≤ 2 * R + 1 at h2
    change L.dist (m + i) q' g ≤ 2 * R + 1 at h3
    by_contra hne
    have h4 := hA q hq q' hq' hne
    have h5 := L.tri (m + i) q g q'
    rw [L.symm (m + i) g q'] at h5
    omega

/-- All places of a level against those far apart. -/
theorem PlaceLadder.card_le_mul_apartCount {D B j : ℕ} (hD : 0 < D) (A : Finset (X j))
    (hB : ∀ p : X j, (A.filter fun q ↦ L.dist j p q < D).card ≤ B) :
    A.card ≤ B * L.apartCount D j A := by
  classical
  obtain ⟨S, hS, hA, hc⟩ := L.exists_apart_card_eq D j A
  have hcov : ∀ q ∈ A, ∃ p ∈ S, L.dist j p q < D := fun q hq ↦ by
    by_contra hne
    have hne' : ∀ p ∈ S, D ≤ L.dist j p q := fun p hp ↦
      Nat.le_of_not_lt fun hlt ↦ hne ⟨p, hp, hlt⟩
    by_cases hqS : q ∈ S
    · have h1 := hne' q hqS
      rw [L.self] at h1
      omega
    · have h1 : L.Apart D j (insert q S) := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hx' | hx'
        · rcases Finset.mem_insert.mp hy with hy' | hy'
          · exact absurd (hx'.trans hy'.symm) hxy
          · rw [hx', L.symm]
            exact hne' y hy'
        · rcases Finset.mem_insert.mp hy with hy' | hy'
          · rw [hy']
            exact hne' x hx'
          · exact hA x hx' y hy' hxy
      have h2 := L.card_le_apartCount (Finset.insert_subset hq hS) h1
      rw [Finset.card_insert_of_notMem hqS, hc] at h2
      omega
  calc A.card ≤ (S.biUnion fun p ↦ A.filter fun q ↦ L.dist j p q < D).card :=
        Finset.card_le_card fun q hq ↦ by
          obtain ⟨p, hp, hd⟩ := hcov q hq
          exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hq, hd⟩⟩
    _ ≤ S.card * B := Finset.card_biUnion_le_card_mul S _ B fun p _ ↦ hB p
    _ = B * L.apartCount D j A := by rw [hc, mul_comm]

/-! ## Section 4. The sum over all levels -/

/-- A sequence that is halved every `k` steps, up to a source, has a sum of the order of its
    sources, whatever its length. -/
theorem sum_le_of_halving {n φ : ℕ → ℕ} {a k : ℕ}
    (h1 : ∀ m, 2 * n (m + k) ≤ n m + 2 * ∑ l ∈ Finset.range k, φ (m + l + 1))
    (h2 : ∀ i, n i ≤ a + ∑ l ∈ Finset.range i, φ (l + 1)) (N : ℕ) :
    ∑ j ∈ Finset.range N, n j ≤ 2 * k * a + 4 * k * ∑ j ∈ Finset.range N, φ j := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = ∑ j ∈ Finset.range N, φ j := ⟨_, rfl⟩
  have hshift : ∀ c t : ℕ, c + t ≤ N → ∑ m ∈ Finset.range t, φ (m + c) ≤ Φ := fun c t hct ↦ by
    rw [hΦ]
    calc ∑ m ∈ Finset.range t, φ (m + c)
        = ∑ m ∈ Finset.range t, φ (c + m) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
      _ ≤ ∑ m ∈ Finset.range c, φ m + ∑ m ∈ Finset.range t, φ (c + m) := Nat.le_add_left _ _
      _ = ∑ m ∈ Finset.range (c + t), φ m := (Finset.sum_range_add φ c t).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono hct)
  have hlow : ∀ t : ℕ, t ≤ k → t ≤ N → ∑ j ∈ Finset.range t, n j ≤ k * a + k * Φ := by
    intro t htk htN
    calc ∑ j ∈ Finset.range t, n j ≤ ∑ _j ∈ Finset.range t, (a + Φ) :=
          Finset.sum_le_sum fun j hj ↦ (h2 j).trans (Nat.add_le_add_left
            (hshift 1 j (by have := Finset.mem_range.mp hj; omega)) a)
      _ = t * (a + Φ) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ k * (a + Φ) := Nat.mul_le_mul_right _ htk
      _ = k * a + k * Φ := by ring
  rw [← hΦ]
  have e2 : 2 * k * a + 4 * k * Φ = 2 * (k * a) + 4 * (k * Φ) := by ring
  rw [e2]
  rcases le_total N k with hNk | hkN
  · have h3 := hlow N hNk le_rfl
    omega
  · obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le hkN
    have hhigh : ∑ m ∈ Finset.range T, 2 * n (m + k) ≤
        ∑ m ∈ Finset.range T, n m + 2 * (k * Φ) := by
      calc ∑ m ∈ Finset.range T, 2 * n (m + k)
          ≤ ∑ m ∈ Finset.range T, (n m + 2 * ∑ l ∈ Finset.range k, φ (m + l + 1)) :=
            Finset.sum_le_sum fun m _ ↦ h1 m
        _ = ∑ m ∈ Finset.range T, n m +
              2 * ∑ l ∈ Finset.range k, ∑ m ∈ Finset.range T, φ (m + l + 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        _ ≤ _ := by
            refine Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _
            calc ∑ l ∈ Finset.range k, ∑ m ∈ Finset.range T, φ (m + l + 1)
                ≤ ∑ _l ∈ Finset.range k, Φ := Finset.sum_le_sum fun l hl ↦
                  hshift (l + 1) T (by have := Finset.mem_range.mp hl; omega)
              _ = k * Φ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsplit : ∑ j ∈ Finset.range (k + T), n j =
        ∑ j ∈ Finset.range k, n j + ∑ m ∈ Finset.range T, n (m + k) := by
      have e3 : ∑ m ∈ Finset.range T, n (k + m) = ∑ m ∈ Finset.range T, n (m + k) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
      rw [Finset.sum_range_add, e3]
    have hmono : ∑ m ∈ Finset.range T, n m ≤ ∑ j ∈ Finset.range (k + T), n j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left T k))
    have h3 : ∑ m ∈ Finset.range T, 2 * n (m + k) = 2 * ∑ m ∈ Finset.range T, n (m + k) :=
      (Finset.mul_sum _ _ _).symm
    have h4 := hlow k le_rfl hkN
    omega

/-- THE PLACES CARRIED ON, OF ALL LEVELS TOGETHER, are counted by those of the finest level and the
    new ones, with a number free of the number of levels. -/
theorem PlaceLadder.sum_card_carried_le {A F : (j : ℕ) → Finset (X j)}
    {R s₁ s₂ B k : ℕ} (h : L.CarriedOn A F R s₁ s₂) (hD : 4 * R + 7 ≤ s₁) (hk : s₂ ≤ 2 ^ k)
    (hB : ∀ (j : ℕ) (p : X j), ((A j).filter fun q ↦ L.dist j p q < s₁).card ≤ B) (N : ℕ) :
    ∑ j ∈ Finset.range N, (A j).card ≤
      B * (2 * k * (A 0).card + 4 * k * ∑ j ∈ Finset.range N, (F j).card) := by
  calc ∑ j ∈ Finset.range N, (A j).card
      ≤ ∑ j ∈ Finset.range N, B * L.apartCount s₁ j (A j) :=
        Finset.sum_le_sum fun j _ ↦ L.card_le_mul_apartCount (by omega) (A j) (hB j)
    _ = B * ∑ j ∈ Finset.range N, L.apartCount s₁ j (A j) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left B
        (sum_le_of_halving (n := fun j ↦ L.apartCount s₁ j (A j)) (φ := fun j ↦ (F j).card)
          (fun m ↦ L.two_mul_apartCount_le h hD le_rfl hk m)
          (fun i ↦ (L.apartCount_le h hD (Nat.zero_add i)).trans
            (Nat.add_le_add_left (le_of_eq (Finset.sum_congr rfl fun l _ ↦ by
              rw [Nat.zero_add])) _)) N)

/-! ## Section 5. Clusters, the bypass of the small ones, and the count without a hypothesis -/

/-- Two places of `M` with a chain of places of `M` between them, in steps of at most `ℓ`. -/
def PlaceLadder.Joined (ℓ j : ℕ) (M : Finset (X j)) : X j → X j → Prop :=
  Relation.ReflTransGen fun p q ↦ p ∈ M ∧ q ∈ M ∧ L.dist j p q ≤ ℓ

theorem PlaceLadder.joined_symm {ℓ j : ℕ} {M : Finset (X j)} {p q : X j} (h : L.Joined ℓ j M p q) :
    L.Joined ℓ j M q p := by
  unfold PlaceLadder.Joined at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    have h1 : c ∈ M ∧ b ∈ M ∧ L.dist j c b ≤ ℓ :=
      ⟨hbc.2.1, hbc.1, (le_of_eq (L.symm j c b)).trans hbc.2.2⟩
    exact Relation.ReflTransGen.head h1 ih

theorem PlaceLadder.mem_of_joined {ℓ j : ℕ} {M : Finset (X j)} {p q : X j} (h : L.Joined ℓ j M p q)
    (hp : p ∈ M) : q ∈ M := by
  unfold PlaceLadder.Joined at h
  induction h with
  | refl => exact hp
  | tail _ hbc _ => exact hbc.2.1

/-- THE PLACES OF WIDE CLUSTERS: the places of `M` whose cluster holds two places at a distance of
    at least `2 * s₁`.  The other clusters are bypassed. -/
def PlaceLadder.wide (ℓ s₁ j : ℕ) (M : Finset (X j)) : Finset (X j) := by
  classical exact M.filter fun p ↦
    ∃ y z, L.Joined ℓ j M p y ∧ L.Joined ℓ j M p z ∧ 2 * s₁ ≤ L.dist j y z

theorem PlaceLadder.mem_wide {ℓ s₁ j : ℕ} {M : Finset (X j)} {p : X j} :
    p ∈ L.wide ℓ s₁ j M ↔
      p ∈ M ∧ ∃ y z, L.Joined ℓ j M p y ∧ L.Joined ℓ j M p z ∧ 2 * s₁ ≤ L.dist j y z := by
  classical
  unfold wide
  exact Finset.mem_filter

/-- The first place of a chain that is far from its start. -/
theorem PlaceLadder.exists_first_far {ℓ s₁ j : ℕ} {M : Finset (X j)} {p w : X j}
    (hw : L.Joined ℓ j M p w) (h : s₁ ≤ L.dist j p w) :
    ∃ p', L.Joined ℓ j M p p' ∧ s₁ ≤ L.dist j p p' ∧ L.dist j p p' ≤ s₁ + ℓ := by
  unfold PlaceLadder.Joined at hw ⊢
  revert h
  induction hw with
  | refl =>
    intro h
    refine ⟨p, Relation.ReflTransGen.refl, h, ?_⟩
    rw [L.self]
    exact Nat.zero_le _
  | @tail b c hb hbc ih =>
    intro h
    by_cases hbs : s₁ ≤ L.dist j p b
    · exact ih hbs
    · refine ⟨c, Relation.ReflTransGen.tail hb hbc, h, ?_⟩
      have h1 := L.tri j p b c
      have h2 := hbc.2.2
      omega

/-- NO PLACE OF A WIDE CLUSTER IS ALONE. -/
theorem PlaceLadder.exists_company_of_mem_wide {ℓ s₁ j : ℕ} {M : Finset (X j)} {p : X j}
    (hp : p ∈ L.wide ℓ s₁ j M) :
    ∃ p' ∈ L.wide ℓ s₁ j M, s₁ ≤ L.dist j p p' ∧ L.dist j p p' ≤ s₁ + ℓ := by
  obtain ⟨hpM, y, z, hy, hz, hd⟩ := L.mem_wide.mp hp
  have hw : ∃ w, L.Joined ℓ j M p w ∧ s₁ ≤ L.dist j p w := by
    by_cases h1 : s₁ ≤ L.dist j p y
    · exact ⟨y, hy, h1⟩
    · refine ⟨z, hz, ?_⟩
      have h2 := L.tri j y p z
      rw [L.symm j y p] at h2
      omega
  obtain ⟨w, hw1, hw2⟩ := hw
  obtain ⟨p', h1, h2, h3⟩ := L.exists_first_far hw1 hw2
  have h4 := L.joined_symm h1
  exact ⟨p', L.mem_wide.mpr ⟨L.mem_of_joined h1 hpM, y, z, Relation.ReflTransGen.trans h4 hy,
    Relation.ReflTransGen.trans h4 hz, hd⟩, h2, h3⟩

/-- THE NEW PLACES: those of the level `0`, and those of a level `j + 1` that have no place of a
    wide cluster of the level `j` within `R` behind them. -/
def PlaceLadder.fresh (M : (j : ℕ) → Finset (X j)) (R ℓ s₁ : ℕ) : (j : ℕ) → Finset (X j)
  | 0 => M 0
  | j + 1 => by
    classical exact (M (j + 1)).filter fun q ↦
      ∀ p ∈ L.wide ℓ s₁ j (M j), R < L.dist (j + 1) q (L.next j p)

theorem PlaceLadder.mem_fresh_succ {M : (j : ℕ) → Finset (X j)} {R ℓ s₁ j : ℕ} {q : X (j + 1)} :
    q ∈ L.fresh M R ℓ s₁ (j + 1) ↔
      q ∈ M (j + 1) ∧ ∀ p ∈ L.wide ℓ s₁ j (M j), R < L.dist (j + 1) q (L.next j p) := by
  classical
  exact Finset.mem_filter

/-- Any marked places, with the small clusters bypassed: the places of the wide clusters are carried
    on, never alone. -/
theorem PlaceLadder.carriedOn_wide (M : (j : ℕ) → Finset (X j)) (R ℓ s₁ : ℕ) :
    L.CarriedOn (fun j ↦ L.wide ℓ s₁ j (M j)) (L.fresh M R ℓ s₁) R s₁ (s₁ + ℓ) where
  origin := fun j q hq ↦ by
    by_cases h : ∃ p ∈ L.wide ℓ s₁ j (M j), L.dist (j + 1) q (L.next j p) ≤ R
    · exact Or.inr h
    · refine Or.inl (L.mem_fresh_succ.mpr ⟨(L.mem_wide.mp hq).1, fun p hp ↦ ?_⟩)
      exact Nat.lt_of_not_le fun hle ↦ h ⟨p, hp, hle⟩
  company := fun _ _ hp ↦ L.exists_company_of_mem_wide hp

/-- THE MARKED PLACES OF ALL LEVELS TOGETHER ARE COUNTED BY THE NEW ONES, with a number free of the
    number of levels, for all sets `M j` of marked places: `4 R + 7 ≤ s₁`, `s₁ + ℓ ≤ 2 ^ k`, and `B`
    bounds the number of places at a distance below `s₁` from a place. -/
theorem PlaceLadder.sum_card_marks_le (M : (j : ℕ) → Finset (X j)) {R ℓ s₁ B k : ℕ}
    (hD : 4 * R + 7 ≤ s₁) (hk : s₁ + ℓ ≤ 2 ^ k)
    (hB : ∀ (j : ℕ) (p : X j), ((M j).filter fun q ↦ L.dist j p q < s₁).card ≤ B) (N : ℕ) :
    ∑ j ∈ Finset.range N, (M j).card ≤
      (1 + 6 * k * B ^ 2) * ∑ j ∈ Finset.range N, (L.fresh M R ℓ s₁ j).card := by
  classical
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = ∑ j ∈ Finset.range N, (L.fresh M R ℓ s₁ j).card := ⟨_, rfl⟩
  have hsub : ∀ j, L.wide ℓ s₁ j (M j) ⊆ M j := fun j p hp ↦ (L.mem_wide.mp hp).1
  have h1 : ∑ j ∈ Finset.range N, (L.wide ℓ s₁ j (M j)).card ≤
      B * (2 * k * (L.wide ℓ s₁ 0 (M 0)).card +
        4 * k * ∑ j ∈ Finset.range N, (L.fresh M R ℓ s₁ j).card) :=
    L.sum_card_carried_le (L.carriedOn_wide M R ℓ s₁) hD hk
      (fun j p ↦ (Finset.card_le_card (Finset.filter_subset_filter _ (hsub j))).trans (hB j p)) N
  have h2 : ∀ j, (M (j + 1)).card ≤
      (L.fresh M R ℓ s₁ (j + 1)).card + B * (L.wide ℓ s₁ j (M j)).card := by
    intro j
    calc (M (j + 1)).card
        ≤ (L.fresh M R ℓ s₁ (j + 1) ∪ (L.wide ℓ s₁ j (M j)).biUnion fun p ↦
            (M (j + 1)).filter fun q ↦ L.dist (j + 1) (L.next j p) q < s₁).card := by
          refine Finset.card_le_card fun q hq ↦ ?_
          by_cases h : ∃ p ∈ L.wide ℓ s₁ j (M j), L.dist (j + 1) q (L.next j p) ≤ R
          · obtain ⟨p, hp, hd⟩ := h
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
              Finset.mem_filter.mpr ⟨hq, ?_⟩⟩)
            rw [L.symm]
            omega
          · refine Finset.mem_union_left _ (L.mem_fresh_succ.mpr ⟨hq, fun p hp ↦ ?_⟩)
            exact Nat.lt_of_not_le fun hle ↦ h ⟨p, hp, hle⟩
      _ ≤ (L.fresh M R ℓ s₁ (j + 1)).card + (L.wide ℓ s₁ j (M j)).card * B :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left
            (Finset.card_biUnion_le_card_mul _ _ B fun p _ ↦ hB (j + 1) (L.next j p)) _)
      _ = _ := by rw [mul_comm]
  have h3 : ∑ j ∈ Finset.range N, (M j).card ≤
      Φ + B * ∑ j ∈ Finset.range N, (L.wide ℓ s₁ j (M j)).card := by
    rw [hΦ]
    cases N with
    | zero => simp
    | succ n =>
      have e1 : ∑ j ∈ Finset.range (n + 1), (M j).card =
          ∑ j ∈ Finset.range n, (M (j + 1)).card + (M 0).card := Finset.sum_range_succ' _ n
      have e2 : ∑ j ∈ Finset.range (n + 1), (L.fresh M R ℓ s₁ j).card =
          ∑ j ∈ Finset.range n, (L.fresh M R ℓ s₁ (j + 1)).card + (L.fresh M R ℓ s₁ 0).card :=
        Finset.sum_range_succ' _ n
      rw [e1, e2]
      have h4 : ∑ j ∈ Finset.range n, (M (j + 1)).card ≤
          ∑ j ∈ Finset.range n, (L.fresh M R ℓ s₁ (j + 1)).card +
            B * ∑ j ∈ Finset.range n, (L.wide ℓ s₁ j (M j)).card := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ h2 j
      have h5 : B * ∑ j ∈ Finset.range n, (L.wide ℓ s₁ j (M j)).card ≤
          B * ∑ j ∈ Finset.range (n + 1), (L.wide ℓ s₁ j (M j)).card :=
        Nat.mul_le_mul_left B (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ n)))
      have h6 : (L.fresh M R ℓ s₁ 0).card = (M 0).card := rfl
      omega
  cases N with
  | zero => simp
  | succ n =>
    have h7 : (L.wide ℓ s₁ 0 (M 0)).card ≤ Φ := by
      have h8 : (M 0).card ≤ ∑ j ∈ Finset.range (n + 1), (L.fresh M R ℓ s₁ j).card :=
        Finset.single_le_sum (f := fun j ↦ (L.fresh M R ℓ s₁ j).card) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.succ_pos n))
      rw [hΦ]
      exact (Finset.card_le_card (hsub 0)).trans h8
    rw [← hΦ] at h1 ⊢
    calc ∑ j ∈ Finset.range (n + 1), (M j).card
        ≤ Φ + B * ∑ j ∈ Finset.range (n + 1), (L.wide ℓ s₁ j (M j)).card := h3
      _ ≤ Φ + B * (B * (2 * k * (L.wide ℓ s₁ 0 (M 0)).card + 4 * k * Φ)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left B h1) _
      _ ≤ Φ + B * (B * (2 * k * Φ + 4 * k * Φ)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left B (Nat.mul_le_mul_left B
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ h7) _))) _
      _ = (1 + 6 * k * B ^ 2) * Φ := by ring

/-! ## Section 6. The sites of the boxes of a chain of block steps -/

/-- The sites of boxes `N 0`, `N 1`, …, each with twice the sides of the next one down to the box
    `N n`: the largest coordinate distance and the block of a site.  Above the level `n` every site
    goes to one place. -/
def boxLadder (N : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (N j μ)] (n : ℕ)
    (hN : ∀ j < n, ∀ μ, N j μ = 2 * N (j + 1) μ) : PlaceLadder fun j ↦ Site4D (N j) where
  dist _ p q := siteInfDist p q
  self _ p := siteInfDist_self p
  symm _ p q := siteInfDist_symm p q
  tri _ p q r := siteInfDist_triangle p q r
  next j p := if h : j < n then fineBlock4D (hN j h) p else (fun _ ↦ 0 : Site4D (N (j + 1)))
  half j p q := by
    by_cases h : j < n
    · simp only [dite_eq_left h]
      exact siteInfDist_fineBlock4D_le_half_add_one (hN j h) p q
    · simp only [dite_eq_right h, siteInfDist_self]
      omega

/-- THE ROUGH PLACES OF ALL LEVELS OF A CHAIN OF BLOCK STEPS.  `M j` are any sets of sites of the
    levels; marks at a distance of at most `ℓ` are joined, a cluster whose places are all closer to
    each other than `2 s₁` is bypassed, a mark is new if no mark of a wide cluster of the level
    before has its block within `R`.  Then all marks of all levels together are at most
    `1 + 6 k (2 s₁)⁸` times the new ones, `s₁ + ℓ ≤ 2 ^ k`, whatever the number of levels and the
    boxes are. -/
theorem sum_card_marks_box_le (N : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (N j μ)] (n : ℕ)
    (hN : ∀ j < n, ∀ μ, N j μ = 2 * N (j + 1) μ) (M : (j : ℕ) → Finset (Site4D (N j)))
    {R ℓ s₁ k : ℕ} (hD : 4 * R + 7 ≤ s₁) (hk : s₁ + ℓ ≤ 2 ^ k) (T : ℕ) :
    ∑ j ∈ Finset.range T, (M j).card ≤ (1 + 6 * k * (2 * s₁) ^ 8) *
      ∑ j ∈ Finset.range T, ((boxLadder N n hN).fresh M R ℓ s₁ j).card := by
  have hB : ∀ (j : ℕ) (p : Site4D (N j)),
      ((M j).filter fun q ↦ (boxLadder N n hN).dist j p q < s₁).card ≤ (2 * s₁) ^ 4 := by
    intro j p
    calc ((M j).filter fun q ↦ (boxLadder N n hN).dist j p q < s₁).card
        ≤ (Finset.univ.filter fun q : Site4D (N j) ↦ siteInfDist p q ≤ s₁ - 1).card := by
          refine Finset.card_le_card fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
          have h1 : siteInfDist p q < s₁ := (Finset.mem_filter.mp hq).2
          omega
      _ ≤ (2 * (s₁ - 1) + 1) ^ 4 := card_ball_siteInfDist_le p (s₁ - 1)
      _ ≤ (2 * s₁) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h := (boxLadder N n hN).sum_card_marks_le M hD hk hB T
  refine h.trans (le_of_eq ?_)
  ring

/-! ## Section 7. The control: a place that is carried on alone -/

/-- One place on every level. -/
def pointLadder : PlaceLadder fun _ ↦ Unit where
  dist _ _ _ := 0
  self _ _ := rfl
  symm _ _ _ := rfl
  tri _ _ _ _ := Nat.zero_le _
  next _ p := p
  half _ _ _ := by simp

/-- THE CONTROL.  Without the bypass one place that reproduces itself at every level has a place
    behind it at every level but the first, and the number of all places is the number of levels: no
    number `C` serves for all of them. -/
theorem marks_alone_are_not_counted (C : ℕ) :
    ∃ (T : ℕ) (M : (j : ℕ) → Finset Unit), (M 0).card = 1 ∧
      (∀ j, ∀ q ∈ M (j + 1), ∃ p ∈ M j,
        pointLadder.dist (j + 1) q (pointLadder.next j p) ≤ 0) ∧
      C * (M 0).card < ∑ j ∈ Finset.range T, (M j).card := by
  refine ⟨C + 1, fun _ ↦ Finset.univ, rfl, fun j q _ ↦ ⟨q, Finset.mem_univ q, le_rfl⟩, ?_⟩
  have h : (Finset.univ : Finset Unit).card = 1 := rfl
  rw [Finset.sum_const, Finset.card_range, h, smul_eq_mul]
  omega

end

end Aperanton.RoughPlacesOfAllLevelsAreCountedByTheNewOnesWhenSmallClustersAreBypassed4D
