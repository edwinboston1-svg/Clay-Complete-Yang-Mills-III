/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeGaugeModel4D

/-!
# Closed walks with no backtracking on the torus of side four

## What it binds
`Site3D`, `Link3D`, `shiftSite3D` of `Aperanton.LatticeGaugeModel4D`. A walk is a list of
steps `Link3D M × Bool`, the form of roots 2010, 2016 and 2020: the flag `false` is a step
along the link and `true` a step against it.

## The statement it supplies
`closedWalks M n` is the finite set of the lists of `n` steps that are closed with no
backtracking: every step starts at the site where the step before it ends, and is not the link
of that step in the other direction, the first step after the last included
(`mem_closedWalks`, `ClosedNB`). On the slice `fun _ ↦ 2 * 2`, the torus of side four:

* `card_closedWalks_four_values`: the number of the closed walks with no backtracking of the
  even lengths 2 to 30: `0`, `1920`, `30720`, `762240`, `19415040`, `489893760`,
  `12201154560`, `305205252480`, `7629349601280`, `190734443030400`, `4768370884147200`,
  `119209302014939520`, `2980232151621304320`, `74505806682397011840`,
  `1862645147762209904640`;
* `card_closedWalks_four_odd`: there is none of an odd length;
* `card_closedWalks_succ_le`: on every slice the number of those of length `n + 1` is at most
  the number of sites times `6 * 5 ^ n`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its form with the bar `1/50` (root 1994): in the sum of squares of root 2015 the index set
is a set of closed walks, and the sum of its weights by length and the sum of the remainder
are bounded with these numbers.

## What it proves
* `sumLists`, `allLists`, `sum_allLists`, `card_filter_allLists`: the sum of a function over
  the lists of a length, by recursion on the length.
* `stepAt`, `stepEquiv`, `followsW_stepAt`: a step is its first site and its move (an axis and
  a direction); a step may follow another exactly when it starts where the other ends and its
  move is not the opposite one.
* `sum_closesW_eq`, `pathW_stepAt`, `card_closedWalks_succ`: a closed walk with no backtracking
  is its first site and its list of moves, so the number of those of length `n + 1` is the
  number of sites times the number of the lists of moves with no move after its opposite, the
  first after the last included, and the sum of the displacements zero.
* `sum_mcloseW_eq_rdT`, `card_closedWalks_four`: on the torus of side four that number is read
  from a table with one entry for each move and each site, `runT`, built by `n` steps of a
  transfer; `closedN_values`: the kernel evaluates it at the odd `n` to 29.
* `sum_mcloseW_eq_zero`: the parity of the sum of the coordinates changes at every move.

## From which hypotheses
None beyond the side of the slice in the statements on the torus of side four.

## The domain of the theorems
Every slice `M : Fin 3 → ℕ` of sides not zero in the general statements; the slice
`fun _ ↦ 2 * 2` in the numbers.
-/

set_option autoImplicit false

namespace Aperanton.ClosedWalksOnTheTorus4D

open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulCWT (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-! ## Section 1. Sums over the lists of a length -/

section Lists

variable {α : Type*} [Fintype α]

/-- The sum of `F` over the lists of length `n`. -/
def sumLists : (n : ℕ) → (List α → ℕ) → ℕ
  | 0, F => F []
  | n + 1, F => ∑ a : α, sumLists n fun l ↦ F (a :: l)

theorem sumLists_zero (F : List α → ℕ) : sumLists 0 F = F [] := rfl

theorem sumLists_succ (n : ℕ) (F : List α → ℕ) :
    sumLists (n + 1) F = ∑ a : α, sumLists n fun l ↦ F (a :: l) := rfl

theorem sumLists_congr {n : ℕ} {F G : List α → ℕ} (h : ∀ l, F l = G l) :
    sumLists n F = sumLists n G := by
  rw [funext h]

theorem sumLists_fun_zero : ∀ n : ℕ, sumLists n (fun _ : List α ↦ 0) = 0
  | 0 => rfl
  | n + 1 => by
      rw [sumLists_succ]
      exact Finset.sum_eq_zero fun a _ ↦ sumLists_fun_zero n

theorem sumLists_mul_left (c : ℕ) : ∀ (n : ℕ) (F : List α → ℕ),
    sumLists n (fun l ↦ c * F l) = c * sumLists n F
  | 0, _ => rfl
  | n + 1, F => by
      rw [sumLists_succ, sumLists_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ sumLists_mul_left c n fun l ↦ F (a :: l)

theorem sumLists_ite (p : Prop) [Decidable p] (n : ℕ) (F : List α → ℕ) :
    sumLists n (fun l ↦ if p then F l else 0) = if p then sumLists n F else 0 := by
  by_cases h : p
  · simp [h]
  · simp [h, sumLists_fun_zero]

end Lists

section AllLists

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The lists of length `n` over a finite type. -/
def allLists : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ allLists n).image fun p ↦ p.1 :: p.2

variable {α}

theorem mem_allLists (n : ℕ) (l : List α) : l ∈ allLists α n ↔ l.length = n := by
  induction n generalizing l with
  | zero =>
      cases l with
      | nil => simp [allLists]
      | cons a l' => simp [allLists]
  | succ n ih =>
      cases l with
      | nil => simp [allLists]
      | cons a l' => simp [allLists, ih]

theorem sum_allLists (n : ℕ) (F : List α → ℕ) : ∑ l ∈ allLists α n, F l = sumLists n F := by
  induction n generalizing F with
  | zero => simp [allLists, sumLists]
  | succ n ih =>
      rw [allLists, Finset.sum_image, Finset.sum_product, sumLists_succ]
      · exact Finset.sum_congr rfl fun a _ ↦ ih fun l ↦ F (a :: l)
      · intro x _ y _ h
        exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

/-- The number of the lists of length `n` of weight one, for a weight that is zero or one, is
the sum of the weight over the lists of length `n`. -/
theorem card_filter_allLists (n : ℕ) (W : List α → ℕ) (hW : ∀ l, W l ≤ 1) :
    ((allLists α n).filter fun l ↦ W l = 1).card = sumLists n W := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← sum_allLists]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h := hW l
  split_ifs with h1
  · exact h1.symm
  · omega

end AllLists

/-! ## Section 2. Steps and moves -/

section Steps

variable {M : Fin 3 → ℕ}

/-- A step of a walk: a link of the slice with a flag, `false` along the link and `true`
against it. -/
abbrev Step (M : Fin 3 → ℕ) : Type := Link3D M × Bool

/-- A move: an axis with a flag, `false` forward and `true` backward. -/
abbrev Move : Type := Fin 3 × Bool

/-- The opposite move. -/
def opp (m : Move) : Move := (m.1, !m.2)

/-- The site where a step starts. -/
def stepSrc (s : Step M) : Site3D M := if s.2 then shiftSite3D s.1.1 s.1.2 else s.1.1

/-- The site where a step ends. -/
def stepDst (s : Step M) : Site3D M := if s.2 then s.1.1 else shiftSite3D s.1.1 s.1.2

/-- The link of a step in the other direction. -/
def revStep (s : Step M) : Step M := (s.1, !s.2)

/-- The move of a step. -/
def moveOf (s : Step M) : Move := (s.1.2, s.2)

/-- The displacement of a move. -/
def disp (m : Move) : Site3D M := if m.2 then -Pi.single m.1 1 else Pi.single m.1 1

/-- The step that starts at the site `x` with the move `m`. -/
def stepAt (x : Site3D M) (m : Move) : Step M := ((if m.2 then x + disp m else x, m.1), m.2)

theorem shiftSite3D_eq_add (x : Site3D M) (a : Fin 3) :
    shiftSite3D x a = x + Pi.single a 1 := by
  funext i
  unfold shiftSite3D
  by_cases h : i = a
  · subst h
    simp
  · simp [h]

theorem stepSrc_stepAt (x : Site3D M) (m : Move) : stepSrc (stepAt x m) = x := by
  rcases m with ⟨a, b⟩
  cases b
  · rfl
  · simp [stepSrc, stepAt, disp, shiftSite3D_eq_add]

theorem stepDst_stepAt (x : Site3D M) (m : Move) : stepDst (stepAt x m) = x + disp m := by
  rcases m with ⟨a, b⟩
  cases b
  · simp [stepDst, stepAt, disp, shiftSite3D_eq_add]
  · simp [stepDst, stepAt]

theorem moveOf_stepAt (x : Site3D M) (m : Move) : moveOf (stepAt x m) = m := rfl

theorem stepAt_stepSrc (s : Step M) : stepAt (stepSrc s) (moveOf s) = s := by
  rcases s with ⟨⟨y, a⟩, b⟩
  cases b
  · rfl
  · have h : shiftSite3D y a + -Pi.single a (1 : ZMod (M a)) = y := by
      rw [shiftSite3D_eq_add]
      exact add_neg_cancel_right _ _
    exact congrArg (fun z : Site3D M ↦ (((z, a), true) : Step M)) h

/-- A step is its first site and its move. -/
def stepEquiv (M : Fin 3 → ℕ) : Site3D M × Move ≃ Step M where
  toFun p := stepAt p.1 p.2
  invFun s := (stepSrc s, moveOf s)
  left_inv p := Prod.ext (stepSrc_stepAt p.1 p.2) (moveOf_stepAt p.1 p.2)
  right_inv s := stepAt_stepSrc s

theorem stepEquiv_apply (p : Site3D M × Move) : stepEquiv M p = stepAt p.1 p.2 := rfl

theorem revStep_stepAt (x : Site3D M) (m : Move) :
    revStep (stepAt x m) = stepAt (x + disp m) (opp m) := by
  rcases m with ⟨a, b⟩
  cases b
  · have h : x = x + Pi.single a (1 : ZMod (M a)) + -Pi.single a (1 : ZMod (M a)) :=
      (add_neg_cancel_right _ _).symm
    exact congrArg (fun z : Site3D M ↦ (((z, a), true) : Step M)) h
  · simp [revStep, stepAt, opp, disp]

/-- The step `t` may follow the step `s`: it starts where `s` ends, and it is not the link of
`s` in the other direction. -/
def Follows (s t : Step M) : Prop := stepDst s = stepSrc t ∧ t ≠ revStep s

/-- The weight of a step after a step: one when it may follow, zero when not. -/
def followsW (s t : Step M) : ℕ := if stepDst s = stepSrc t ∧ t ≠ revStep s then 1 else 0

theorem followsW_le_one (s t : Step M) : followsW s t ≤ 1 := by
  unfold followsW
  split_ifs <;> omega

theorem followsW_eq_one_iff (s t : Step M) : followsW s t = 1 ↔ Follows s t := by
  unfold followsW Follows
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun e ↦ absurd e (by decide), fun e ↦ absurd e h⟩

/-- A step may follow another exactly when it starts where the other ends and its move is not
the opposite one. -/
theorem followsW_stepAt (x y : Site3D M) (m m' : Move) :
    followsW (stepAt x m) (stepAt y m') = if y = x + disp m ∧ m' ≠ opp m then 1 else 0 := by
  unfold followsW
  refine if_congr ?_ rfl rfl
  rw [stepDst_stepAt, stepSrc_stepAt, revStep_stepAt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, fun h3 ↦ h2 ?_⟩
    rw [← h1, h3]
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, fun h3 ↦ h2 ?_⟩
    have h4 := congrArg moveOf h3
    rwa [moveOf_stepAt, moveOf_stepAt] at h4

/-- The weight of the steps `l` after the step `s` in a walk that started with the step `s0`:
the product of the weights of the consecutive steps and of `s0` after the last step. -/
def closesW (s0 : Step M) : Step M → List (Step M) → ℕ
  | s, [] => followsW s s0
  | s, t :: l => followsW s t * closesW s0 t l

theorem closesW_nil (s0 s : Step M) : closesW s0 s [] = followsW s s0 := rfl

theorem closesW_cons (s0 s t : Step M) (l : List (Step M)) :
    closesW s0 s (t :: l) = followsW s t * closesW s0 t l := rfl

theorem closesW_le_one (s0 : Step M) : ∀ (l : List (Step M)) (s : Step M), closesW s0 s l ≤ 1
  | [], s => followsW_le_one s s0
  | t :: l, s => by
      rw [closesW_cons]
      exact (Nat.mul_le_mul (followsW_le_one s t) (closesW_le_one s0 l t)).trans (by decide)

/-- The weight of a list of steps: one for a closed walk with no backtracking and zero for
every other list. -/
def closedW : List (Step M) → ℕ
  | [] => 1
  | s :: l => closesW s s l

theorem closedW_cons (s : Step M) (l : List (Step M)) : closedW (s :: l) = closesW s s l := rfl

theorem closedW_le_one : ∀ g : List (Step M), closedW g ≤ 1
  | [] => le_rfl
  | s :: l => closesW_le_one s l s

/-- The steps `l` after the step `s` close a walk that started with the step `s0`: every step
may follow the one before it, and `s0` may follow the last. -/
def Closes (s0 : Step M) : Step M → List (Step M) → Prop
  | s, [] => Follows s s0
  | s, t :: l => Follows s t ∧ Closes s0 t l

/-- A closed walk with no backtracking: every step starts where the step before it ends and is
not the link of that step in the other direction, the first step after the last included. -/
def ClosedNB : List (Step M) → Prop
  | [] => True
  | s :: l => Closes s s l

theorem mul_eq_one_of_le {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  interval_cases a <;> interval_cases b <;> simp

theorem closesW_eq_one_iff (s0 : Step M) : ∀ (l : List (Step M)) (s : Step M),
    closesW s0 s l = 1 ↔ Closes s0 s l
  | [], s => followsW_eq_one_iff s s0
  | t :: l, s => by
      rw [closesW_cons, mul_eq_one_of_le (followsW_le_one s t) (closesW_le_one s0 l t),
        followsW_eq_one_iff, closesW_eq_one_iff s0 l t]
      exact Iff.rfl

theorem closedW_eq_one_iff : ∀ g : List (Step M), closedW g = 1 ↔ ClosedNB g
  | [] => ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  | s :: l => closesW_eq_one_iff s l s

/-- The weight of the moves `ms` after the step at `x` with the move `m`, in a walk that
started with the step `s0`. -/
def pathW (s0 : Step M) : Site3D M → Move → List Move → ℕ
  | x, m, [] => followsW (stepAt x m) s0
  | x, m, m' :: ms => if m' ≠ opp m then pathW s0 (x + disp m) m' ms else 0

theorem pathW_nil (s0 : Step M) (x : Site3D M) (m : Move) :
    pathW s0 x m [] = followsW (stepAt x m) s0 := rfl

theorem pathW_cons (s0 : Step M) (x : Site3D M) (m m' : Move) (ms : List Move) :
    pathW s0 x m (m' :: ms) = if m' ≠ opp m then pathW s0 (x + disp m) m' ms else 0 := rfl

/-- The weight of the moves `ms` after the move `m`, at the displacement `x` from the first
site, in a closed walk that started with the move `f0`: no move is the opposite of the move
before it, the walk ends at the displacement zero, and `f0` is not the opposite of the last
move. -/
def mcloseW (f0 : Move) : Move → Site3D M → List Move → ℕ
  | m, x, [] => if x = 0 ∧ f0 ≠ opp m then 1 else 0
  | m, x, m' :: ms => if m' ≠ opp m then mcloseW f0 m' (x + disp m') ms else 0

theorem mcloseW_nil (f0 m : Move) (x : Site3D M) :
    mcloseW f0 m x [] = if x = 0 ∧ f0 ≠ opp m then 1 else 0 := rfl

theorem mcloseW_cons (f0 m m' : Move) (x : Site3D M) (ms : List Move) :
    mcloseW f0 m x (m' :: ms) = if m' ≠ opp m then mcloseW f0 m' (x + disp m') ms else 0 := rfl

/-- The weight of the moves of a walk that started with the step at `x0` with the move `m0`
sees the sites through the displacement from `x0` alone. -/
theorem pathW_stepAt (x0 : Site3D M) (m0 : Move) : ∀ (ms : List Move) (x : Site3D M) (m : Move),
    pathW (stepAt x0 m0) x m ms = mcloseW m0 m (x + disp m - x0) ms
  | [], x, m => by
      rw [pathW_nil, mcloseW_nil, followsW_stepAt]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨sub_eq_zero.mpr h1.symm, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(sub_eq_zero.mp h1).symm, h2⟩
  | m' :: ms, x, m => by
      have e : x + disp m + disp m' - x0 = x + disp m - x0 + disp m' :=
        add_sub_right_comm _ _ _
      rw [pathW_cons, mcloseW_cons, pathW_stepAt x0 m0 ms (x + disp m) m', e]

theorem sum_ne_const (c : Move) (K : ℕ) : ∑ m' : Move, (if m' ≠ c then K else 0) = 5 * K := by
  have h1 : ∑ m' : Move, (if m' = c then K else 0) = K := by
    rw [Finset.sum_ite_eq' Finset.univ c fun _ ↦ K]
    simp
  have h2 : ∑ m' : Move, ((if m' ≠ c then K else 0) + if m' = c then K else 0) =
      ∑ _m' : Move, K :=
    Finset.sum_congr rfl fun m' _ ↦ by by_cases h : m' = c <;> simp [h]
  have h3 : Fintype.card Move = 6 := by simp
  rw [Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, h3, smul_eq_mul] at h2
  omega

/-- The closed lists of `n` moves after a move number at most `5 ^ n`. -/
theorem sumLists_mcloseW_le (f0 : Move) (n : ℕ) : ∀ (m : Move) (x : Site3D M),
    sumLists n (mcloseW f0 m x) ≤ 5 ^ n := by
  induction n with
  | zero =>
      intro m x
      rw [sumLists_zero, mcloseW_nil]
      split_ifs <;> simp
  | succ n ih =>
      intro m x
      rw [sumLists_succ]
      simp only [mcloseW_cons, sumLists_ite]
      calc ∑ m' : Move, (if m' ≠ opp m then sumLists n (mcloseW f0 m' (x + disp m')) else 0)
          ≤ ∑ m' : Move, (if m' ≠ opp m then 5 ^ n else 0) :=
            Finset.sum_le_sum fun m' _ ↦ by
              split_ifs
              · exact ih m' (x + disp m')
              · exact le_rfl
        _ = 5 * 5 ^ n := sum_ne_const (opp m) (5 ^ n)
        _ = 5 ^ (n + 1) := by ring

end Steps

/-! ## Section 3. A closed walk is its first site and its list of moves -/

section Counts

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The closed walks with no backtracking of `n` steps. -/
def closedWalks (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (n : ℕ) : Finset (List (Step M)) :=
  (allLists (Step M) n).filter fun g ↦ closedW g = 1

theorem mem_closedWalks {n : ℕ} {g : List (Step M)} :
    g ∈ closedWalks M n ↔ g.length = n ∧ ClosedNB g := by
  rw [closedWalks, Finset.mem_filter, mem_allLists, closedW_eq_one_iff]

theorem card_closedWalks (n : ℕ) :
    (closedWalks M n).card = sumLists n (closedW (M := M)) :=
  card_filter_allLists n closedW closedW_le_one

/-- The sum over the lists of steps after a step is the sum over the lists of moves. -/
theorem sum_closesW_eq (s0 : Step M) (n : ℕ) : ∀ (x : Site3D M) (m : Move),
    sumLists n (closesW s0 (stepAt x m)) = sumLists n (pathW s0 x m) := by
  induction n with
  | zero =>
      intro x m
      rfl
  | succ n ih =>
      intro x m
      rw [sumLists_succ, sumLists_succ]
      simp only [closesW_cons, pathW_cons, sumLists_mul_left, sumLists_ite]
      rw [← Equiv.sum_comp (stepEquiv M), Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      simp only [stepEquiv_apply, followsW_stepAt, ih]
      rw [Finset.sum_eq_single (x + disp m)]
      · by_cases h : m' = opp m
        · simp [h]
        · simp [h]
      · intro y _ hy
        simp [hy]
      · intro h
        exact absurd (Finset.mem_univ _) h

/-- **A closed walk with no backtracking is its first site and its list of moves.** The number
of the closed walks with no backtracking of `n + 1` steps is the number of sites times the
number of the closed lists of `n + 1` moves. -/
theorem card_closedWalks_succ (n : ℕ) :
    (closedWalks M (n + 1)).card =
      Fintype.card (Site3D M) * ∑ m : Move, sumLists n (mcloseW (M := M) m m (disp m)) := by
  have h : ∀ p : Site3D M × Move, sumLists n (closesW (stepAt p.1 p.2) (stepAt p.1 p.2)) =
      sumLists n (mcloseW (M := M) p.2 p.2 (disp p.2)) := by
    intro p
    rw [sum_closesW_eq]
    refine sumLists_congr fun ms ↦ ?_
    rw [pathW_stepAt, add_sub_cancel_left]
  rw [card_closedWalks, sumLists_succ]
  simp only [closedW_cons]
  rw [← Equiv.sum_comp (stepEquiv M)]
  simp only [stepEquiv_apply, h]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **A ceiling on every slice.** The closed walks with no backtracking of `n + 1` steps number
at most the number of sites times `6 * 5 ^ n`. -/
theorem card_closedWalks_succ_le (n : ℕ) :
    (closedWalks M (n + 1)).card ≤ Fintype.card (Site3D M) * (6 * 5 ^ n) := by
  rw [card_closedWalks_succ]
  refine Nat.mul_le_mul_left _ ?_
  calc ∑ m : Move, sumLists n (mcloseW (M := M) m m (disp m))
      ≤ ∑ _m : Move, 5 ^ n :=
        Finset.sum_le_sum fun m _ ↦ sumLists_mcloseW_le m n m (disp m)
    _ = 6 * 5 ^ n := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        simp

end Counts

/-! ## Section 4. The table of the transfer -/

section Table

/-- Four values in a list. -/
def tab4 {α : Type} (f : ℕ → α) : List α := [f 0, f 1, f 2, f 3]

/-- Six values in a list. -/
def tab6 {α : Type} (f : ℕ → α) : List α := [f 0, f 1, f 2, f 3, f 4, f 5]

theorem getD_tab4 {α : Type} (f : ℕ → α) (d : α) {i : ℕ} (hi : i < 4) :
    (tab4 f).getD i d = f i := by
  interval_cases i <;> rfl

theorem getD_tab6 {α : Type} (f : ℕ → α) (d : α) {i : ℕ} (hi : i < 6) :
    (tab6 f).getD i d = f i := by
  interval_cases i <;> rfl

/-- A table: a number for each move and each site of the torus of side four. -/
abbrev Tbl : Type := List (List (List (List ℕ)))

/-- The table of a function. -/
def tabT (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Tbl :=
  tab6 fun m ↦ tab4 fun x0 ↦ tab4 fun x1 ↦ tab4 fun x2 ↦ F m x0 x1 x2

/-- The entry of a table. -/
def rdT (T : Tbl) (m x0 x1 x2 : ℕ) : ℕ := (((T.getD m []).getD x0 []).getD x1 []).getD x2 0

theorem rdT_tabT (F : ℕ → ℕ → ℕ → ℕ → ℕ) {m x0 x1 x2 : ℕ} (hm : m < 6) (h0 : x0 < 4)
    (h1 : x1 < 4) (h2 : x2 < 4) : rdT (tabT F) m x0 x1 x2 = F m x0 x1 x2 := by
  simp only [rdT, tabT, getD_tab6 _ _ hm, getD_tab4 _ _ h0, getD_tab4 _ _ h1,
    getD_tab4 _ _ h2]

/-- The code of the opposite move. -/
def oppN (m : ℕ) : ℕ := if m % 2 = 0 then m + 1 else m - 1

/-- The coordinate `x` of the axis `axis` after the move of the code `j`. -/
def mv (axis j x : ℕ) : ℕ :=
  if j = 2 * axis then (x + 1) % 4 else if j = 2 * axis + 1 then (x + 3) % 4 else x

theorem mv_fwd_same (i c : ℕ) : mv i (2 * i) c = (c + 1) % 4 := by
  unfold mv
  split_ifs <;> omega

theorem mv_bwd_same (i c : ℕ) : mv i (2 * i + 1) c = (c + 3) % 4 := by
  unfold mv
  split_ifs <;> omega

theorem mv_other (i a s c : ℕ) (h : i ≠ a) (hs : s ≤ 1) : mv i (2 * a + s) c = c := by
  unfold mv
  split_ifs <;> omega

/-- One term of the transfer: the entry of the table at the move `j` and the site after it. -/
def termF (T : Tbl) (m x0 x1 x2 j : ℕ) : ℕ :=
  if j = oppN m then 0 else rdT T j (mv 0 j x0) (mv 1 j x1) (mv 2 j x2)

/-- The transfer: the sum of the entries at the moves that may follow `m`. -/
def stepF (T : Tbl) (m x0 x1 x2 : ℕ) : ℕ :=
  termF T m x0 x1 x2 0 + termF T m x0 x1 x2 1 + termF T m x0 x1 x2 2 + termF T m x0 x1 x2 3 +
    termF T m x0 x1 x2 4 + termF T m x0 x1 x2 5

/-- The table of the walks that end here: one at the displacement zero after a move that the
first move `f0` may follow. -/
def initT (f0 : ℕ) : Tbl :=
  tabT fun m x0 x1 x2 ↦ if x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ f0 ≠ oppN m then 1 else 0

/-- The table after `n` steps of the transfer. -/
def runT (f0 : ℕ) : ℕ → Tbl
  | 0 => initT f0
  | n + 1 => tabT (stepF (runT f0 n))

/-- The closed lists of `n + 1` moves that start with the move of the code `j`. -/
def startF (n j : ℕ) : ℕ := rdT (runT j n) j (mv 0 j 0) (mv 1 j 0) (mv 2 j 0)

/-- The closed lists of `n + 1` moves on the torus of side four. -/
def closedN (n : ℕ) : ℕ :=
  startF n 0 + startF n 1 + startF n 2 + startF n 3 + startF n 4 + startF n 5

set_option maxHeartbeats 8000000 in
-- the kernel evaluates the transfer of the closed lists of moves to the length thirty
theorem closedN_values :
    closedN 1 = 0 ∧ closedN 3 = 30 ∧ closedN 5 = 480 ∧ closedN 7 = 11910 ∧
      closedN 9 = 303360 ∧ closedN 11 = 7654590 ∧ closedN 13 = 190643040 ∧
      closedN 15 = 4768832070 ∧ closedN 17 = 119208587520 ∧ closedN 19 = 2980225672350 ∧
      closedN 21 = 74505795064800 ∧ closedN 23 = 1862645343983430 ∧
      closedN 25 = 46566127369082880 ∧ closedN 27 = 1164153229412453310 ∧
      closedN 29 = 29103830433784529760 := by
  decide +kernel

end Table

/-! ## Section 5. The torus of side four -/

section SideFour

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- The coordinate `a` of a site of the torus of side four, a number under four. -/
def coord (x : Site3D M4) (a : Fin 3) : ℕ := (x a).val

/-- The code of a move: twice the axis, plus one for a backward move. -/
def code (m : Move) : ℕ := 2 * m.1.val + if m.2 then 1 else 0

theorem coord_lt (x : Site3D M4) (a : Fin 3) : coord x a < 4 := by
  have h : (x a).val < 2 * 2 := ZMod.val_lt (x a)
  unfold coord
  omega

theorem coord_zero (a : Fin 3) : coord (0 : Site3D M4) a = 0 := ZMod.val_zero

theorem val_add_one (c : ZMod (2 * 2)) : (c + 1).val = (c.val + 1) % 4 := by
  have h := ZMod.val_add c 1
  have h1 : (1 : ZMod (2 * 2)).val = 1 := by decide
  rw [h1] at h
  omega

theorem val_add_neg_one (c : ZMod (2 * 2)) : (c + -1).val = (c.val + 3) % 4 := by
  have h := ZMod.val_add c (-1)
  have h1 : (-1 : ZMod (2 * 2)).val = 3 := by decide
  rw [h1] at h
  omega

theorem code_lt (m : Move) : code m < 6 := by
  rcases m with ⟨a, b⟩
  have ha := a.isLt
  have ec : code ((a, b) : Move) = 2 * a.val + if b then 1 else 0 := rfl
  rw [ec]
  split_ifs <;> omega

theorem code_opp (m : Move) : code (opp m) = oppN (code m) := by
  rcases m with ⟨a, b⟩
  cases b
  · change 2 * a.val + 1 = oppN (2 * a.val + 0)
    unfold oppN
    split_ifs <;> omega
  · change 2 * a.val + 0 = oppN (2 * a.val + 1)
    unfold oppN
    split_ifs <;> omega

theorem code_injective : Function.Injective code := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  cases b <;> cases b'
  · have h' : 2 * a.val + 0 = 2 * a'.val + 0 := h
    have e : a = a' := Fin.ext (by omega)
    rw [e]
  · have h' : 2 * a.val + 0 = 2 * a'.val + 1 := h
    omega
  · have h' : 2 * a.val + 1 = 2 * a'.val + 0 := h
    omega
  · have h' : 2 * a.val + 1 = 2 * a'.val + 1 := h
    have e : a = a' := Fin.ext (by omega)
    rw [e]

theorem ne_opp_iff (m m' : Move) : m' ≠ opp m ↔ code m' ≠ oppN (code m) := by
  rw [← code_opp]
  exact code_injective.ne_iff.symm

/-- The coordinates of a site after a move. -/
theorem coord_add_disp (x : Site3D M4) (m : Move) (i : Fin 3) :
    coord (x + disp m) i = mv i.val (code m) (coord x i) := by
  rcases m with ⟨a, b⟩
  by_cases h : i = a
  · subst h
    cases b
    · have e : (x + disp ((i, false) : Move) : Site3D M4) i = x i + 1 := by simp [disp]
      have ec : code ((i, false) : Move) = 2 * i.val := by simp [code]
      rw [ec, mv_fwd_same]
      unfold coord
      rw [e]
      exact val_add_one (x i)
    · have e : (x + disp ((i, true) : Move) : Site3D M4) i = x i + -1 := by simp [disp]
      have ec : code ((i, true) : Move) = 2 * i.val + 1 := by simp [code]
      rw [ec, mv_bwd_same]
      unfold coord
      rw [e]
      exact val_add_neg_one (x i)
  · have hv : i.val ≠ a.val := fun e ↦ h (Fin.ext e)
    have e : (x + disp ((a, b) : Move) : Site3D M4) i = x i := by
      cases b <;> simp [disp, h]
    have ec : code ((a, b) : Move) = 2 * a.val + if b then 1 else 0 := rfl
    rw [ec, mv_other i.val a.val (if b then 1 else 0) (coord x i) hv (by split_ifs <;> omega)]
    unfold coord
    rw [e]

theorem coord_add_disp0 (x : Site3D M4) (m : Move) :
    coord (x + disp m) 0 = mv 0 (code m) (coord x 0) := coord_add_disp x m 0

theorem coord_add_disp1 (x : Site3D M4) (m : Move) :
    coord (x + disp m) 1 = mv 1 (code m) (coord x 1) := coord_add_disp x m 1

theorem coord_add_disp2 (x : Site3D M4) (m : Move) :
    coord (x + disp m) 2 = mv 2 (code m) (coord x 2) := coord_add_disp x m 2

theorem coord_disp0 (m : Move) : coord (disp m : Site3D M4) 0 = mv 0 (code m) 0 := by
  have h := coord_add_disp0 (0 : Site3D M4) m
  rw [zero_add, coord_zero] at h
  exact h

theorem coord_disp1 (m : Move) : coord (disp m : Site3D M4) 1 = mv 1 (code m) 0 := by
  have h := coord_add_disp1 (0 : Site3D M4) m
  rw [zero_add, coord_zero] at h
  exact h

theorem coord_disp2 (m : Move) : coord (disp m : Site3D M4) 2 = mv 2 (code m) 0 := by
  have h := coord_add_disp2 (0 : Site3D M4) m
  rw [zero_add, coord_zero] at h
  exact h

theorem eq_zero_iff_coord (x : Site3D M4) :
    x = 0 ↔ coord x 0 = 0 ∧ coord x 1 = 0 ∧ coord x 2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨coord_zero 0, coord_zero 1, coord_zero 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext a
    fin_cases a
    · exact (ZMod.val_eq_zero _).mp h0
    · exact (ZMod.val_eq_zero _).mp h1
    · exact (ZMod.val_eq_zero _).mp h2

/-- The sum of a function of the code over the moves. -/
theorem sum_code (G : ℕ → ℕ) :
    ∑ m' : Move, G (code m') = G 0 + G 1 + G 2 + G 3 + G 4 + G 5 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_bool]
  have c0t : code ((0, true) : Move) = 1 := rfl
  have c0f : code ((0, false) : Move) = 0 := rfl
  have c1t : code ((1, true) : Move) = 3 := rfl
  have c1f : code ((1, false) : Move) = 2 := rfl
  have c2t : code ((2, true) : Move) = 5 := rfl
  have c2f : code ((2, false) : Move) = 4 := rfl
  rw [c0t, c0f, c1t, c1f, c2t, c2f]
  omega

/-- **The table holds the numbers of the closed lists of moves.** On the torus of side four the
number of the lists of `n` moves that close the walk after the move `m` at the displacement `x`
is the entry of the table after `n` steps of the transfer. -/
theorem sum_mcloseW_eq_rdT (f0 : Move) (n : ℕ) : ∀ (m : Move) (x : Site3D M4),
    sumLists n (mcloseW f0 m x) =
      rdT (runT (code f0) n) (code m) (coord x 0) (coord x 1) (coord x 2) := by
  induction n with
  | zero =>
      intro m x
      rw [sumLists_zero, mcloseW_nil]
      change _ = rdT (initT (code f0)) (code m) (coord x 0) (coord x 1) (coord x 2)
      rw [initT, rdT_tabT _ (code_lt m) (coord_lt x 0) (coord_lt x 1) (coord_lt x 2)]
      refine if_congr ?_ rfl rfl
      rw [eq_zero_iff_coord, ne_opp_iff]
      simp only [and_assoc]
  | succ n ih =>
      intro m x
      have hterm : ∀ m' : Move,
          (if m' ≠ opp m then
            rdT (runT (code f0) n) (code m') (coord (x + disp m') 0) (coord (x + disp m') 1)
              (coord (x + disp m') 2) else 0) =
            termF (runT (code f0) n) (code m) (coord x 0) (coord x 1) (coord x 2)
              (code m') := by
        intro m'
        unfold termF
        rw [coord_add_disp0, coord_add_disp1, coord_add_disp2]
        by_cases h : m' = opp m
        · subst h
          simp [code_opp]
        · have h' : code m' ≠ oppN (code m) := (ne_opp_iff m m').mp h
          simp [h, h']
      rw [sumLists_succ]
      simp only [mcloseW_cons, sumLists_ite, ih, hterm]
      rw [sum_code (termF (runT (code f0) n) (code m) (coord x 0) (coord x 1) (coord x 2))]
      change _ = rdT (tabT (stepF (runT (code f0) n))) (code m) (coord x 0) (coord x 1)
        (coord x 2)
      rw [rdT_tabT _ (code_lt m) (coord_lt x 0) (coord_lt x 1) (coord_lt x 2)]
      rfl

theorem card_site_four : Fintype.card (Site3D M4) = 64 := by
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- **The closed walks with no backtracking on the torus of side four.** Those of `n + 1` steps
number `64` times the number that the table gives. -/
theorem card_closedWalks_four (n : ℕ) : (closedWalks M4 (n + 1)).card = 64 * closedN n := by
  have h : ∀ m : Move, sumLists n (mcloseW (M := M4) m m (disp m)) = startF n (code m) := by
    intro m
    rw [sum_mcloseW_eq_rdT, coord_disp0, coord_disp1, coord_disp2]
    rfl
  rw [card_closedWalks_succ, card_site_four]
  simp only [h]
  rw [sum_code (startF n)]
  rfl

theorem card_closedWalks_four_of {n k v : ℕ} (hk : closedN n = k) (hv : 64 * k = v) :
    (closedWalks M4 (n + 1)).card = v := by
  rw [card_closedWalks_four, hk, hv]

/-- **The numbers of the closed walks with no backtracking on the torus of side four**, of the
even lengths 2 to 30. -/
theorem card_closedWalks_four_values :
    (closedWalks M4 2).card = 0 ∧ (closedWalks M4 4).card = 1920 ∧
      (closedWalks M4 6).card = 30720 ∧ (closedWalks M4 8).card = 762240 ∧
      (closedWalks M4 10).card = 19415040 ∧ (closedWalks M4 12).card = 489893760 ∧
      (closedWalks M4 14).card = 12201154560 ∧ (closedWalks M4 16).card = 305205252480 ∧
      (closedWalks M4 18).card = 7629349601280 ∧
      (closedWalks M4 20).card = 190734443030400 ∧
      (closedWalks M4 22).card = 4768370884147200 ∧
      (closedWalks M4 24).card = 119209302014939520 ∧
      (closedWalks M4 26).card = 2980232151621304320 ∧
      (closedWalks M4 28).card = 74505806682397011840 ∧
      (closedWalks M4 30).card = 1862645147762209904640 := by
  obtain ⟨h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25, h27, h29⟩ :=
    closedN_values
  exact ⟨card_closedWalks_four_of h1 (by norm_num), card_closedWalks_four_of h3 (by norm_num),
    card_closedWalks_four_of h5 (by norm_num), card_closedWalks_four_of h7 (by norm_num),
    card_closedWalks_four_of h9 (by norm_num), card_closedWalks_four_of h11 (by norm_num),
    card_closedWalks_four_of h13 (by norm_num), card_closedWalks_four_of h15 (by norm_num),
    card_closedWalks_four_of h17 (by norm_num), card_closedWalks_four_of h19 (by norm_num),
    card_closedWalks_four_of h21 (by norm_num), card_closedWalks_four_of h23 (by norm_num),
    card_closedWalks_four_of h25 (by norm_num), card_closedWalks_four_of h27 (by norm_num),
    card_closedWalks_four_of h29 (by norm_num)⟩

/-- The parity of the sum of the coordinates of a site of the torus of side four. -/
def parS (x : Site3D M4) : ℕ := (coord x 0 + coord x 1 + coord x 2) % 2

theorem parS_zero : parS (0 : Site3D M4) = 0 := by
  unfold parS
  rw [coord_zero, coord_zero, coord_zero]

/-- Every move changes the parity of the sum of the coordinates. -/
theorem parS_add_disp (x : Site3D M4) (m : Move) : parS (x + disp m) = (parS x + 1) % 2 := by
  have key : ∀ j < 6, ∀ c0 c1 c2 : ℕ,
      (mv 0 j c0 + mv 1 j c1 + mv 2 j c2) % 2 = ((c0 + c1 + c2) % 2 + 1) % 2 := by
    intro j hj c0 c1 c2
    interval_cases j <;> simp [mv] <;> omega
  unfold parS
  rw [coord_add_disp0, coord_add_disp1, coord_add_disp2]
  exact key _ (code_lt m) _ _ _

theorem sum_mcloseW_eq_zero (f0 : Move) (n : ℕ) : ∀ (m : Move) (x : Site3D M4),
    (parS x + n) % 2 = 1 → sumLists n (mcloseW f0 m x) = 0 := by
  induction n with
  | zero =>
      intro m x h
      rw [sumLists_zero, mcloseW_nil]
      have hx : x ≠ 0 := by
        rintro rfl
        rw [parS_zero] at h
        omega
      simp [hx]
  | succ n ih =>
      intro m x h
      rw [sumLists_succ]
      simp only [mcloseW_cons, sumLists_ite]
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      split_ifs
      · refine ih m' (x + disp m') ?_
        rw [parS_add_disp]
        omega
      · rfl

/-- **No closed walk of an odd length on the torus of side four.** -/
theorem card_closedWalks_four_odd {n : ℕ} (hn : n % 2 = 1) : (closedWalks M4 n).card = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h : ∀ m : Move, sumLists k (mcloseW (M := M4) m m (disp m)) = 0 := by
    intro m
    refine sum_mcloseW_eq_zero m k m (disp m) ?_
    have e : parS (disp m : Site3D M4) = 1 := by
      have h1 := parS_add_disp (0 : Site3D M4) m
      rw [zero_add, parS_zero] at h1
      exact h1
    rw [e]
    omega
  rw [card_closedWalks_succ]
  simp only [h, Finset.sum_const_zero, mul_zero]

end SideFour

end

end Aperanton.ClosedWalksOnTheTorus4D
