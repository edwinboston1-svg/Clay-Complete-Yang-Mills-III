/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LayerWithTheSpinOneAtOneLinkSummedOverTheSetsOfTheOtherLinks4D

/-!
# The weights of the closed walks of one bond and of two bonds, by the numbers of the walks
with no backtracking

Namespace `Aperanton.WeightsByTheNumbersOfWalks4D`.

The weights `L1` and `L2` of the module of the two bonds are defined by a recursion on the set
of the links that are left. Here they are bounded by series over the numbers of steps, with
the numbers of the walks with no backtracking of the module of the closed walks.

* `nbCount s0 s n`: the number of the lists of `n` steps after the step `s`, with no
  backtracking, that the step `s0` may follow. `nbCount_succ`, `nbCount_succ_last`: by the first
  step and by the last step; `nbCount_le`: at most `5 ^ n`.
* `countSeries a s0 s n`: the sum over `j ≤ n` of `a j · nbCount s0 s j`; `coef t ν d k j` is
  `t ^ j · ν (k + j) / d`.
* `offLen X p`: the number of the steps of a walk on links off `X`; `OnceOff X p`: every link
  off `X` is met by the walk at most once.
* `L1_le_countSeries`: ONE BOND. For a ceiling `m p ≤ ν (offLen X p)` on the walks with
  `OnceOff X p`, with `ν` not negative and falling: `L1` at a walk that ends with the step `s`,
  for the bond from the first site of `s0`, is at most `countSeries (coef t ν 2 k) s0 s n`, for
  a set of at most `n` links off the walk and off `X`, and `k ≤ offLen X p`.
* `L2_le_countSeries`: TWO BONDS. `L2` is at most the sum of three products of two series: the
  first walk closes and the second closes; the first walk goes on along the second; the first
  walk goes on along the second in the other direction.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.WeightsByTheNumbersOfWalks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk)
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D (stepSrc_stepB stepDst_stepB)

noncomputable section

local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. Steps, and the numbers of the walks with no backtracking between two steps -/

section StepsOnly

variable {M : Fin 3 → ℕ}

theorem closesW_snoc (s0 x : Step M) : ∀ (l : List (Step M)) (s : Step M),
    closesW s0 s (l ++ [x]) = closesW x s l * followsW x s0
  | [], _ => rfl
  | t :: l, s => by
      change followsW s t * closesW s0 t (l ++ [x]) =
        followsW s t * closesW x t l * followsW x s0
      rw [closesW_snoc s0 x l t]
      ring

theorem stepDst_revStep (y : Step M) : stepDst (revStep y) = stepSrc y := by
  rcases y with ⟨l, b⟩
  cases b <;> rfl

theorem stepSrc_revStep (y : Step M) : stepSrc (revStep y) = stepDst y := by
  rcases y with ⟨l, b⟩
  cases b <;> rfl

theorem stepDst_not_stepB {U : Finset (Link3D M)} {c : Site3D M} {f : Link3D M}
    (hf : f ∈ atS U c) : stepDst ((f, !stB c f) : Step M) = c :=
  (stepDst_revStep ((f, stB c f) : Step M)).trans (stepSrc_stepB hf)

theorem stepSrc_not_stepB (c : Site3D M) (f : Link3D M) :
    stepSrc ((f, !stB c f) : Step M) = oth c f :=
  (stepSrc_revStep ((f, stB c f) : Step M)).trans (stepDst_stepB c f)

/-- The mark of a step from a site is at most the weight of the step after a step that ends
there on another link. -/
theorem ind_le_followsW {s s' : Step M} {c : Site3D M} (hsc : stepDst s = c)
    (hne : s.1 ≠ s'.1) : (if stepSrc s' = c then (1 : ℝ) else 0) ≤ (followsW s s' : ℝ) := by
  by_cases h : stepSrc s' = c
  · have hfol : followsW s s' = 1 := by
      rw [followsW_eq_one_iff]
      exact ⟨hsc.trans h.symm, fun h' ↦ hne (congrArg Prod.fst h').symm⟩
    simp only [eq_true h, ↓reduceIte]
    exact le_of_eq (by rw [hfol, Nat.cast_one])
  · simp only [eq_false h, ↓reduceIte]
    exact Nat.cast_nonneg _

end StepsOnly

section Counts

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The number of the lists of `n` steps after the step `s`, with no backtracking, that the
step `s0` may follow. -/
def nbCount (s0 s : Step M) (n : ℕ) : ℕ := sumLists n (closesW s0 s)

theorem nbCount_zero (s0 s : Step M) : nbCount s0 s 0 = followsW s s0 := rfl

/-- The walks by their first step. -/
theorem nbCount_succ (s0 s : Step M) (n : ℕ) :
    nbCount s0 s (n + 1) = ∑ s' : Step M, followsW s s' * nbCount s0 s' n := by
  unfold nbCount
  rw [sumLists_succ]
  exact Finset.sum_congr rfl fun a _ ↦ sumLists_mul_left (followsW s a) n (closesW s0 a)

/-- The sum over the lists of a length by their last member. -/
theorem sumLists_snoc {α : Type*} [Fintype α] : ∀ (n : ℕ) (F : List α → ℕ),
    sumLists (n + 1) F = ∑ x : α, sumLists n fun l ↦ F (l ++ [x])
  | 0, _ => rfl
  | n + 1, F => by
      have h : ∀ a : α, sumLists (n + 1) (fun l ↦ F (a :: l)) =
          ∑ x : α, sumLists n fun l ↦ F (a :: (l ++ [x])) := fun a ↦
        sumLists_snoc n fun l ↦ F (a :: l)
      rw [sumLists_succ, Finset.sum_congr rfl fun a _ ↦ h a, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (sumLists_succ n fun l ↦ F (l ++ [x])).symm

/-- The walks by their last step. -/
theorem nbCount_succ_last (s0 s : Step M) (n : ℕ) :
    nbCount s0 s (n + 1) = ∑ x : Step M, followsW x s0 * nbCount x s n := by
  unfold nbCount
  rw [sumLists_snoc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : (fun l : List (Step M) ↦ closesW s0 s (l ++ [x])) =
      fun l ↦ followsW x s0 * closesW x s l := funext fun l ↦ by
    rw [closesW_snoc]
    exact Nat.mul_comm _ _
  rw [h]
  exact sumLists_mul_left (followsW x s0) n (closesW x s)

/-- At most five steps may follow a step. -/
theorem nbCount_le (s0 s : Step M) (n : ℕ) : nbCount s0 s n ≤ 5 ^ n := by
  have h1 := sum_closesW_eq s0 n (stepSrc s) (moveOf s)
  rw [stepAt_stepSrc] at h1
  have h2 : sumLists n (pathW s0 (stepSrc s) (moveOf s)) =
      sumLists n (mcloseW (moveOf s0) (moveOf s)
        (stepSrc s + disp (moveOf s) - stepSrc s0)) := by
    refine sumLists_congr fun ms ↦ ?_
    have h3 := pathW_stepAt (stepSrc s0) (moveOf s0) ms (stepSrc s) (moveOf s)
    rw [stepAt_stepSrc] at h3
    exact h3
  unfold nbCount
  rw [h1, h2]
  exact sumLists_mcloseW_le _ n _ _

end Counts

/-! ## Section 2. Series over the numbers of steps -/

section Series

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The sum over `j ≤ n` of `a j` times the number of the walks of `j` steps. -/
def countSeries (a : ℕ → ℝ) (s0 s : Step M) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), a j * (nbCount s0 s j : ℝ)

theorem countSeries_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (s0 s : Step M) (n : ℕ) :
    0 ≤ countSeries a s0 s n :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (Nat.cast_nonneg _)

theorem countSeries_congr {a b : ℕ → ℝ} (h : ∀ j, a j = b j) (s0 s : Step M) (n : ℕ) :
    countSeries a s0 s n = countSeries b s0 s n := by
  rw [funext h]

theorem countSeries_const_mul (c : ℝ) (a : ℕ → ℝ) (s0 s : Step M) (n : ℕ) :
    countSeries (fun j ↦ c * a j) s0 s n = c * countSeries a s0 s n := by
  unfold countSeries
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc c (a j) _

theorem countSeries_zero (a : ℕ → ℝ) (s0 s : Step M) :
    countSeries a s0 s 0 = a 0 * (followsW s s0 : ℝ) := by
  have h : countSeries a s0 s 0 = a 0 * (nbCount s0 s 0 : ℝ) := by
    unfold countSeries
    exact Finset.sum_range_one fun j ↦ a j * (nbCount s0 s j : ℝ)
  rw [h, nbCount_zero]

/-- A series by the first step of the walks. -/
theorem countSeries_succ (a : ℕ → ℝ) (s0 s : Step M) (n : ℕ) :
    countSeries a s0 s (n + 1) = a 0 * (followsW s s0 : ℝ) +
      ∑ s' : Step M, (followsW s s' : ℝ) * countSeries (fun j ↦ a (j + 1)) s0 s' n := by
  have h : ∀ j : ℕ, a (j + 1) * (nbCount s0 s (j + 1) : ℝ) =
      ∑ s' : Step M, (followsW s s' : ℝ) * (a (j + 1) * (nbCount s0 s' j : ℝ)) := by
    intro j
    rw [nbCount_succ, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Nat.cast_mul]
    ring
  have h0 : countSeries a s0 s (n + 1) =
      ∑ j ∈ Finset.range (n + 1), a (j + 1) * (nbCount s0 s (j + 1) : ℝ) +
        a 0 * (nbCount s0 s 0 : ℝ) := by
    unfold countSeries
    exact Finset.sum_range_succ' (fun j ↦ a j * (nbCount s0 s j : ℝ)) (n + 1)
  rw [h0, Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_comm, nbCount_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  unfold countSeries
  rw [Finset.mul_sum]

/-- The coefficient of the walks of `j` more steps: `t ^ j` times the ceiling at `k + j`
over `d`. -/
def coef (t : ℝ) (ν : ℕ → ℝ) (d : ℝ) (k j : ℕ) : ℝ := t ^ j * (ν (k + j) / d)

theorem coef_zero (t : ℝ) (ν : ℕ → ℝ) (d : ℝ) (k : ℕ) : coef t ν d k 0 = ν k / d := by
  unfold coef
  rw [pow_zero, one_mul, Nat.add_zero]

theorem coef_nonneg {t : ℝ} (ht : 0 ≤ t) {ν : ℕ → ℝ} (hν0 : ∀ k, 0 ≤ ν k) (d : ℝ)
    (hd : 0 ≤ d) (k j : ℕ) : 0 ≤ coef t ν d k j :=
  mul_nonneg (pow_nonneg ht j) (div_nonneg (hν0 _) hd)

/-- A series with the ceilings by the first step of the walks. -/
theorem countSeries_coef_succ (t : ℝ) (ν : ℕ → ℝ) (d : ℝ) (k : ℕ) (s0 s : Step M) (n : ℕ) :
    countSeries (coef t ν d k) s0 s (n + 1) = ν k / d * (followsW s s0 : ℝ) +
      t * ∑ s' : Step M, (followsW s s' : ℝ) * countSeries (coef t ν d (k + 1)) s0 s' n := by
  have hshift : (fun j ↦ coef t ν d k (j + 1)) = fun j ↦ t * coef t ν d (k + 1) j := by
    funext j
    unfold coef
    rw [show k + (j + 1) = k + 1 + j by omega]
    ring
  rw [countSeries_succ, hshift, coef_zero]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [countSeries_const_mul]
  ring

/-- A series with falling ceilings is at most its first ceiling times the series with no
ceiling. -/
theorem countSeries_coef_le {t : ℝ} (ht : 0 ≤ t) {ν : ℕ → ℝ}
    (hνa : ∀ k k', k ≤ k' → ν k' ≤ ν k) (d : ℝ) (hd : 0 ≤ d) (k : ℕ) (s0 s : Step M)
    (n : ℕ) :
    countSeries (coef t ν d k) s0 s n ≤ ν k / d * countSeries (fun j ↦ t ^ j) s0 s n := by
  unfold countSeries
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : ν (k + j) / d ≤ ν k / d :=
    div_le_div_of_nonneg_right (hνa k (k + j) (Nat.le_add_right k j)) hd
  have h2 : 0 ≤ t ^ j * (nbCount s0 s j : ℝ) :=
    mul_nonneg (pow_nonneg ht j) (Nat.cast_nonneg _)
  have e : coef t ν d k j * (nbCount s0 s j : ℝ) =
      ν (k + j) / d * (t ^ j * (nbCount s0 s j : ℝ)) := by
    unfold coef
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 h2

end Series

/-! ## Section 3. The steps along the links of a set at a site -/

section StepsAtASite

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The steps from a site along the links of a set are among the steps that may follow a step
that ends at the site on a link off the set. -/
theorem sum_atS_le_sum_follows {U : Finset (Link3D M)} {c : Site3D M} {s : Step M}
    (hs : stepDst s = c) (hsU : s.1 ∉ U) (G : Step M → ℝ) (hG : ∀ s', 0 ≤ G s') :
    ∑ f ∈ atS U c, G (f, stB c f) ≤ ∑ s' : Step M, (followsW s s' : ℝ) * G s' := by
  have hinj : ∀ x ∈ atS U c, ∀ y ∈ atS U c,
      ((x, stB c x) : Step M) = (y, stB c y) → x = y := fun x _ y _ h ↦ congrArg Prod.fst h
  have h1 : ∑ f ∈ atS U c, G (f, stB c f) =
      ∑ s' ∈ (atS U c).image fun f ↦ ((f, stB c f) : Step M), G s' :=
    (Finset.sum_image hinj).symm
  have h2 : ∀ s' ∈ (atS U c).image fun f ↦ ((f, stB c f) : Step M),
      G s' = (followsW s s' : ℝ) * G s' := by
    intro s' hs'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs'
    have hfol : followsW s ((f, stB c f) : Step M) = 1 := by
      rw [followsW_eq_one_iff]
      refine ⟨hs.trans (stepSrc_stepB hf).symm, fun h ↦ hsU ?_⟩
      have h3 : f = s.1 := congrArg Prod.fst h
      rw [← h3]
      exact mem_of_mem_atS hf
    rw [hfol, Nat.cast_one, one_mul]
  rw [h1, Finset.sum_congr rfl h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s' _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hG s')

/-- The steps to a site along the links of a set are among the steps that a step from the site
on a link off the set may follow. -/
theorem sum_atS_le_sum_follows_in {U : Finset (Link3D M)} {c : Site3D M} {s : Step M}
    (hs : stepSrc s = c) (hsU : s.1 ∉ U) (G : Step M → ℝ) (hG : ∀ x, 0 ≤ G x) :
    ∑ f ∈ atS U c, G (f, !stB c f) ≤ ∑ x : Step M, (followsW x s : ℝ) * G x := by
  have hinj : ∀ x ∈ atS U c, ∀ y ∈ atS U c,
      ((x, !stB c x) : Step M) = (y, !stB c y) → x = y := fun x _ y _ h ↦ congrArg Prod.fst h
  have h1 : ∑ f ∈ atS U c, G (f, !stB c f) =
      ∑ x ∈ (atS U c).image fun f ↦ ((f, !stB c f) : Step M), G x :=
    (Finset.sum_image hinj).symm
  have h2 : ∀ x ∈ (atS U c).image fun f ↦ ((f, !stB c f) : Step M),
      G x = (followsW x s : ℝ) * G x := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    have hfol : followsW ((f, !stB c f) : Step M) s = 1 := by
      rw [followsW_eq_one_iff]
      refine ⟨(stepDst_not_stepB hf).trans hs.symm, fun h ↦ hsU ?_⟩
      have h3 : s.1 = f := congrArg Prod.fst h
      rw [h3]
      exact mem_of_mem_atS hf
    rw [hfol, Nat.cast_one, one_mul]
  rw [h1, Finset.sum_congr rfl h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hG x)

end StepsAtASite

/-! ## Section 4. The links of a walk off a set -/

section OffASet

variable {M : Fin 3 → ℕ}

/-- The number of the steps of a walk on links that are not in `X`. -/
def offLen (X : Finset (Link3D M)) (p : List (Step M)) : ℕ :=
  ((p.map Prod.fst).filter fun x ↦ x ∉ X).length

/-- Every link that is not in `X` is met by the walk at most once. -/
def OnceOff (X : Finset (Link3D M)) (p : List (Step M)) : Prop :=
  ∀ x, x ∉ X → (p.map Prod.fst).count x ≤ 1

theorem offLen_append (X : Finset (Link3D M)) (p q : List (Step M)) :
    offLen X (p ++ q) = offLen X p + offLen X q := by
  unfold offLen
  rw [List.map_append, List.filter_append, List.length_append]

theorem offLen_single {X : Finset (Link3D M)} {s : Step M} (h : s.1 ∉ X) :
    offLen X [s] = 1 := by
  unfold offLen
  simp [h]

theorem offLen_revWalk (X : Finset (Link3D M)) (p : List (Step M)) :
    offLen X (revWalk p) = offLen X p := by
  unfold offLen
  rw [map_fst_revWalk, List.filter_reverse, List.length_reverse]

theorem onceOff_of_nodup {X : Finset (Link3D M)} {p : List (Step M)}
    (h : (p.map Prod.fst).Nodup) : OnceOff X p :=
  fun x _ ↦ List.nodup_iff_count_le_one.mp h x

/-- A step on a link that the walk does not hold, put into the walk. -/
theorem onceOff_insert {X : Finset (Link3D M)} {p q : List (Step M)} {s : Step M}
    (h : OnceOff X (p ++ q)) (hp : s.1 ∉ p.map Prod.fst) (hq : s.1 ∉ q.map Prod.fst) :
    OnceOff X (p ++ [s] ++ q) := by
  intro x hx
  have h0 := h x hx
  rw [List.map_append, List.count_append] at h0
  rw [List.map_append, List.map_append, List.count_append, List.count_append]
  by_cases hxs : x = s.1
  · have h1 : ([s].map Prod.fst).count x ≤ 1 := by
      rw [hxs]
      exact le_of_eq (by simp)
    rw [hxs] at h0 ⊢
    rw [List.count_eq_zero.mpr hp, List.count_eq_zero.mpr hq]
    rw [hxs] at h1
    omega
  · have h1 : ([s].map Prod.fst).count x = 0 :=
      List.count_eq_zero.mpr fun hmem ↦ hxs (List.mem_singleton.mp hmem)
    omega

theorem onceOff_snoc {X : Finset (Link3D M)} {p : List (Step M)} {s : Step M}
    (h : OnceOff X p) (hp : s.1 ∉ p.map Prod.fst) : OnceOff X (p ++ [s]) := by
  have h' : OnceOff X (p ++ []) := by
    rw [List.append_nil]
    exact h
  have h2 := onceOff_insert h' hp (by simp)
  rw [List.append_nil] at h2
  exact h2

/-- Two walks that share no link off `X`. -/
theorem onceOff_append {X : Finset (Link3D M)} {p q : List (Step M)} (hp : OnceOff X p)
    (hq : OnceOff X q) (hd : ∀ x ∈ p.map Prod.fst, x ∉ X → x ∉ q.map Prod.fst) :
    OnceOff X (p ++ q) := by
  intro x hx
  rw [List.map_append, List.count_append]
  have h1 := hp x hx
  have h2 := hq x hx
  by_cases hxp : x ∈ p.map Prod.fst
  · rw [List.count_eq_zero.mpr (hd x hxp hx)]
    omega
  · rw [List.count_eq_zero.mpr hxp]
    omega

theorem onceOff_revWalk {X : Finset (Link3D M)} {p : List (Step M)} (h : OnceOff X p) :
    OnceOff X (revWalk p) := by
  intro x hx
  rw [map_fst_revWalk, List.count_reverse]
  exact h x hx

/-- The term of a walk that closes. -/
theorem close_le {ν : ℕ → ℝ} (hν0 : ∀ k, 0 ≤ ν k) (hνa : ∀ k k', k ≤ k' → ν k' ≤ ν k)
    {X : Finset (Link3D M)} {m : List (Step M) → ℝ}
    (hmν : ∀ p, OnceOff X p → m p ≤ ν (offLen X p)) {s0 s : Step M} {c : Site3D M}
    {p : List (Step M)} {k : ℕ} (hsc : stepDst s = c) (hss0 : s.1 ≠ s0.1)
    (hon : OnceOff X p) (hk : k ≤ offLen X p) :
    (if c = stepSrc s0 then m p / 2 else 0) ≤ ν k / 2 * (followsW s s0 : ℝ) := by
  by_cases hca : c = stepSrc s0
  · have hfol : followsW s s0 = 1 := by
      rw [followsW_eq_one_iff]
      exact ⟨hsc.trans hca, fun h ↦ hss0 (congrArg Prod.fst h).symm⟩
    have h1 := (hmν p hon).trans (hνa k (offLen X p) hk)
    simp only [eq_true hca, ↓reduceIte]
    rw [hfol, Nat.cast_one, mul_one]
    linarith
  · simp only [eq_false hca, ↓reduceIte]
    exact mul_nonneg (div_nonneg (hν0 k) (by norm_num)) (Nat.cast_nonneg _)

/-- The term of the first walk that closes, with its mark. -/
theorem ind_mul_le {ν : ℕ → ℝ} (hν0 : ∀ k, 0 ≤ ν k) (hνa : ∀ k k', k ≤ k' → ν k' ≤ ν k)
    {X : Finset (Link3D M)} {m : List (Step M) → ℝ}
    (hmν : ∀ p, OnceOff X p → m p ≤ ν (offLen X p)) {s0 s : Step M} {c : Site3D M}
    {p : List (Step M)} {k : ℕ} (hsc : stepDst s = c) (hss0 : s.1 ≠ s0.1)
    (hon : OnceOff X p) (hk : k ≤ offLen X p) :
    (if c = stepSrc s0 then (1 : ℝ) else 0) * (m p / 2) ≤ ν k / 2 * (followsW s s0 : ℝ) := by
  rw [← ite_eq_ind_mul]
  exact close_le hν0 hνa hmν hsc hss0 hon hk

end OffASet

/-! ## Section 5. One bond -/

section OneBond

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **One bond by the numbers of the walks.** -/
theorem L1_le_countSeries {t : ℝ} (ht : 0 ≤ t) (ν : ℕ → ℝ) (hν0 : ∀ k, 0 ≤ ν k)
    (hνa : ∀ k k', k ≤ k' → ν k' ≤ ν k) (X : Finset (Link3D M)) (m : List (Step M) → ℝ)
    (hmν : ∀ p, OnceOff X p → m p ≤ ν (offLen X p)) (s0 : Step M) :
    ∀ n : ℕ, ∀ (U : Finset (Link3D M)) (c : Site3D M) (p : List (Step M)) (s : Step M)
      (k : ℕ), U.card ≤ n → s0.1 ∉ U → stepDst s = c → s.1 ∉ U → s.1 ≠ s0.1 →
      (∀ x ∈ p.map Prod.fst, x ∉ U) → (∀ x ∈ U, x ∉ X) → OnceOff X p → k ≤ offLen X p →
      L1 t m (stepSrc s0) U c p ≤ countSeries (coef t ν 2 k) s0 s n := by
  intro n
  induction n with
  | zero =>
    intro U c p s k hU hs0U hsc hsU hss0 hpU hUX hon hk
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    subst hU0
    have hat : atS (∅ : Finset (Link3D M)) c = ∅ := by
      unfold atS
      exact Finset.filter_empty _
    rw [L1_eq, hat, Finset.sum_empty, mul_zero, add_zero, countSeries_zero, coef_zero]
    exact close_le hν0 hνa hmν hsc hss0 hon hk
  | succ n ih =>
    intro U c p s k hU hs0U hsc hsU hss0 hpU hUX hon hk
    have hclose : (if c = stepSrc s0 then m p / 2 else 0) ≤ ν k / 2 * (followsW s s0 : ℝ) :=
      close_le hν0 hνa hmν hsc hss0 hon hk
    have hstep : ∀ f ∈ atS U c,
        L1 t m (stepSrc s0) (U.erase f) (oth c f) (p ++ [(f, stB c f)]) ≤
          countSeries (coef t ν 2 (k + 1)) s0 (f, stB c f) n := by
      intro f hf
      have hfU : f ∈ U := mem_of_mem_atS hf
      have hfp : f ∉ p.map Prod.fst := fun h ↦ hpU f h hfU
      refine ih (U.erase f) (oth c f) (p ++ [(f, stB c f)]) (f, stB c f) (k + 1)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have h1 := Finset.card_erase_add_one hfU
        omega
      · exact fun h ↦ hs0U (Finset.mem_of_mem_erase h)
      · exact stepDst_stepB c f
      · exact Finset.notMem_erase f U
      · intro h
        have hf0 : f = s0.1 := h
        exact hs0U (hf0 ▸ hfU)
      · intro x hx
        rcases mem_map_fst_snoc hx with hx | hx
        · exact fun h ↦ hpU x hx (Finset.mem_of_mem_erase h)
        · rw [hx]
          exact Finset.notMem_erase f U
      · exact fun x hx ↦ hUX x (Finset.mem_of_mem_erase hx)
      · exact onceOff_snoc hon hfp
      · rw [offLen_append, offLen_single (X := X) (s := (f, stB c f)) (hUX f hfU)]
        omega
    have hG : ∀ s' : Step M, 0 ≤ countSeries (coef t ν 2 (k + 1)) s0 s' n := fun s' ↦
      countSeries_nonneg (coef_nonneg ht hν0 2 (by norm_num) (k + 1)) s0 s' n
    have hsum : ∑ f ∈ atS U c,
        L1 t m (stepSrc s0) (U.erase f) (oth c f) (p ++ [(f, stB c f)]) ≤
          ∑ s' : Step M, (followsW s s' : ℝ) * countSeries (coef t ν 2 (k + 1)) s0 s' n :=
      (Finset.sum_le_sum hstep).trans (sum_atS_le_sum_follows hsc hsU _ hG)
    rw [L1_eq, countSeries_coef_succ]
    exact add_le_add hclose (mul_le_mul_of_nonneg_left hsum ht)

end OneBond

/-! ## Section 6. Two bonds -/

section TwoBonds

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The three terms of a walk of the first bond: it closes, it goes on along the second bond,
or it goes on along the second bond in the other direction. -/
theorem node_le {t : ℝ} (ht : 0 ≤ t) (ν : ℕ → ℝ) (hν0 : ∀ k, 0 ≤ ν k)
    (hνa : ∀ k k', k ≤ k' → ν k' ≤ ν k) (X D : Finset (Link3D M))
    (m m1 : List (Step M) → ℝ) (hm0 : ∀ p, 0 ≤ m p)
    (hmν : ∀ p, OnceOff X p → m p ≤ ν (offLen X p))
    (hm1ν : ∀ p, OnceOff D p → m1 p ≤ ν (offLen D p))
    (s0 z0 z : Step M) (p₂ : List (Step M)) (N k₂ : ℕ)
    (hz : z.1 ≠ z0.1) (hzs0 : z.1 ≠ s0.1) (hz0s0 : z0.1 ≠ s0.1)
    (hon₂ : OnceOff X p₂) (hk₂ : k₂ ≤ offLen X p₂)
    (β₂ Pf Pb : ℝ) (hβ₂ : β₂ = countSeries (coef t ν 2 k₂) z0 z N)
    (hPf : Pf = countSeries (fun j ↦ t ^ j) s0 z N)
    (hPb : Pb = countSeries (fun j ↦ t ^ j) s0 (revStep z0) N)
    (U : Finset (Link3D M)) (c : Site3D M) (p : List (Step M)) (s : Step M) (k₁ k₃ : ℕ)
    (hUN : U.card ≤ N) (hs0U : s0.1 ∉ U) (hz0U : z0.1 ∉ U) (hzU : z.1 ∉ U)
    (hsc : stepDst s = c) (hss0 : s.1 ≠ s0.1) (hsz0 : s.1 ≠ z0.1) (hsz : s.1 ≠ z.1)
    (hpU : ∀ x ∈ p.map Prod.fst, x ∉ U) (hp₂U : ∀ x ∈ p₂.map Prod.fst, x ∉ U)
    (hUX : ∀ x ∈ U, x ∉ X) (honD : OnceOff D p) (hk₁ : k₁ ≤ offLen D p)
    (honf : OnceOff X (p ++ p₂)) (honb : OnceOff X (p ++ revWalk p₂))
    (hk₃ : k₃ ≤ offLen X p + offLen X p₂) :
    (if c = stepSrc s0 then 1 else 0) * (m1 p / 2 * L1 t m (stepSrc z0) U (stepDst z) p₂) +
        (if stepSrc z0 = c then 1 else 0) *
          (1 / 2 * L1 t m (stepSrc s0) U (stepDst z) (p ++ p₂)) +
        (if stepDst z = c then 1 else 0) *
          (1 / 2 * L1 t m (stepSrc s0) U (stepSrc z0) (p ++ revWalk p₂)) ≤
      ν k₁ / 2 * (followsW s s0 : ℝ) * β₂ + ν k₃ / 4 * (followsW s z0 : ℝ) * Pf +
        ν k₃ / 4 * (followsW s (revStep z) : ℝ) * Pb := by
  -- the second bond closes
  have h1 : L1 t m (stepSrc z0) U (stepDst z) p₂ ≤ β₂ := by
    rw [hβ₂]
    exact L1_le_countSeries ht ν hν0 hνa X m hmν z0 N U (stepDst z) p₂ z k₂ hUN hz0U rfl hzU
      hz hp₂U hUX hon₂ hk₂
  have h10 : 0 ≤ L1 t m (stepSrc z0) U (stepDst z) p₂ := L1_nonneg ht hm0 _ _ U rfl _ _
  have hI1 : (if c = stepSrc s0 then (1 : ℝ) else 0) * (m1 p / 2) ≤
      ν k₁ / 2 * (followsW s s0 : ℝ) := ind_mul_le hν0 hνa hm1ν hsc hss0 honD hk₁
  -- the first bond goes on along the second
  have h2 : L1 t m (stepSrc s0) U (stepDst z) (p ++ p₂) ≤ ν k₃ / 2 * Pf := by
    rw [hPf]
    refine (L1_le_countSeries ht ν hν0 hνa X m hmν s0 N U (stepDst z) (p ++ p₂) z k₃ hUN
      hs0U rfl hzU hzs0 ?_ hUX honf ?_).trans
      (countSeries_coef_le ht hνa 2 (by norm_num) k₃ s0 z N)
    · intro x hx
      rcases mem_map_fst_append hx with hx | hx
      · exact hpU x hx
      · exact hp₂U x hx
    · rw [offLen_append]
      exact hk₃
  have h20 : 0 ≤ L1 t m (stepSrc s0) U (stepDst z) (p ++ p₂) :=
    L1_nonneg ht hm0 _ _ U rfl _ _
  have hI2 : (if stepSrc z0 = c then (1 : ℝ) else 0) ≤ (followsW s z0 : ℝ) :=
    ind_le_followsW hsc hsz0
  -- the first bond goes on along the second in the other direction
  have h3 : L1 t m (stepSrc s0) U (stepSrc z0) (p ++ revWalk p₂) ≤ ν k₃ / 2 * Pb := by
    rw [hPb]
    refine (L1_le_countSeries ht ν hν0 hνa X m hmν s0 N U (stepSrc z0) (p ++ revWalk p₂)
      (revStep z0) k₃ hUN hs0U (stepDst_revStep z0) hz0U hz0s0 ?_ hUX honb ?_).trans
      (countSeries_coef_le ht hνa 2 (by norm_num) k₃ s0 (revStep z0) N)
    · intro x hx
      rcases mem_map_fst_append hx with hx | hx
      · exact hpU x hx
      · exact hp₂U x ((mem_map_fst_revWalk p₂ x).mp hx)
    · rw [offLen_append, offLen_revWalk]
      exact hk₃
  have h30 : 0 ≤ L1 t m (stepSrc s0) U (stepSrc z0) (p ++ revWalk p₂) :=
    L1_nonneg ht hm0 _ _ U rfl _ _
  have hI3 : (if stepDst z = c then (1 : ℝ) else 0) ≤ (followsW s (revStep z) : ℝ) := by
    have h := ind_le_followsW (s' := revStep z) hsc hsz
    rw [stepSrc_revStep] at h
    exact h
  have hf0 : (0 : ℝ) ≤ (followsW s s0 : ℝ) := Nat.cast_nonneg _
  have hf1 : (0 : ℝ) ≤ (followsW s z0 : ℝ) := Nat.cast_nonneg _
  have hf2 : (0 : ℝ) ≤ (followsW s (revStep z) : ℝ) := Nat.cast_nonneg _
  have t1 : (if c = stepSrc s0 then (1 : ℝ) else 0) *
      (m1 p / 2 * L1 t m (stepSrc z0) U (stepDst z) p₂) ≤
        ν k₁ / 2 * (followsW s s0 : ℝ) * β₂ := by
    rw [← mul_assoc]
    exact mul_le_mul hI1 h1 h10 (mul_nonneg (div_nonneg (hν0 k₁) (by norm_num)) hf0)
  have t2 : (if stepSrc z0 = c then (1 : ℝ) else 0) *
      (1 / 2 * L1 t m (stepSrc s0) U (stepDst z) (p ++ p₂)) ≤
        ν k₃ / 4 * (followsW s z0 : ℝ) * Pf := by
    have h := mul_le_mul hI2 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (mul_nonneg (by norm_num) h20) hf1
    calc (if stepSrc z0 = c then (1 : ℝ) else 0) *
          (1 / 2 * L1 t m (stepSrc s0) U (stepDst z) (p ++ p₂))
        ≤ (followsW s z0 : ℝ) * (1 / 2 * (ν k₃ / 2 * Pf)) := h
      _ = ν k₃ / 4 * (followsW s z0 : ℝ) * Pf := by ring
  have t3 : (if stepDst z = c then (1 : ℝ) else 0) *
      (1 / 2 * L1 t m (stepSrc s0) U (stepSrc z0) (p ++ revWalk p₂)) ≤
        ν k₃ / 4 * (followsW s (revStep z) : ℝ) * Pb := by
    have h := mul_le_mul hI3 (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (mul_nonneg (by norm_num) h30) hf2
    calc (if stepDst z = c then (1 : ℝ) else 0) *
          (1 / 2 * L1 t m (stepSrc s0) U (stepSrc z0) (p ++ revWalk p₂))
        ≤ (followsW s (revStep z) : ℝ) * (1 / 2 * (ν k₃ / 2 * Pb)) := h
      _ = ν k₃ / 4 * (followsW s (revStep z) : ℝ) * Pb := by ring
  exact add_le_add (add_le_add t1 t2) t3

/-- **Two bonds by the numbers of the walks.** -/
theorem L2_le_countSeries {t : ℝ} (ht : 0 ≤ t) (ν : ℕ → ℝ) (hν0 : ∀ k, 0 ≤ ν k)
    (hνa : ∀ k k', k ≤ k' → ν k' ≤ ν k) (X D : Finset (Link3D M))
    (m m1 : List (Step M) → ℝ) (hm0 : ∀ p, 0 ≤ m p)
    (hmν : ∀ p, OnceOff X p → m p ≤ ν (offLen X p))
    (hm1ν : ∀ p, OnceOff D p → m1 p ≤ ν (offLen D p))
    (s0 z0 z : Step M) (p₂ : List (Step M)) (N k₂ : ℕ)
    (hz : z.1 ≠ z0.1) (hzs0 : z.1 ≠ s0.1) (hz0s0 : z0.1 ≠ s0.1)
    (hon₂ : OnceOff X p₂) (hk₂ : k₂ ≤ offLen X p₂)
    (β₂ Pf Pb : ℝ) (hβ₂ : β₂ = countSeries (coef t ν 2 k₂) z0 z N)
    (hPf : Pf = countSeries (fun j ↦ t ^ j) s0 z N)
    (hPb : Pb = countSeries (fun j ↦ t ^ j) s0 (revStep z0) N) :
    ∀ n : ℕ, n ≤ N → ∀ (U : Finset (Link3D M)) (c : Site3D M) (p : List (Step M))
      (s : Step M) (k₁ k₃ : ℕ),
      U.card ≤ n → s0.1 ∉ U → z0.1 ∉ U → z.1 ∉ U → stepDst s = c → s.1 ∉ U →
      s.1 ≠ s0.1 → s.1 ≠ z0.1 → s.1 ≠ z.1 →
      (∀ x ∈ p.map Prod.fst, x ∉ U) → (∀ x ∈ p₂.map Prod.fst, x ∉ U) →
      (∀ x ∈ U, x ∉ X) → (∀ x ∈ U, x ∉ D) →
      OnceOff D p → k₁ ≤ offLen D p →
      OnceOff X (p ++ p₂) → OnceOff X (p ++ revWalk p₂) → k₃ ≤ offLen X p + offLen X p₂ →
      L2 t m m1 (stepSrc z0) (stepDst z) p₂ (stepSrc s0) U c p ≤
        countSeries (coef t ν 2 k₁) s0 s n * β₂ +
          countSeries (coef t ν 4 k₃) z0 s n * Pf +
          countSeries (coef t ν 4 k₃) (revStep z) s n * Pb := by
  have hβ0 : 0 ≤ β₂ := by
    rw [hβ₂]
    exact countSeries_nonneg (coef_nonneg ht hν0 2 (by norm_num) k₂) z0 z N
  have hPf0 : 0 ≤ Pf := by
    rw [hPf]
    exact countSeries_nonneg (fun j ↦ pow_nonneg ht j) s0 z N
  have hPb0 : 0 ≤ Pb := by
    rw [hPb]
    exact countSeries_nonneg (fun j ↦ pow_nonneg ht j) s0 (revStep z0) N
  intro n
  induction n with
  | zero =>
    intro hnN U c p s k₁ k₃ hU hs0U hz0U hzU hsc hsU hss0 hsz0 hsz hpU hp₂U hUX hUD honD hk₁
      honf honb hk₃
    have hnd := node_le ht ν hν0 hνa X D m m1 hm0 hmν hm1ν s0 z0 z p₂ N k₂ hz hzs0 hz0s0
      hon₂ hk₂ β₂ Pf Pb hβ₂ hPf hPb U c p s k₁ k₃ (hU.trans hnN) hs0U hz0U hzU hsc hss0 hsz0
      hsz hpU hp₂U hUX honD hk₁ honf honb hk₃
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    subst hU0
    have hat : atS (∅ : Finset (Link3D M)) c = ∅ := by
      unfold atS
      exact Finset.filter_empty _
    rw [L2_eq, hat, Finset.sum_empty, mul_zero, add_zero, countSeries_zero, countSeries_zero,
      countSeries_zero, coef_zero, coef_zero]
    exact hnd
  | succ n ih =>
    intro hnN U c p s k₁ k₃ hU hs0U hz0U hzU hsc hsU hss0 hsz0 hsz hpU hp₂U hUX hUD honD hk₁
      honf honb hk₃
    have hnN' : n ≤ N := Nat.le_of_succ_le hnN
    have hnd := node_le ht ν hν0 hνa X D m m1 hm0 hmν hm1ν s0 z0 z p₂ N k₂ hz hzs0 hz0s0
      hon₂ hk₂ β₂ Pf Pb hβ₂ hPf hPb U c p s k₁ k₃ (hU.trans hnN) hs0U hz0U hzU hsc hss0 hsz0
      hsz hpU hp₂U hUX honD hk₁ honf honb hk₃
    have hstep : ∀ f ∈ atS U c,
        L2 t m m1 (stepSrc z0) (stepDst z) p₂ (stepSrc s0) (U.erase f) (oth c f)
            (p ++ [(f, stB c f)]) ≤
          countSeries (coef t ν 2 (k₁ + 1)) s0 (f, stB c f) n * β₂ +
            countSeries (coef t ν 4 (k₃ + 1)) z0 (f, stB c f) n * Pf +
            countSeries (coef t ν 4 (k₃ + 1)) (revStep z) (f, stB c f) n * Pb := by
      intro f hf
      have hfU : f ∈ U := mem_of_mem_atS hf
      have hfp : f ∉ p.map Prod.fst := fun h ↦ hpU f h hfU
      have hfp₂ : f ∉ p₂.map Prod.fst := fun h ↦ hp₂U f h hfU
      have hfr : f ∉ (revWalk p₂).map Prod.fst := fun h ↦
        hfp₂ ((mem_map_fst_revWalk p₂ f).mp h)
      refine ih hnN' (U.erase f) (oth c f) (p ++ [(f, stB c f)]) (f, stB c f) (k₁ + 1)
        (k₃ + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have h1 := Finset.card_erase_add_one hfU
        omega
      · exact fun h ↦ hs0U (Finset.mem_of_mem_erase h)
      · exact fun h ↦ hz0U (Finset.mem_of_mem_erase h)
      · exact fun h ↦ hzU (Finset.mem_of_mem_erase h)
      · exact stepDst_stepB c f
      · exact Finset.notMem_erase f U
      · intro h
        have hf0 : f = s0.1 := h
        exact hs0U (hf0 ▸ hfU)
      · intro h
        have hf0 : f = z0.1 := h
        exact hz0U (hf0 ▸ hfU)
      · intro h
        have hf0 : f = z.1 := h
        exact hzU (hf0 ▸ hfU)
      · intro x hx
        rcases mem_map_fst_snoc hx with hx | hx
        · exact fun h ↦ hpU x hx (Finset.mem_of_mem_erase h)
        · rw [hx]
          exact Finset.notMem_erase f U
      · exact fun x hx h ↦ hp₂U x hx (Finset.mem_of_mem_erase h)
      · exact fun x hx ↦ hUX x (Finset.mem_of_mem_erase hx)
      · exact fun x hx ↦ hUD x (Finset.mem_of_mem_erase hx)
      · exact onceOff_snoc honD hfp
      · rw [offLen_append, offLen_single (X := D) (s := (f, stB c f)) (hUD f hfU)]
        omega
      · exact onceOff_insert honf hfp hfp₂
      · exact onceOff_insert honb hfp hfr
      · rw [offLen_append, offLen_single (X := X) (s := (f, stB c f)) (hUX f hfU)]
        omega
    have hG : ∀ s' : Step M, 0 ≤ countSeries (coef t ν 2 (k₁ + 1)) s0 s' n * β₂ +
        countSeries (coef t ν 4 (k₃ + 1)) z0 s' n * Pf +
        countSeries (coef t ν 4 (k₃ + 1)) (revStep z) s' n * Pb := fun s' ↦
      add_nonneg (add_nonneg
        (mul_nonneg (countSeries_nonneg (coef_nonneg ht hν0 2 (by norm_num) _) _ _ _) hβ0)
        (mul_nonneg (countSeries_nonneg (coef_nonneg ht hν0 4 (by norm_num) _) _ _ _) hPf0))
        (mul_nonneg (countSeries_nonneg (coef_nonneg ht hν0 4 (by norm_num) _) _ _ _) hPb0)
    have hsum := (Finset.sum_le_sum hstep).trans (sum_atS_le_sum_follows hsc hsU _ hG)
    have hsplit : ∑ s' : Step M, (followsW s s' : ℝ) *
          (countSeries (coef t ν 2 (k₁ + 1)) s0 s' n * β₂ +
            countSeries (coef t ν 4 (k₃ + 1)) z0 s' n * Pf +
            countSeries (coef t ν 4 (k₃ + 1)) (revStep z) s' n * Pb) =
        (∑ s' : Step M, (followsW s s' : ℝ) *
            countSeries (coef t ν 2 (k₁ + 1)) s0 s' n) * β₂ +
          (∑ s' : Step M, (followsW s s' : ℝ) *
            countSeries (coef t ν 4 (k₃ + 1)) z0 s' n) * Pf +
          (∑ s' : Step M, (followsW s s' : ℝ) *
            countSeries (coef t ν 4 (k₃ + 1)) (revStep z) s' n) * Pb := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      ring
    rw [hsplit] at hsum
    have hts := mul_le_mul_of_nonneg_left hsum ht
    rw [L2_eq, countSeries_coef_succ, countSeries_coef_succ, countSeries_coef_succ]
    linarith

end TwoBonds

end

end Aperanton.WeightsByTheNumbersOfWalks4D
