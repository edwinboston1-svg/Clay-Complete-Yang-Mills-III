/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClosingTermsOfTheWalksOfABondOfSU2UnderTheMeanByAPotentialOfNumbers4D
import Aperanton.WeightsOfTheClosedWalksOfOneAndOfTwoBondsByTheNumbersOfTheWalksWithNoBacktracking4D

/-!
# The closing terms of the walks with marked links, by the series of the plain walks

Namespace `Aperanton.ClosingTermsWithMarkedLinks4D`.

The potential of numbers `potSum` of root 2263 is a sum over the walks with no step straight
back from a site. Here it is bounded by the numbers `nbCount` of the plain walks between two
steps, for a potential whose closing numbers depend on the walk through a multiplier that every
step along a link of the sea multiplies by `b`, and through the set of the special links that the
walk has passed.

* `walkSer x G n s`: the series of the plain walks from the step `s`: the sum over the lists of
  at most `n` steps after `s`, with no step straight back, of `x ^ (length)` times the number `G`
  at the last step. `walkSer_succ_eq_countSeries`: it is `G s + x Σ_y G y · countSeries y s n`.
* `potSum_le_phase`: ONE PHASE. If every step along a link off a set `Sp` keeps a property of
  the state, multiplies the multiplier `μ` by at most `b` and closes with a number at most
  `b μ K`, and a function `Γ` of the depth and the step dominates its own step
  (`[closing] b K + (b/2) Σ Γ n (next steps) ≤ Γ (n+1) (step)` at the steps off `Sp`) and bounds
  `potSum` at the steps along `Sp`, then `potSum n ≤ μ Γ n` at every step.
* `phaseG`, `phaseVal`, `phaseVal_step`, `potSum_le_phaseVal`: THE VALUE OF A PHASE. With a
  number `E e ≥ 0` for the steps `e` along `Sp`, the function
  `phaseVal n s = E s` along `Sp` and `walkSer (b/2) (phaseG ..) n s` off `Sp` dominates its
  own step; `phaseG y` is zero along `Sp` and `[y closes] b K + (b/2) Σ_e [e may follow y] E e`
  off it. A plain stretch of a walk ends off `Sp`.
* `potSum_le_flags`: THE PHASES OF THE MARKED LINKS. For special links `sp t`, each alive or
  passed (a flag `σ t`), and dead links `Dd`: if a step along a link of the sea keeps the phase,
  a step along a special link that is alive moves to the phase with that flag off and keeps the
  multiplier, a step along a dead link or along a special link that is passed has `potSum ≤ 0`,
  and the numbers `E σ e` dominate the closing number of the step `e` plus half the values of
  the next phase at the steps after `e`, then `potSum n ≤ μ · flagVal σ n` in every phase. By
  induction on the number of the flags that are on.
* `corrSer`, `walkSer_phaseG_le`, `half_sum_phaseVal_le`, `half_sum_phaseVal_le_reach`: THE
  EVALUATION. Half the sum of the values of a phase over the steps after a step `s` along `Sp`
  is at most `K (b/2) corrSer cl s n + (1/2) Σ_e E e ((b/2) corrSer e s n + [e may follow s])`,
  with `corrSer x Sp e s n = Σ_{y off Sp} [e may follow y] countSeries y s n` and `cl` a step
  that every closing step off `Sp` may be followed by.
* `sum_followsW_mul_countSeries`, `corrSer_add`, `corrCount`, `corrSer_eq_sum`,
  `corrCount_add`, `corrSer_le_head_tail`: `corrSer` by the numbers of the walks: the walks from
  `s` to `e` less those whose last step is along `Sp`; a head to a length `N` from a table and
  the tail by five steps after a step.
* `sum_flagE_mul`: a sum over all the steps against the numbers of a phase is a sum over the
  special links that are alive and the two directions.

No constant enters. THE CONTROLS: with `Sp` empty and `E = 0` the value of a phase is `b K`
times the series of the walks that end at the site `a`, and `potSum_le_phaseVal` is the bound of
a potential with one closing number by the numbers of the walks; `corrSer_add` with `Sp` empty
is `countSeries_succ` read at the last step.

THE FIELD IT WORKS TOWARDS: the hypothesis `hS` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278), through
`wmean_closSum_le_potSum` (root 2263) and the closing numbers of root 2285: the special links
are the links that carry `X` (a passage is a step of the weight `1/2` that leaves the constant
one), the dead links carry constants (a passage leaves zero), and a phase is the set of the
special links not yet passed.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open Polynomial

namespace Aperanton.ClosingTermsWithMarkedLinks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step stepSrc stepDst revStep followsW)
open Aperanton.WeightsByTheNumbersOfWalks4D
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D (stepSrc_stepB stepDst_stepB)
open Aperanton.ClosingTermsUnderTheMeanByAPotential4D (potSum)

noncomputable section

local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-! ## Section 1. The series of the plain walks from a step -/

/-- **The series of the plain walks from a step**: the sum over the lists of at most `n` steps
after `s`, with no step straight back, of `x ^ (length)` times `G` at the last step. -/
def walkSer (x : ℝ) (G : Step M → ℝ) : ℕ → Step M → ℝ
  | 0, s => G s
  | n + 1, s => G s + x * ∑ s' : Step M, (followsW s s' : ℝ) * walkSer x G n s'

theorem walkSer_zero (x : ℝ) (G : Step M → ℝ) (s : Step M) : walkSer x G 0 s = G s := rfl

theorem walkSer_succ (x : ℝ) (G : Step M → ℝ) (n : ℕ) (s : Step M) :
    walkSer x G (n + 1) s =
      G s + x * ∑ s' : Step M, (followsW s s' : ℝ) * walkSer x G n s' := rfl

theorem walkSer_nonneg {x : ℝ} (hx : 0 ≤ x) {G : Step M → ℝ} (hG : ∀ s, 0 ≤ G s) :
    ∀ (n : ℕ) (s : Step M), 0 ≤ walkSer x G n s
  | 0, s => hG s
  | n + 1, s => by
      rw [walkSer_succ]
      exact add_nonneg (hG s) (mul_nonneg hx (Finset.sum_nonneg fun s' _ ↦
        mul_nonneg (Nat.cast_nonneg _) (walkSer_nonneg hx hG n s')))

/-- The series of the powers by the first step of the walks. -/
theorem countSeries_pow_succ (x : ℝ) (y s : Step M) (n : ℕ) :
    countSeries (fun j ↦ x ^ j) y s (n + 1) =
      (followsW s y : ℝ) + x * ∑ s' : Step M,
        (followsW s s' : ℝ) * countSeries (fun j ↦ x ^ j) y s' n := by
  have hshift : (fun j : ℕ ↦ x ^ (j + 1)) = fun j ↦ x * x ^ j := funext fun j ↦ pow_succ' x j
  rw [countSeries_succ, pow_zero, one_mul, hshift, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [countSeries_const_mul]
  ring

/-- **The series of the plain walks by the numbers of the walks.** -/
theorem walkSer_succ_eq_countSeries (x : ℝ) (G : Step M → ℝ) :
    ∀ (n : ℕ) (s : Step M), walkSer x G (n + 1) s =
      G s + x * ∑ y : Step M, G y * countSeries (fun j ↦ x ^ j) y s n
  | 0, s => by
      rw [walkSer_succ]
      congr 2
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [walkSer_zero, countSeries_zero, pow_zero, one_mul, mul_comm]
  | n + 1, s => by
      rw [walkSer_succ]
      have h1 : ∑ s' : Step M, (followsW s s' : ℝ) * walkSer x G (n + 1) s' =
          ∑ y : Step M, G y * ((followsW s y : ℝ) + x * ∑ s' : Step M,
            (followsW s s' : ℝ) * countSeries (fun j ↦ x ^ j) y s' n) := by
        calc ∑ s' : Step M, (followsW s s' : ℝ) * walkSer x G (n + 1) s'
            = ∑ s' : Step M, ((followsW s s' : ℝ) * G s' +
                ∑ y : Step M, G y * (x * ((followsW s s' : ℝ) *
                  countSeries (fun j ↦ x ^ j) y s' n))) := by
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [walkSer_succ_eq_countSeries x G n s', mul_add, Finset.mul_sum,
                Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              ring
          _ = ∑ y : Step M, G y * (followsW s y : ℝ) +
                ∑ y : Step M, ∑ s' : Step M, G y * (x * ((followsW s s' : ℝ) *
                  countSeries (fun j ↦ x ^ j) y s' n)) := by
              rw [Finset.sum_add_distrib, Finset.sum_comm]
              congr 1
              exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
          _ = ∑ y : Step M, G y * ((followsW s y : ℝ) + x * ∑ s' : Step M,
                (followsW s s' : ℝ) * countSeries (fun j ↦ x ^ j) y s' n) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      rw [h1]
      congr 2
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [countSeries_pow_succ]

/-! ## Section 2. The steps after a step -/

/-- The steps from the end of a step along the other links are among the steps that may follow
it. -/
theorem sum_erase_atS_le_sum_follows (c : Site3D M) (i : Link3D M) (F : Step M → ℝ)
    (hF : ∀ s, 0 ≤ F s) :
    ∑ k ∈ (atS Finset.univ (oth c i)).erase i, F (k, stB (oth c i) k) ≤
      ∑ s' : Step M, (followsW ((i, stB c i) : Step M) s' : ℝ) * F s' := by
  have e : (atS Finset.univ (oth c i)).erase i = atS (Finset.univ.erase i) (oth c i) := by
    ext k
    constructor
    · intro hk
      have h1 := Finset.mem_erase.mp hk
      have h2 := Finset.mem_filter.mp h1.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1.1, Finset.mem_univ _⟩, h2.2⟩
    · intro hk
      have h1 := Finset.mem_filter.mp hk
      have h2 := Finset.mem_erase.mp h1.1
      exact Finset.mem_erase.mpr ⟨h2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩⟩
  rw [e]
  exact sum_atS_le_sum_follows (stepDst_stepB c i) (Finset.notMem_erase i _) F hF

/-! ## Section 3. One phase -/

/-- **One phase.** A function of the depth and the step that dominates its own step at the
steps off `Sp` and bounds the potential at the steps along `Sp` bounds the potential. -/
theorem potSum_le_phase (a : Site3D M) (κ : (Link3D M → ℝ[X]) → List (Step M) → ℝ)
    (Inv : (Link3D M → ℝ[X]) → Site3D M → List (Step M) → Prop)
    (μ : List (Step M) → ℝ) (hμ : ∀ p, 0 ≤ μ p) {b K : ℝ}
    (Sp : Finset (Link3D M)) (Γ : ℕ → Step M → ℝ) (hΓ0 : ∀ n s, 0 ≤ Γ n s)
    (hsea : ∀ (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c → i ∉ Sp →
        Inv (Function.update P i (derivative (P i))) (oth c i) (p ++ [(i, stB c i)]) ∧
          μ (p ++ [(i, stB c i)]) ≤ b * μ p ∧
          (oth c i = a →
            κ (Function.update P i (derivative (P i))) (p ++ [(i, stB c i)]) ≤ b * μ p * K))
    (hΓ : ∀ (n : ℕ) (c : Site3D M) (i : Link3D M), i ∉ Sp →
      (if oth c i = a then b * K else 0) +
          b / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i, Γ n (k, stB (oth c i) k) ≤
        Γ (n + 1) (i, stB c i))
    (hsp : ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c → i ∈ Sp →
        potSum n κ P a c p i ≤ μ p * Γ n (i, stB c i)) :
    ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c →
        potSum n κ P a c p i ≤ μ p * Γ n (i, stB c i) := by
  intro n
  induction n with
  | zero =>
    intro P c p i _ _
    rw [potSum]
    exact mul_nonneg (hμ p) (hΓ0 0 _)
  | succ m ih =>
    intro P c p i hI hi
    by_cases hiS : i ∈ Sp
    · exact hsp (m + 1) P c p i hI hi hiS
    · obtain ⟨hI', hμ', hκ⟩ := hsea P c p i hI hi hiS
      have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
            potSum m κ (Function.update P i (derivative (P i))) a (oth c i)
              (p ++ [(i, stB c i)]) k ≤
          ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
            b * μ p * Γ m (k, stB (oth c i) k) :=
        Finset.sum_le_sum fun k hk ↦
          (ih _ (oth c i) _ k hI' (Finset.mem_of_mem_erase hk)).trans
            (mul_le_mul_of_nonneg_right hμ' (hΓ0 m _))
      have hcl : (if oth c i = a then
            κ (Function.update P i (derivative (P i))) (p ++ [(i, stB c i)]) else 0) ≤
          μ p * (if oth c i = a then b * K else 0) := by
        by_cases hua : oth c i = a
        · rw [ite_eq_left hua, ite_eq_left hua]
          have h := hκ hua
          linarith
        · rw [ite_eq_right hua, ite_eq_right hua, mul_zero]
      have hstep := mul_le_mul_of_nonneg_left (hΓ m c i hiS) (hμ p)
      rw [mul_add] at hstep
      rw [← Finset.mul_sum] at hsum
      rw [potSum]
      linarith

/-! ## Section 4. The value of a phase -/

/-- **The number at the last step of a plain stretch of a walk in a phase**: zero along `Sp`;
off `Sp`, `b K` if the step ends at `a`, plus `b / 2` times the numbers `E` of the steps that
may follow. -/
def phaseG (a : Site3D M) (b K : ℝ) (Sp : Finset (Link3D M)) (E : Step M → ℝ) (y : Step M) :
    ℝ :=
  if y.1 ∈ Sp then 0 else
    (if stepDst y = a then b * K else 0) + b / 2 * ∑ e : Step M, (followsW y e : ℝ) * E e

theorem phaseG_of_mem (a : Site3D M) (b K : ℝ) {Sp : Finset (Link3D M)} (E : Step M → ℝ)
    {y : Step M} (h : y.1 ∈ Sp) : phaseG a b K Sp E y = 0 := by
  unfold phaseG
  exact ite_eq_left h

theorem phaseG_of_notMem (a : Site3D M) (b K : ℝ) {Sp : Finset (Link3D M)} (E : Step M → ℝ)
    {y : Step M} (h : y.1 ∉ Sp) :
    phaseG a b K Sp E y =
      (if stepDst y = a then b * K else 0) + b / 2 * ∑ e : Step M, (followsW y e : ℝ) * E e := by
  unfold phaseG
  exact ite_eq_right h

theorem phaseG_nonneg {a : Site3D M} {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (Sp : Finset (Link3D M)) {E : Step M → ℝ} (hE : ∀ e, 0 ≤ E e) (y : Step M) :
    0 ≤ phaseG a b K Sp E y := by
  by_cases h : y.1 ∈ Sp
  · rw [phaseG_of_mem a b K E h]
  · rw [phaseG_of_notMem a b K E h]
    have h1 : 0 ≤ (if stepDst y = a then b * K else 0) := by
      by_cases hd : stepDst y = a
      · rw [ite_eq_left hd]
        exact mul_nonneg hb hK
      · rw [ite_eq_right hd]
    have h2 : 0 ≤ ∑ e : Step M, (followsW y e : ℝ) * E e :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) (hE e)
    have h3 : 0 ≤ b / 2 := by linarith
    exact add_nonneg h1 (mul_nonneg h3 h2)

/-- **The value of a phase at a step**: the number `E` along `Sp`, the series of the plain walks
off `Sp`. -/
def phaseVal (a : Site3D M) (b K : ℝ) (Sp : Finset (Link3D M)) (E : Step M → ℝ) (n : ℕ)
    (s : Step M) : ℝ :=
  if s.1 ∈ Sp then E s else walkSer (b / 2) (phaseG a b K Sp E) n s

theorem phaseVal_of_mem (a : Site3D M) (b K : ℝ) {Sp : Finset (Link3D M)} (E : Step M → ℝ)
    (n : ℕ) {s : Step M} (h : s.1 ∈ Sp) : phaseVal a b K Sp E n s = E s := by
  unfold phaseVal
  exact ite_eq_left h

theorem phaseVal_of_notMem (a : Site3D M) (b K : ℝ) {Sp : Finset (Link3D M)} (E : Step M → ℝ)
    (n : ℕ) {s : Step M} (h : s.1 ∉ Sp) :
    phaseVal a b K Sp E n s = walkSer (b / 2) (phaseG a b K Sp E) n s := by
  unfold phaseVal
  exact ite_eq_right h

theorem phaseVal_nonneg {a : Site3D M} {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (Sp : Finset (Link3D M)) {E : Step M → ℝ} (hE : ∀ e, 0 ≤ E e) (n : ℕ) (s : Step M) :
    0 ≤ phaseVal a b K Sp E n s := by
  by_cases h : s.1 ∈ Sp
  · rw [phaseVal_of_mem a b K E n h]
    exact hE s
  · rw [phaseVal_of_notMem a b K E n h]
    exact walkSer_nonneg (by linarith) (phaseG_nonneg hb hK Sp hE) n s

theorem phaseVal_le_add {a : Site3D M} {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (Sp : Finset (Link3D M)) {E : Step M → ℝ} (hE : ∀ e, 0 ≤ E e) (n : ℕ) (s : Step M) :
    phaseVal a b K Sp E n s ≤ E s + walkSer (b / 2) (phaseG a b K Sp E) n s := by
  have hw : 0 ≤ walkSer (b / 2) (phaseG a b K Sp E) n s :=
    walkSer_nonneg (by linarith) (phaseG_nonneg hb hK Sp hE) n s
  by_cases h : s.1 ∈ Sp
  · rw [phaseVal_of_mem a b K E n h]
    linarith
  · rw [phaseVal_of_notMem a b K E n h]
    linarith [hE s]

/-- The sum of the values of a phase over the steps that may follow a step. -/
theorem sum_follows_phaseVal_le {a : Site3D M} {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (Sp : Finset (Link3D M)) {E : Step M → ℝ} (hE : ∀ e, 0 ≤ E e) (n : ℕ) (s : Step M) :
    ∑ s' : Step M, (followsW s s' : ℝ) * phaseVal a b K Sp E n s' ≤
      ∑ s' : Step M, (followsW s s' : ℝ) * E s' +
        ∑ s' : Step M, (followsW s s' : ℝ) * walkSer (b / 2) (phaseG a b K Sp E) n s' := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s' _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (phaseVal_le_add hb hK Sp hE n s') (Nat.cast_nonneg _)

/-- **The value of a phase dominates its own step.** -/
theorem phaseVal_step {a : Site3D M} {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (Sp : Finset (Link3D M)) {E : Step M → ℝ} (hE : ∀ e, 0 ≤ E e) (n : ℕ) (c : Site3D M)
    (i : Link3D M) (hiS : i ∉ Sp) :
    (if oth c i = a then b * K else 0) +
        b / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          phaseVal a b K Sp E n (k, stB (oth c i) k) ≤
      phaseVal a b K Sp E (n + 1) (i, stB c i) := by
  have hb2 : 0 ≤ b / 2 := by linarith
  have h1 := sum_erase_atS_le_sum_follows c i (phaseVal a b K Sp E n)
    (phaseVal_nonneg hb hK Sp hE n)
  have h2 := sum_follows_phaseVal_le hb hK Sp hE n ((i, stB c i) : Step M) (a := a)
  have hs : ((i, stB c i) : Step M).1 ∉ Sp := hiS
  have e3 : phaseVal a b K Sp E (n + 1) (i, stB c i) =
      (if oth c i = a then b * K else 0) +
          b / 2 * ∑ e : Step M, (followsW ((i, stB c i) : Step M) e : ℝ) * E e +
        b / 2 * ∑ s' : Step M, (followsW ((i, stB c i) : Step M) s' : ℝ) *
          walkSer (b / 2) (phaseG a b K Sp E) n s' := by
    rw [phaseVal_of_notMem a b K E (n + 1) hs, walkSer_succ, phaseG_of_notMem a b K E hs,
      stepDst_stepB]
  rw [e3]
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hb2
  rw [mul_add] at h4
  linarith

/-- **The potential by the value of a phase.** -/
theorem potSum_le_phaseVal (a : Site3D M) (κ : (Link3D M → ℝ[X]) → List (Step M) → ℝ)
    (Inv : (Link3D M → ℝ[X]) → Site3D M → List (Step M) → Prop)
    (μ : List (Step M) → ℝ) (hμ : ∀ p, 0 ≤ μ p) {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (Sp : Finset (Link3D M)) {E : Step M → ℝ} (hE : ∀ e, 0 ≤ E e)
    (hsea : ∀ (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c → i ∉ Sp →
        Inv (Function.update P i (derivative (P i))) (oth c i) (p ++ [(i, stB c i)]) ∧
          μ (p ++ [(i, stB c i)]) ≤ b * μ p ∧
          (oth c i = a →
            κ (Function.update P i (derivative (P i))) (p ++ [(i, stB c i)]) ≤ b * μ p * K))
    (hsp : ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c → i ∈ Sp →
        potSum n κ P a c p i ≤ μ p * E (i, stB c i)) :
    ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c →
        potSum n κ P a c p i ≤ μ p * phaseVal a b K Sp E n (i, stB c i) :=
  potSum_le_phase a κ Inv μ hμ Sp (phaseVal a b K Sp E)
    (fun n s ↦ phaseVal_nonneg hb hK Sp hE n s) hsea
    (fun n c i hiS ↦ phaseVal_step hb hK Sp hE n c i hiS)
    (fun n P c p i hI hi hiS ↦ by
      have hs : ((i, stB c i) : Step M).1 ∈ Sp := hiS
      rw [phaseVal_of_mem a b K E n hs]
      exact hsp n P c p i hI hi hiS)

/-! ## Section 5. The phases of the marked links -/

section Flags

variable {ι : Type*} [Fintype ι]

/-- The links that are not of the sea: the special links and the dead links. -/
def nonSea (sp : ι → Link3D M) (Dd : Finset (Link3D M)) : Finset (Link3D M) :=
  Finset.univ.image sp ∪ Dd

omit [∀ a, NeZero (M a)] in
theorem sp_mem_nonSea (sp : ι → Link3D M) (Dd : Finset (Link3D M)) (t : ι) :
    sp t ∈ nonSea sp Dd :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩))

/-- The number of a phase at a step: the number `E σ e` at a step along a special link that is
alive in the phase `σ`, zero at the other steps. -/
def flagE (sp : ι → Link3D M) (E : (ι → Bool) → Step M → ℝ) (σ : ι → Bool) (e : Step M) : ℝ :=
  if ∃ t, e.1 = sp t ∧ σ t = true then E σ e else 0

omit [∀ a, NeZero (M a)] in
theorem flagE_of_alive (sp : ι → Link3D M) (E : (ι → Bool) → Step M → ℝ) {σ : ι → Bool}
    {e : Step M} {t : ι} (h1 : e.1 = sp t) (h2 : σ t = true) : flagE sp E σ e = E σ e := by
  unfold flagE
  exact ite_eq_left ⟨t, h1, h2⟩

omit [∀ a, NeZero (M a)] in
theorem flagE_of_not (sp : ι → Link3D M) (E : (ι → Bool) → Step M → ℝ) {σ : ι → Bool}
    {e : Step M} (h : ¬∃ t, e.1 = sp t ∧ σ t = true) : flagE sp E σ e = 0 := by
  unfold flagE
  exact ite_eq_right h

omit [∀ a, NeZero (M a)] in
theorem flagE_nonneg (sp : ι → Link3D M) {E : (ι → Bool) → Step M → ℝ}
    (hE0 : ∀ σ e, 0 ≤ E σ e) (σ : ι → Bool) (e : Step M) : 0 ≤ flagE sp E σ e := by
  by_cases h : ∃ t, e.1 = sp t ∧ σ t = true
  · obtain ⟨t, h1, h2⟩ := h
    rw [flagE_of_alive sp E h1 h2]
    exact hE0 σ e
  · rw [flagE_of_not sp E h]

/-- The value of the phase `σ` at a step. -/
def flagVal (a : Site3D M) (b : ℝ) (sp : ι → Link3D M) (Dd : Finset (Link3D M))
    (K : (ι → Bool) → ℝ) (E : (ι → Bool) → Step M → ℝ) (σ : ι → Bool) (n : ℕ) (s : Step M) :
    ℝ :=
  phaseVal a b (K σ) (nonSea sp Dd) (flagE sp E σ) n s

theorem flagVal_nonneg {a : Site3D M} {b : ℝ} (hb : 0 ≤ b) (sp : ι → Link3D M)
    (Dd : Finset (Link3D M)) {K : (ι → Bool) → ℝ} (hK : ∀ σ, 0 ≤ K σ)
    {E : (ι → Bool) → Step M → ℝ} (hE0 : ∀ σ e, 0 ≤ E σ e) (σ : ι → Bool) (n : ℕ)
    (s : Step M) : 0 ≤ flagVal a b sp Dd K E σ n s :=
  phaseVal_nonneg hb (hK σ) (nonSea sp Dd) (flagE_nonneg sp hE0 σ) n s

/-- **The phases of the marked links.** -/
theorem potSum_le_flags [DecidableEq ι] (a : Site3D M) (κ : (Link3D M → ℝ[X]) → List (Step M) → ℝ)
    (μ : List (Step M) → ℝ) (hμ : ∀ p, 0 ≤ μ p) {b : ℝ} (hb : 0 ≤ b)
    (sp : ι → Link3D M) (Dd : Finset (Link3D M))
    (Inv : (ι → Bool) → (Link3D M → ℝ[X]) → Site3D M → List (Step M) → Prop)
    (K : (ι → Bool) → ℝ) (hK : ∀ σ, 0 ≤ K σ)
    (E : (ι → Bool) → Step M → ℝ) (hE0 : ∀ σ e, 0 ≤ E σ e)
    (hsea : ∀ (σ : ι → Bool) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M))
      (i : Link3D M), Inv σ P c p → i ∈ atS Finset.univ c → i ∉ nonSea sp Dd →
        Inv σ (Function.update P i (derivative (P i))) (oth c i) (p ++ [(i, stB c i)]) ∧
          μ (p ++ [(i, stB c i)]) ≤ b * μ p ∧
          (oth c i = a →
            κ (Function.update P i (derivative (P i))) (p ++ [(i, stB c i)]) ≤
              b * μ p * K σ))
    (hexit : ∀ (σ : ι → Bool) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M))
      (t : ι), Inv σ P c p → sp t ∈ atS Finset.univ c → σ t = true →
        Inv (Function.update σ t false)
            (Function.update P (sp t) (derivative (P (sp t)))) (oth c (sp t))
            (p ++ [(sp t, stB c (sp t))]) ∧
          μ (p ++ [(sp t, stB c (sp t))]) ≤ μ p ∧
          (oth c (sp t) = a →
            κ (Function.update P (sp t) (derivative (P (sp t))))
                (p ++ [(sp t, stB c (sp t))]) ≤
              μ p * K (Function.update σ t false)))
    (hdead : ∀ (σ : ι → Bool) (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M)
      (p : List (Step M)) (i : Link3D M), Inv σ P c p → i ∈ atS Finset.univ c →
        i ∈ nonSea sp Dd → (¬∃ t, i = sp t ∧ σ t = true) → potSum n κ P a c p i ≤ 0)
    (hE : ∀ (σ : ι → Bool) (t : ι) (c : Site3D M) (n : ℕ), σ t = true →
      sp t ∈ atS Finset.univ c →
        (if oth c (sp t) = a then K (Function.update σ t false) else 0) +
            1 / 2 * ∑ k ∈ (atS Finset.univ (oth c (sp t))).erase (sp t),
              flagVal a b sp Dd K E (Function.update σ t false) n
                (k, stB (oth c (sp t)) k) ≤
          E σ (sp t, stB c (sp t))) :
    ∀ (σ : ι → Bool) (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M))
      (i : Link3D M), Inv σ P c p → i ∈ atS Finset.univ c →
        potSum n κ P a c p i ≤ μ p * flagVal a b sp Dd K E σ n (i, stB c i) := by
  have key : ∀ (N : ℕ) (σ : ι → Bool),
      (Finset.univ.filter fun t ↦ σ t = true).card = N →
      ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
        Inv σ P c p → i ∈ atS Finset.univ c →
          potSum n κ P a c p i ≤ μ p * flagVal a b sp Dd K E σ n (i, stB c i) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N IH =>
      intro σ hσN
      refine potSum_le_phaseVal a κ (Inv σ) μ hμ hb (hK σ) (nonSea sp Dd)
        (flagE_nonneg sp hE0 σ) (hsea σ) ?_
      intro n P c p i hI hi hiS
      by_cases hal : ∃ t, i = sp t ∧ σ t = true
      · obtain ⟨t, rfl, hσt⟩ := hal
        have hval : flagE sp E σ ((sp t, stB c (sp t)) : Step M) =
            E σ (sp t, stB c (sp t)) :=
          flagE_of_alive sp E (e := ((sp t, stB c (sp t)) : Step M)) rfl hσt
        rw [hval]
        cases n with
        | zero =>
          rw [potSum]
          exact mul_nonneg (hμ p) (hE0 σ _)
        | succ m =>
          obtain ⟨hI', hμ', hκ⟩ := hexit σ P c p t hI hi hσt
          have hcard : (Finset.univ.filter fun t' ↦
              Function.update σ t false t' = true).card < N := by
            rw [← hσN]
            refine Finset.card_lt_card ⟨fun t' ht' ↦ ?_, fun hsub ↦ ?_⟩
            · have h1 := (Finset.mem_filter.mp ht').2
              have hne : t' ≠ t := by
                intro h
                rw [h, Function.update_self] at h1
                exact Bool.false_ne_true h1
              rw [Function.update_of_ne hne] at h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            · have h1 := (Finset.mem_filter.mp
                (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hσt⟩))).2
              rw [Function.update_self] at h1
              exact Bool.false_ne_true h1
          have ih := IH _ hcard (Function.update σ t false) rfl m
          have hsum : ∑ k ∈ (atS Finset.univ (oth c (sp t))).erase (sp t),
                potSum m κ (Function.update P (sp t) (derivative (P (sp t)))) a
                  (oth c (sp t)) (p ++ [(sp t, stB c (sp t))]) k ≤
              ∑ k ∈ (atS Finset.univ (oth c (sp t))).erase (sp t),
                μ p * flagVal a b sp Dd K E (Function.update σ t false) m
                  (k, stB (oth c (sp t)) k) :=
            Finset.sum_le_sum fun k hk ↦
              (ih _ (oth c (sp t)) _ k hI' (Finset.mem_of_mem_erase hk)).trans
                (mul_le_mul_of_nonneg_right hμ' (flagVal_nonneg hb sp Dd hK hE0 _ m _))
          have hcl : (if oth c (sp t) = a then
                κ (Function.update P (sp t) (derivative (P (sp t))))
                  (p ++ [(sp t, stB c (sp t))]) else 0) ≤
              μ p * (if oth c (sp t) = a then K (Function.update σ t false) else 0) := by
            by_cases hua : oth c (sp t) = a
            · rw [ite_eq_left hua, ite_eq_left hua]
              exact hκ hua
            · rw [ite_eq_right hua, ite_eq_right hua, mul_zero]
          have h3 := mul_le_mul_of_nonneg_left (hE σ t c m hσt hi) (hμ p)
          rw [mul_add] at h3
          rw [← Finset.mul_sum] at hsum
          rw [potSum]
          linarith
      · have hnot : ¬∃ t, ((i, stB c i) : Step M).1 = sp t ∧ σ t = true := hal
        rw [flagE_of_not sp E hnot, mul_zero]
        exact hdead σ n P c p i hI hi hiS hal
  intro σ
  exact key _ σ rfl

/-- **A sum over the steps against the numbers of a phase** is a sum over the special links
that are alive and the two directions. -/
theorem sum_flagE_mul (sp : ι → Link3D M) (hsp : Function.Injective sp)
    (E : (ι → Bool) → Step M → ℝ) (σ : ι → Bool) (f : Step M → ℝ) :
    ∑ e : Step M, flagE sp E σ e * f e =
      ∑ t : ι, ∑ d : Bool, if σ t = true then E σ (sp t, d) * f (sp t, d) else 0 := by
  have h1 : ∑ e : Step M, flagE sp E σ e * f e =
      ∑ l : Link3D M, ∑ d : Bool, flagE sp E σ (l, d) * f (l, d) :=
    Fintype.sum_prod_type fun e : Link3D M × Bool ↦ flagE sp E σ e * f e
  have h2 : ∑ l : Link3D M, ∑ d : Bool, flagE sp E σ (l, d) * f (l, d) =
      ∑ l ∈ Finset.univ.image sp, ∑ d : Bool, flagE sp E σ (l, d) * f (l, d) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hnot : ¬∃ t, ((l, d) : Step M).1 = sp t ∧ σ t = true := by
      rintro ⟨t, ht, _⟩
      exact hl (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht.symm⟩)
    rw [flagE_of_not sp E hnot, zero_mul]
  have h3 : ∑ l ∈ Finset.univ.image sp, ∑ d : Bool, flagE sp E σ (l, d) * f (l, d) =
      ∑ t : ι, ∑ d : Bool, flagE sp E σ (sp t, d) * f (sp t, d) :=
    Finset.sum_image fun t _ t' _ h ↦ hsp h
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hσ : σ t = true
  · rw [ite_eq_left hσ, flagE_of_alive sp E (e := ((sp t, d) : Step M)) rfl hσ]
  · have hnot : ¬∃ t', ((sp t, d) : Step M).1 = sp t' ∧ σ t' = true := by
      rintro ⟨t', ht', hσ'⟩
      have e : t = t' := hsp ht'
      rw [← e] at hσ'
      exact hσ hσ'
    rw [ite_eq_right hσ, flagE_of_not sp E hnot, zero_mul]

end Flags

/-! ## Section 6. The evaluation by the numbers of the walks -/

/-- The series of the walks from `s` whose last step is off `Sp` and may be followed by `e`. -/
def corrSer (x : ℝ) (Sp : Finset (Link3D M)) (e s : Step M) (n : ℕ) : ℝ :=
  ∑ y : Step M, (if y.1 ∈ Sp then 0 else (followsW y e : ℝ)) *
    countSeries (fun j ↦ x ^ j) y s n

theorem corrSer_nonneg {x : ℝ} (hx : 0 ≤ x) (Sp : Finset (Link3D M)) (e s : Step M) (n : ℕ) :
    0 ≤ corrSer x Sp e s n := by
  refine Finset.sum_nonneg fun y _ ↦ mul_nonneg ?_
    (countSeries_nonneg (fun j ↦ pow_nonneg hx j) y s n)
  by_cases h : y.1 ∈ Sp
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact Nat.cast_nonneg _

/-- **The series of the plain walks of a phase from a step along `Sp`**, by the series of the
walks whose last step is off `Sp`. -/
theorem walkSer_phaseG_le {a : Site3D M} {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (Sp : Finset (Link3D M)) (E : Step M → ℝ) (cl : Step M)
    (hcl : ∀ y : Step M, y.1 ∉ Sp → stepDst y = a → followsW y cl = 1) (n : ℕ) {s : Step M}
    (hs : s.1 ∈ Sp) :
    walkSer (b / 2) (phaseG a b K Sp E) (n + 1) s ≤
      b / 2 * (b * K * corrSer (b / 2) Sp cl s n +
        b / 2 * ∑ e : Step M, E e * corrSer (b / 2) Sp e s n) := by
  have hb2 : 0 ≤ b / 2 := by linarith
  have hcs : ∀ y : Step M, 0 ≤ countSeries (fun j ↦ (b / 2) ^ j) y s n := fun y ↦
    countSeries_nonneg (fun j ↦ pow_nonneg hb2 j) y s n
  have hpt : ∀ y : Step M, phaseG a b K Sp E y ≤
      (if y.1 ∈ Sp then 0 else (followsW y cl : ℝ)) * (b * K) +
        b / 2 * ∑ e : Step M, E e * (if y.1 ∈ Sp then 0 else (followsW y e : ℝ)) := by
    intro y
    by_cases h : y.1 ∈ Sp
    · rw [phaseG_of_mem a b K E h]
      simp only [ite_eq_left h, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, le_refl]
    · rw [phaseG_of_notMem a b K E h]
      simp only [ite_eq_right h]
      have h1 : (if stepDst y = a then b * K else 0) ≤ (followsW y cl : ℝ) * (b * K) := by
        by_cases hd : stepDst y = a
        · rw [ite_eq_left hd, hcl y h hd, Nat.cast_one, one_mul]
        · rw [ite_eq_right hd]
          exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hb hK)
      have h2 : ∑ e : Step M, (followsW y e : ℝ) * E e =
          ∑ e : Step M, E e * (followsW y e : ℝ) :=
        Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
      rw [h2]
      linarith
  have hsum : ∑ y : Step M, phaseG a b K Sp E y * countSeries (fun j ↦ (b / 2) ^ j) y s n ≤
      b * K * corrSer (b / 2) Sp cl s n +
        b / 2 * ∑ e : Step M, E e * corrSer (b / 2) Sp e s n := by
    calc ∑ y : Step M, phaseG a b K Sp E y * countSeries (fun j ↦ (b / 2) ^ j) y s n
        ≤ ∑ y : Step M, ((if y.1 ∈ Sp then 0 else (followsW y cl : ℝ)) * (b * K) +
            b / 2 * ∑ e : Step M, E e * (if y.1 ∈ Sp then 0 else (followsW y e : ℝ))) *
              countSeries (fun j ↦ (b / 2) ^ j) y s n :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hpt y) (hcs y)
      _ = ∑ y : Step M, (b * K * ((if y.1 ∈ Sp then 0 else (followsW y cl : ℝ)) *
              countSeries (fun j ↦ (b / 2) ^ j) y s n) +
            ∑ e : Step M, b / 2 * (E e * ((if y.1 ∈ Sp then 0 else (followsW y e : ℝ)) *
              countSeries (fun j ↦ (b / 2) ^ j) y s n))) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [add_mul, Finset.mul_sum, Finset.sum_mul]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun e _ ↦ ?_
            ring
      _ = b * K * corrSer (b / 2) Sp cl s n +
            b / 2 * ∑ e : Step M, E e * corrSer (b / 2) Sp e s n := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          unfold corrSer
          rw [Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [walkSer_succ_eq_countSeries, phaseG_of_mem a b K E hs, zero_add]
  exact mul_le_mul_of_nonneg_left hsum hb2

/-- **Half the sum of the values of a phase over the steps after a step along `Sp`.** -/
theorem half_sum_phaseVal_le {a : Site3D M} {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (Sp : Finset (Link3D M)) {E : Step M → ℝ} (hE : ∀ e, 0 ≤ E e) (n : ℕ) (c : Site3D M)
    (i : Link3D M) (hiS : i ∈ Sp) :
    1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        phaseVal a b K Sp E n (k, stB (oth c i) k) ≤
      1 / b * walkSer (b / 2) (phaseG a b K Sp E) (n + 1) (i, stB c i) +
        1 / 2 * ∑ e : Step M, (followsW ((i, stB c i) : Step M) e : ℝ) * E e := by
  have h1 := sum_erase_atS_le_sum_follows c i (phaseVal a b K Sp E n)
    (phaseVal_nonneg hb.le hK Sp hE n)
  have h2 := sum_follows_phaseVal_le hb.le hK Sp hE n ((i, stB c i) : Step M) (a := a)
  have hs : ((i, stB c i) : Step M).1 ∈ Sp := hiS
  have e3 : walkSer (b / 2) (phaseG a b K Sp E) (n + 1) (i, stB c i) =
      b / 2 * ∑ s' : Step M, (followsW ((i, stB c i) : Step M) s' : ℝ) *
        walkSer (b / 2) (phaseG a b K Sp E) n s' := by
    rw [walkSer_succ, phaseG_of_mem a b K E hs, zero_add]
  have e4 : 1 / b * (b / 2 * ∑ s' : Step M, (followsW ((i, stB c i) : Step M) s' : ℝ) *
        walkSer (b / 2) (phaseG a b K Sp E) n s') =
      1 / 2 * ∑ s' : Step M, (followsW ((i, stB c i) : Step M) s' : ℝ) *
        walkSer (b / 2) (phaseG a b K Sp E) n s' := by
    field_simp
  rw [e3, e4]
  linarith [h1.trans h2]

/-- **The evaluation of a phase after a step along `Sp`.** -/
theorem half_sum_phaseVal_le_reach {a : Site3D M} {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (Sp : Finset (Link3D M)) {E : Step M → ℝ} (hE : ∀ e, 0 ≤ E e) (cl : Step M)
    (hcl : ∀ y : Step M, y.1 ∉ Sp → stepDst y = a → followsW y cl = 1) (n : ℕ)
    (c : Site3D M) (i : Link3D M) (hiS : i ∈ Sp) :
    1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        phaseVal a b K Sp E n (k, stB (oth c i) k) ≤
      K * (b / 2 * corrSer (b / 2) Sp cl (i, stB c i) n) +
        1 / 2 * ∑ e : Step M, E e * (b / 2 * corrSer (b / 2) Sp e (i, stB c i) n +
          (followsW ((i, stB c i) : Step M) e : ℝ)) := by
  have hs : ((i, stB c i) : Step M).1 ∈ Sp := hiS
  have h1 := half_sum_phaseVal_le hb hK Sp hE n c i hiS (a := a)
  have h2 := walkSer_phaseG_le hb.le hK Sp E cl hcl n hs
  have hbinv : 0 ≤ 1 / b := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hbinv
  have e4 : 1 / b * (b / 2 * (b * K * corrSer (b / 2) Sp cl (i, stB c i) n +
        b / 2 * ∑ e : Step M, E e * corrSer (b / 2) Sp e (i, stB c i) n)) =
      K * (b / 2 * corrSer (b / 2) Sp cl (i, stB c i) n) +
        1 / 2 * (b / 2 * ∑ e : Step M, E e * corrSer (b / 2) Sp e (i, stB c i) n) := by
    field_simp
  rw [e4] at h3
  have e5 : ∑ e : Step M, E e * (b / 2 * corrSer (b / 2) Sp e (i, stB c i) n +
        (followsW ((i, stB c i) : Step M) e : ℝ)) =
      b / 2 * ∑ e : Step M, E e * corrSer (b / 2) Sp e (i, stB c i) n +
        ∑ e : Step M, (followsW ((i, stB c i) : Step M) e : ℝ) * E e := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [e5]
  linarith

/-- **The numbers of the walks to a step by the last step of the walks.** -/
theorem sum_followsW_mul_countSeries (x : ℝ) (e s : Step M) (n : ℕ) :
    x * ∑ y : Step M, (followsW y e : ℝ) * countSeries (fun j ↦ x ^ j) y s n =
      countSeries (fun j ↦ x ^ j) e s (n + 1) - (followsW s e : ℝ) := by
  have h0 : countSeries (fun j ↦ x ^ j) e s (n + 1) =
      ∑ j ∈ Finset.range (n + 1), x ^ (j + 1) * (nbCount e s (j + 1) : ℝ) +
        x ^ 0 * (nbCount e s 0 : ℝ) := by
    unfold countSeries
    exact Finset.sum_range_succ' (fun j ↦ x ^ j * (nbCount e s j : ℝ)) (n + 1)
  have h1 : ∀ j : ℕ, x ^ (j + 1) * (nbCount e s (j + 1) : ℝ) =
      x * ∑ y : Step M, (followsW y e : ℝ) * (x ^ j * (nbCount y s j : ℝ)) := by
    intro j
    rw [nbCount_succ_last, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Nat.cast_mul, pow_succ']
    ring
  rw [h0, Finset.sum_congr rfl fun j _ ↦ h1 j, ← Finset.mul_sum, Finset.sum_comm, nbCount_zero,
    pow_zero, one_mul, add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  unfold countSeries
  rw [Finset.mul_sum]

/-- **The series of the walks whose last step is off `Sp`, the walks whose last step is along
`Sp`, and the direct step make up the series of the walks.** -/
theorem corrSer_add (x : ℝ) (Sp : Finset (Link3D M)) (e s : Step M) (n : ℕ) :
    x * corrSer x Sp e s n +
        x * ∑ y : Step M, (if y.1 ∈ Sp then (followsW y e : ℝ) else 0) *
          countSeries (fun j ↦ x ^ j) y s n + (followsW s e : ℝ) =
      countSeries (fun j ↦ x ^ j) e s (n + 1) := by
  have h := sum_followsW_mul_countSeries x e s n
  have hsplit : ∑ y : Step M, (followsW y e : ℝ) * countSeries (fun j ↦ x ^ j) y s n =
      corrSer x Sp e s n +
        ∑ y : Step M, (if y.1 ∈ Sp then (followsW y e : ℝ) else 0) *
          countSeries (fun j ↦ x ^ j) y s n := by
    unfold corrSer
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y.1 ∈ Sp
    · rw [ite_eq_left hy, ite_eq_left hy, zero_mul, zero_add]
    · rw [ite_eq_right hy, ite_eq_right hy, zero_mul, add_zero]
  rw [hsplit, mul_add] at h
  linarith

/-- The number of the walks of `m` steps after `s` whose last step is off `Sp` and may be
followed by `e`. -/
def corrCount (Sp : Finset (Link3D M)) (e s : Step M) (m : ℕ) : ℕ :=
  ∑ y : Step M, if y.1 ∈ Sp then 0 else followsW y e * nbCount y s m

/-- The series of the walks whose last step is off `Sp` by the lengths. -/
theorem corrSer_eq_sum (x : ℝ) (Sp : Finset (Link3D M)) (e s : Step M) (n : ℕ) :
    corrSer x Sp e s n =
      ∑ j ∈ Finset.range (n + 1), x ^ j * (corrCount Sp e s j : ℝ) := by
  have h1 : ∀ j : ℕ, x ^ j * (corrCount Sp e s j : ℝ) =
      ∑ y : Step M, (if y.1 ∈ Sp then 0 else (followsW y e : ℝ)) *
        (x ^ j * (nbCount y s j : ℝ)) := by
    intro j
    unfold corrCount
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y.1 ∈ Sp
    · rw [ite_eq_left hy, ite_eq_left hy, Nat.cast_zero, mul_zero, zero_mul]
    · rw [ite_eq_right hy, ite_eq_right hy, Nat.cast_mul]
      ring
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_comm]
  unfold corrSer countSeries
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]

/-- The walks whose last step is off `Sp` and those whose last step is along `Sp` make up the
walks of one more step. -/
theorem corrCount_add (Sp : Finset (Link3D M)) (e s : Step M) (m : ℕ) :
    corrCount Sp e s m +
        ∑ y : Step M, (if y.1 ∈ Sp then followsW y e * nbCount y s m else 0) =
      nbCount e s (m + 1) := by
  rw [nbCount_succ_last]
  unfold corrCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y.1 ∈ Sp
  · rw [ite_eq_left hy, ite_eq_left hy, zero_add]
  · rw [ite_eq_right hy, ite_eq_right hy, add_zero]

theorem corrCount_le (Sp : Finset (Link3D M)) (e s : Step M) (m : ℕ) :
    corrCount Sp e s m ≤ 5 ^ (m + 1) :=
  (Nat.le_add_right _ _).trans ((corrCount_add Sp e s m).le.trans (nbCount_le e s (m + 1)))

/-- **The series of the walks whose last step is off `Sp`, by a table to a length and five
steps after a step from there on.** -/
theorem corrSer_le_head_tail {x : ℝ} (hx0 : 0 ≤ x) (hx5 : 5 * x < 1) (Sp : Finset (Link3D M))
    (e s : Step M) (N : ℕ) (tab : ℕ → ℝ)
    (htab : ∀ j, j < N → (corrCount Sp e s j : ℝ) ≤ tab j) (n : ℕ) :
    corrSer x Sp e s n ≤
      ∑ j ∈ Finset.range N, x ^ j * tab j + 5 * ((5 * x) ^ N / (1 - 5 * x)) := by
  have h5x : 0 ≤ 5 * x := by linarith
  have hden : 0 < 1 - 5 * x := by linarith
  have htail0 : 0 ≤ 5 * ((5 * x) ^ N / (1 - 5 * x)) :=
    mul_nonneg (by norm_num) (div_nonneg (pow_nonneg h5x N) hden.le)
  have hterm : ∀ j : ℕ, 0 ≤ x ^ j * (corrCount Sp e s j : ℝ) := fun j ↦
    mul_nonneg (pow_nonneg hx0 j) (Nat.cast_nonneg _)
  have hA : ∑ j ∈ Finset.range N, x ^ j * (corrCount Sp e s j : ℝ) ≤
      ∑ j ∈ Finset.range N, x ^ j * tab j :=
    Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (htab j (Finset.mem_range.mp hj)) (pow_nonneg hx0 j)
  have hB : ∑ j ∈ Finset.Ico N (n + 1), x ^ j * (corrCount Sp e s j : ℝ) ≤
      5 * ((5 * x) ^ N / (1 - 5 * x)) := by
    have h1 : ∑ j ∈ Finset.Ico N (n + 1), x ^ j * (corrCount Sp e s j : ℝ) ≤
        ∑ j ∈ Finset.Ico N (n + 1), 5 * (5 * x) ^ j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hc : (corrCount Sp e s j : ℝ) ≤ 5 * 5 ^ j := by
        have h' : (corrCount Sp e s j : ℝ) ≤ ((5 ^ (j + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (corrCount_le Sp e s j)
        have e5 : ((5 ^ (j + 1) : ℕ) : ℝ) = 5 * 5 ^ j := by
          push_cast
          ring
        rw [e5] at h'
        exact h'
      calc x ^ j * (corrCount Sp e s j : ℝ) ≤ x ^ j * (5 * 5 ^ j) :=
            mul_le_mul_of_nonneg_left hc (pow_nonneg hx0 j)
        _ = 5 * (5 * x) ^ j := by
            rw [mul_pow]
            ring
    have h2 : ∑ j ∈ Finset.Ico N (n + 1), (5 * x) ^ j ≤ (5 * x) ^ N / (1 - 5 * x) :=
      geom_sum_Ico_le_of_lt_one h5x hx5
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  rw [corrSer_eq_sum]
  rcases le_total N (n + 1) with hN | hN
  · rw [← Finset.sum_range_add_sum_Ico _ hN]
    exact add_le_add hA hB
  · have h1 : ∑ j ∈ Finset.range (n + 1), x ^ j * (corrCount Sp e s j : ℝ) ≤
        ∑ j ∈ Finset.range N, x ^ j * (corrCount Sp e s j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun j _ _ ↦ hterm j
    linarith

end

end Aperanton.ClosingTermsWithMarkedLinks4D
