/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaussianClusterActivityFromAnyBlockAndThePinnedSum4D

/-!
# The partition function of the coupled blocks of a Gaussian weight against the product of the
# partition functions of the blocks

Namespace `Aperanton.GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D`.

The module before this one bounds, for every block `b`, the sum over the clusters `X` of at
least two blocks through `b` of `|kpAct X| exp (a |X|)` by a quantity at most `a`. This module
concludes, by induction on the number of blocks, that the partition function of every set of
blocks is positive and lies within a factor `exp (± a)` for each block of the product of the
partition functions of the single blocks.

## The statements
* `ratio_bounds_of_pinned_sum`: let `ζ`, `K` be functions of the sets of blocks with
  `ζ ∅ = 1`, with `ζ T = ζ (T.erase b) + ∑ X ⊆ T, b ∈ X, |X| ≥ 2, K X ζ (T \ X)` for every block
  `b` of `T`, and with `∑ X ∋ b, |X| ≥ 2, |K X| exp (a |X|) ≤ a` for every block `b`, `a ≥ 0`.
  Then `ζ T > 0` and `exp (-a) ζ (T.erase b) ≤ ζ T ≤ exp a ζ (T.erase b)` for every `T` and every
  block `b` of `T`; `exp_bounds_of_pinned_sum`: `exp (-a |T|) ≤ ζ T ≤ exp (a |T|)`.
* `partFn_eq_single_mul_add_sum`, `partRatio_rec`: the recursion holds for
  `ζ T = partFn T / ∏ b ∈ T, partFn {b}` (`partRatio`) and `K = kpAct`, when the partition
  functions of the single blocks are positive.
* `partFn_pos_and_exp_bounds`, `partFn_one_block_bounds`: with the hypotheses of
  `kpMajorant_kpAct_le`, the partition function of every set `T` of blocks is positive,
  `exp (-a |T|) ∏ b ∈ T, partFn {b} ≤ partFn T ≤ exp (a |T|) ∏ b ∈ T, partFn {b}`, and
  `exp (-a) partFn {b} partFn (T.erase b) ≤ partFn T ≤ exp a partFn {b} partFn (T.erase b)`.
-/

set_option autoImplicit false

namespace Aperanton.GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D

open MeasureTheory Filter Topology
open scoped BigOperators
open Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
open Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D
open Aperanton.GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D
open Aperanton.GaussianClusterActivityFromAnyBlockAndThePinnedSum4D

noncomputable section

/-! ## Section 1. Two inequalities of the exponential -/

/-- `a e^{-a} ≤ 1 - e^{-a}`. -/
theorem mul_exp_neg_le_one_sub (a : ℝ) : a * Real.exp (-a) ≤ 1 - Real.exp (-a) := by
  have h1 := Real.add_one_le_exp a
  have hpos := Real.exp_pos (-a)
  have hprod : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  linarith

/-- `1 + a e^{-a} ≤ e^{a}` for `a ≥ 0`. -/
theorem one_add_mul_exp_neg_le {a : ℝ} (ha : 0 ≤ a) : 1 + a * Real.exp (-a) ≤ Real.exp a := by
  have h1 := Real.add_one_le_exp a
  have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : a * Real.exp (-a) ≤ a * 1 := mul_le_mul_of_nonneg_left h2 ha
  linarith

/-! ## Section 2. A recursion with a pinned sum: bounds by induction on the number of blocks -/

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Taking the blocks of `Y` out of `U`, one at a time. -/
theorem removal_le (ζ : Finset V → ℝ) {a : ℝ} {n : ℕ}
    (ih : ∀ T : Finset V, T.card ≤ n → ∀ b ∈ T, Real.exp (-a) * ζ (T.erase b) ≤ ζ T)
    {U : Finset V} (hU : U.card ≤ n) :
    ∀ Y : Finset V, Y ⊆ U → ζ (U \ Y) ≤ Real.exp (a * (Y.card : ℝ)) * ζ U := by
  intro Y
  induction Y using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert c Y' hc ihY =>
    intro hsub
    have hcU : c ∈ U := hsub (Finset.mem_insert_self c Y')
    have hY'U : Y' ⊆ U := (Finset.subset_insert c Y').trans hsub
    have hmem : c ∈ U \ Y' := Finset.mem_sdiff.mpr ⟨hcU, hc⟩
    have hcardU' : (U \ Y').card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans hU
    have h1 := ih (U \ Y') hcardU' c hmem
    have h2 := ihY hY'U
    have e : U \ insert c Y' = (U \ Y').erase c := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have h3 : ζ ((U \ Y').erase c) ≤ Real.exp a * ζ (U \ Y') := by
      have h := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
    rw [e, Finset.card_insert_of_notMem hc, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      Real.exp_add]
    calc ζ ((U \ Y').erase c) ≤ Real.exp a * ζ (U \ Y') := h3
      _ ≤ Real.exp a * (Real.exp (a * (Y'.card : ℝ)) * ζ U) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le
      _ = Real.exp (a * (Y'.card : ℝ)) * Real.exp a * ζ U := by ring

/-- The bounds for a set of `n + 1` blocks from the bounds for the sets of at most `n`
    blocks. -/
theorem step_bounds (ζ K : Finset V → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hrec : ∀ T : Finset V, ∀ b ∈ T, ζ T = ζ (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * ζ (T \ X))
    (hpin : ∀ b : V, ∑ X ∈ (Finset.univ : Finset (Finset V)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X), |K X| * Real.exp (a * (X.card : ℝ)) ≤ a) {n : ℕ}
    (ih : ∀ T : Finset V, T.card ≤ n → (0 < ζ T ∧ ∀ b ∈ T,
      Real.exp (-a) * ζ (T.erase b) ≤ ζ T ∧ ζ T ≤ Real.exp a * ζ (T.erase b)))
    {T : Finset V} (hcard : T.card = n + 1) {b : V} (hb : b ∈ T) :
    Real.exp (-a) * ζ (T.erase b) ≤ ζ T ∧ ζ T ≤ Real.exp a * ζ (T.erase b) := by
  have hU : (T.erase b).card ≤ n := by
    rw [Finset.card_erase_of_mem hb, hcard]
    omega
  have hUpos := (ih (T.erase b) hU).1
  have ihlow : ∀ T' : Finset V, T'.card ≤ n → ∀ c ∈ T',
      Real.exp (-a) * ζ (T'.erase c) ≤ ζ T' := fun T' h c hc ↦ ((ih T' h).2 c hc).1
  have hterm : ∀ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
      |K X * ζ (T \ X)| ≤
        Real.exp (-a) * ζ (T.erase b) * (|K X| * Real.exp (a * (X.card : ℝ))) := by
    intro X hX
    obtain ⟨hXT, hbX, _⟩ := Finset.mem_filter.mp hX
    have hXT' : X ⊆ T := Finset.mem_powerset.mp hXT
    have hsd : T \ X = (T.erase b) \ (X.erase b) := (erase_sdiff_erase_of_mem T hbX).symm
    have hrem := removal_le ζ ihlow hU (X.erase b) (Finset.erase_subset_erase b hXT')
    have hcard2 : (T \ X).card ≤ n := by
      rw [hsd]
      exact (Finset.card_le_card Finset.sdiff_subset).trans hU
    have hpos2 := (ih (T \ X) hcard2).1
    have hc1 : ((X.erase b).card : ℝ) = (X.card : ℝ) - 1 := by
      have h := Finset.card_erase_add_one hbX
      rw [← h]
      push_cast
      ring
    have hexp : Real.exp (a * ((X.erase b).card : ℝ)) =
        Real.exp (a * (X.card : ℝ)) * Real.exp (-a) := by
      rw [hc1, ← Real.exp_add]
      congr 1
      ring
    rw [abs_mul, abs_of_pos hpos2, hsd]
    calc |K X| * ζ ((T.erase b) \ (X.erase b))
        ≤ |K X| * (Real.exp (a * ((X.erase b).card : ℝ)) * ζ (T.erase b)) :=
          mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
      _ = Real.exp (-a) * ζ (T.erase b) * (|K X| * Real.exp (a * (X.card : ℝ))) := by
          rw [hexp]
          ring
  have hsub : T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) ⊆
      (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X) := fun X hX ↦ by
    obtain ⟨_, hbX, hX2⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX2, hbX⟩
  have hc0 : 0 ≤ Real.exp (-a) * ζ (T.erase b) := mul_nonneg (Real.exp_pos _).le hUpos.le
  have hsum : |∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * ζ (T \ X)| ≤
      a * Real.exp (-a) * ζ (T.erase b) :=
    calc |∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * ζ (T \ X)|
        ≤ ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), |K X * ζ (T \ X)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
            Real.exp (-a) * ζ (T.erase b) * (|K X| * Real.exp (a * (X.card : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (-a) * ζ (T.erase b) *
            ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
              |K X| * Real.exp (a * (X.card : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-a) * ζ (T.erase b) *
            ∑ X ∈ (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
              |K X| * Real.exp (a * (X.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun X _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hc0
      _ ≤ Real.exp (-a) * ζ (T.erase b) * a := mul_le_mul_of_nonneg_left (hpin b) hc0
      _ = a * Real.exp (-a) * ζ (T.erase b) := by ring
  have hr := hrec T b hb
  have hs := abs_le.mp hsum
  have h1 := mul_le_mul_of_nonneg_right (mul_exp_neg_le_one_sub a) hUpos.le
  have h2 := mul_le_mul_of_nonneg_right (one_add_mul_exp_neg_le ha) hUpos.le
  constructor
  · rw [hr]
    linarith [hs.1]
  · rw [hr]
    linarith [hs.2]

/-- **THE BOUNDS OF A RECURSION WITH A PINNED SUM.** Let `ζ` and `K` be functions of the sets of
    blocks, `a ≥ 0`, with `ζ ∅ = 1`, with
    `ζ T = ζ (T.erase b) + ∑ X ⊆ T, b ∈ X, |X| ≥ 2, K X ζ (T \ X)` for every block `b` of every
    `T`, and with `∑ X ∋ b, |X| ≥ 2, |K X| exp (a |X|) ≤ a` for every block `b`. Then for every
    `T`: `ζ T > 0`, and `exp (-a) ζ (T.erase b) ≤ ζ T ≤ exp a ζ (T.erase b)` for every block `b`
    of `T`. -/
theorem ratio_bounds_of_pinned_sum (ζ K : Finset V → ℝ) {a : ℝ} (ha : 0 ≤ a) (h0 : ζ ∅ = 1)
    (hrec : ∀ T : Finset V, ∀ b ∈ T, ζ T = ζ (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * ζ (T \ X))
    (hpin : ∀ b : V, ∑ X ∈ (Finset.univ : Finset (Finset V)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X), |K X| * Real.exp (a * (X.card : ℝ)) ≤ a) :
    ∀ T : Finset V, 0 < ζ T ∧ ∀ b ∈ T,
      Real.exp (-a) * ζ (T.erase b) ≤ ζ T ∧ ζ T ≤ Real.exp a * ζ (T.erase b) := by
  have key : ∀ n : ℕ, ∀ T : Finset V, T.card ≤ n → (0 < ζ T ∧ ∀ b ∈ T,
      Real.exp (-a) * ζ (T.erase b) ≤ ζ T ∧ ζ T ≤ Real.exp a * ζ (T.erase b)) := by
    intro n
    induction n with
    | zero =>
      intro T hT
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
      subst hT0
      refine ⟨?_, fun b hb ↦ absurd hb (Finset.notMem_empty b)⟩
      rw [h0]
      exact one_pos
    | succ n ih =>
      intro T hT
      rcases Nat.lt_or_ge T.card (n + 1) with hlt | hge
      · exact ih T (Nat.lt_succ_iff.mp hlt)
      · have hcard : T.card = n + 1 := le_antisymm hT hge
        have hbd : ∀ b ∈ T, Real.exp (-a) * ζ (T.erase b) ≤ ζ T ∧
            ζ T ≤ Real.exp a * ζ (T.erase b) := fun b hb ↦
          step_bounds ζ K ha hrec hpin ih hcard hb
        refine ⟨?_, hbd⟩
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        have hU : (T.erase b).card ≤ n := by
          rw [Finset.card_erase_of_mem hb, hcard]
          omega
        exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (ih (T.erase b) hU).1) (hbd b hb).1
  exact fun T ↦ key T.card T le_rfl

/-- **The bounds in the number of blocks.** With the hypotheses of
    `ratio_bounds_of_pinned_sum`: `exp (-a |T|) ≤ ζ T ≤ exp (a |T|)` for every `T`. -/
theorem exp_bounds_of_pinned_sum (ζ K : Finset V → ℝ) {a : ℝ} (ha : 0 ≤ a) (h0 : ζ ∅ = 1)
    (hrec : ∀ T : Finset V, ∀ b ∈ T, ζ T = ζ (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * ζ (T \ X))
    (hpin : ∀ b : V, ∑ X ∈ (Finset.univ : Finset (Finset V)).filter
      (fun X ↦ 2 ≤ X.card ∧ b ∈ X), |K X| * Real.exp (a * (X.card : ℝ)) ≤ a)
    (T : Finset V) :
    Real.exp (-(a * (T.card : ℝ))) ≤ ζ T ∧ ζ T ≤ Real.exp (a * (T.card : ℝ)) := by
  have hall := ratio_bounds_of_pinned_sum ζ K ha h0 hrec hpin
  induction T using Finset.induction_on with
  | empty => simp [h0]
  | insert b T' hb ih =>
    have h := (hall (insert b T')).2 b (Finset.mem_insert_self b T')
    rw [Finset.erase_insert hb] at h
    rw [Finset.card_insert_of_notMem hb, Nat.cast_add, Nat.cast_one, mul_add, mul_one, neg_add,
      Real.exp_add, Real.exp_add]
    constructor
    · calc Real.exp (-(a * (T'.card : ℝ))) * Real.exp (-a)
          ≤ ζ T' * Real.exp (-a) := mul_le_mul_of_nonneg_right ih.1 (Real.exp_pos _).le
        _ = Real.exp (-a) * ζ T' := mul_comm _ _
        _ ≤ ζ (insert b T') := h.1
    · calc ζ (insert b T') ≤ Real.exp a * ζ T' := h.2
        _ ≤ Real.exp a * Real.exp (a * (T'.card : ℝ)) :=
            mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le
        _ = Real.exp (a * (T'.card : ℝ)) * Real.exp a := mul_comm _ _

end Abstract

/-! ## Section 3. The recursion of the partition functions of the blocks -/

section Gaussian

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [LinearOrder V] [Fintype V]

/-- The partition function of a set of blocks divided by the product of the partition functions
    of its blocks. -/
def partRatio (blk : I → V) (g : V → (I → ℝ) → ℝ) (H : Matrix I I ℝ) (T : Finset V) : ℝ :=
  partFn blk g H T / ∏ b ∈ T, partFn blk g H {b}

/-- **The partition function from any of its blocks, with the term of the block alone set
    apart.** For positive partition functions of the single blocks and a block `b` of `T`. -/
theorem partFn_eq_single_mul_add_sum (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) (H : Matrix I I ℝ) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hΛ : 1 ≤ Λ) (hH : Adm c Λ H) (hpos : ∀ b : V, 0 < partFn blk g H {b}) {T : Finset V}
    {b : V} (hb : b ∈ T) :
    partFn blk g H T = partFn blk g H {b} * partFn blk g H (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
        polymerAct blk g H X * partFn blk g H (T \ X) := by
  have h1 := partFn_peel_root blk g hg H hc hc1 hΛ hH hb
  have h2 : ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X),
        rootAct blk g H b X * partFn blk g H (T \ X) =
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X),
        polymerAct blk g H X * partFn blk g H (T \ X) :=
    Finset.sum_congr rfl fun X hX ↦ by
      rw [polymerAct_eq_rootAct blk g hg H hc hc1 hΛ hH (fun b' _ ↦ hpos b')
        (Finset.mem_filter.mp hX).2]
  have hsplit : T.powerset.filter (fun X ↦ b ∈ X) =
      insert {b} (T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card)) := by
    ext X
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hXT, hbX⟩
      by_cases h2 : 2 ≤ X.card
      · exact Or.inr ⟨hXT, hbX, h2⟩
      · left
        have h1 : X.card = 1 := by
          have := Finset.card_pos.mpr ⟨b, hbX⟩
          omega
        obtain ⟨c', rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.mem_singleton.mp hbX]
    · rintro (rfl | ⟨hXT, hbX, _⟩)
      · exact ⟨Finset.singleton_subset_iff.mpr hb, Finset.mem_singleton_self b⟩
      · exact ⟨hXT, hbX⟩
  have hnot : ({b} : Finset V) ∉ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) := fun h ↦ by
    have h3 := (Finset.mem_filter.mp h).2.2
    rw [Finset.card_singleton] at h3
    omega
  rw [h1, h2, hsplit, Finset.sum_insert hnot, polymerAct_singleton blk g hg H hc hc1 hΛ hH b,
    Finset.sdiff_singleton_eq_erase]

/-- **The recursion of the ratios.** For positive partition functions of the single blocks and
    a block `b` of `T`: the ratio of `T` is the ratio of `T` without `b` plus the sum, over the
    clusters `X ⊆ T` of at least two blocks that hold `b`, of `kpAct X` times the ratio of the
    blocks of `T` outside `X`. -/
theorem partRatio_rec (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    (H : Matrix I I ℝ) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (hH : Adm c Λ H)
    (hpos : ∀ b : V, 0 < partFn blk g H {b}) {T : Finset V} {b : V} (hb : b ∈ T) :
    partRatio blk g H T = partRatio blk g H (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
        kpAct blk g H X * partRatio blk g H (T \ X) := by
  have h1 := partFn_eq_single_mul_add_sum blk g hg H hc hc1 hΛ hH hpos hb
  have hPb : ∏ c' ∈ T, partFn blk g H {c'} =
      partFn blk g H {b} * ∏ c' ∈ T.erase b, partFn blk g H {c'} :=
    (Finset.mul_prod_erase T (fun c' ↦ partFn blk g H {c'}) hb).symm
  have hterm : ∀ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
      kpAct blk g H X * partRatio blk g H (T \ X) =
        polymerAct blk g H X * partFn blk g H (T \ X) / ∏ c' ∈ T, partFn blk g H {c'} := by
    intro X hX
    have hXT : X ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
    have hPX : ∏ c' ∈ T, partFn blk g H {c'} =
        (∏ c' ∈ X, partFn blk g H {c'}) * ∏ c' ∈ T \ X, partFn blk g H {c'} := by
      rw [mul_comm]
      exact (Finset.prod_sdiff hXT).symm
    unfold kpAct partRatio
    rw [hPX, div_mul_div_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  unfold partRatio
  rw [h1, add_div]
  congr 1
  rw [hPb]
  exact mul_div_mul_left _ _ (hpos b).ne'

end Gaussian

/-! ## Section 4. The partition function of the coupled blocks -/

section Bounds

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [LinearOrder V] [Finite V]

/-- **THE RATIOS OF THE PARTITION FUNCTIONS.** With the hypotheses of `kpMajorant_kpAct_le`:
    for every set `T` of blocks the ratio of `T` is positive, and for every block `b` of `T` it
    lies between `exp (-a)` and `exp a` times the ratio of `T` without `b`. -/
theorem partRatio_bounds (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (Bg : V → ℝ) (kg : V → ℕ)
    (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b)) {H : Matrix I I ℝ}
    (hH : Adm c Λ H) {μ D z : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hz : 0 < z)
    (hZ : ∀ b, z ≤ partFn blk g H {b}) {a : ℝ} (ha : 0 ≤ a)
    (hrow : ∀ b : V, ∑ u ∈ coords blk {b}, ∑ w,
      offBlock blk H u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : Real.exp a / z * (4 / c) * D ≤ μ)
    (hpin : ∀ b : V, Real.exp a / z * (Bg b * (Real.exp a / z * (4 / c) * D / μ) *
      (blockC blk c b (kg b) * (((1 - μ)⁻¹) ^ (kg b + 1) - 1))) ≤ a) :
    ∀ T : Finset V, 0 < partRatio blk g H T ∧ ∀ b ∈ T,
      Real.exp (-a) * partRatio blk g H (T.erase b) ≤ partRatio blk g H T ∧
        partRatio blk g H T ≤ Real.exp a * partRatio blk g H (T.erase b) := by
  have : Fintype V := Fintype.ofFinite V
  have hpos : ∀ b : V, 0 < partFn blk g H {b} := fun b ↦ hz.trans_le (hZ b)
  have h0 : partRatio blk g H ∅ = 1 := by
    unfold partRatio
    rw [partFn_empty, Finset.prod_empty, div_one]
  exact ratio_bounds_of_pinned_sum (partRatio blk g H) (kpAct blk g H) ha h0
    (fun T b hb ↦ partRatio_rec blk g hg H hc hc1 hΛ hH hpos hb)
    (fun b ↦ (pinned_sum_kpAct_le blk g hg hc hc1 hΛ Bg kg hBg hH hμ0 hμ1 hz hZ a hrow
      hsmall b).trans (hpin b))

/-- **THE PARTITION FUNCTION OF THE COUPLED BLOCKS IS POSITIVE AND WITHIN `exp (± a)` FOR EACH
    BLOCK OF THE PRODUCT OF THE PARTITION FUNCTIONS OF THE BLOCKS.** With the hypotheses of
    `kpMajorant_kpAct_le`, for every set `T` of blocks. -/
theorem partFn_pos_and_exp_bounds (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    (Bg : V → ℝ) (kg : V → ℕ) (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b))
    {H : Matrix I I ℝ} (hH : Adm c Λ H) {μ D z : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hz : 0 < z)
    (hZ : ∀ b, z ≤ partFn blk g H {b}) {a : ℝ} (ha : 0 ≤ a)
    (hrow : ∀ b : V, ∑ u ∈ coords blk {b}, ∑ w,
      offBlock blk H u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : Real.exp a / z * (4 / c) * D ≤ μ)
    (hpin : ∀ b : V, Real.exp a / z * (Bg b * (Real.exp a / z * (4 / c) * D / μ) *
      (blockC blk c b (kg b) * (((1 - μ)⁻¹) ^ (kg b + 1) - 1))) ≤ a) (T : Finset V) :
    0 < partFn blk g H T ∧
      Real.exp (-(a * (T.card : ℝ))) * ∏ b ∈ T, partFn blk g H {b} ≤ partFn blk g H T ∧
      partFn blk g H T ≤ Real.exp (a * (T.card : ℝ)) * ∏ b ∈ T, partFn blk g H {b} := by
  have : Fintype V := Fintype.ofFinite V
  have hpos : ∀ b : V, 0 < partFn blk g H {b} := fun b ↦ hz.trans_le (hZ b)
  have hP : (0 : ℝ) < ∏ b ∈ T, partFn blk g H {b} := Finset.prod_pos fun b _ ↦ hpos b
  have h0 : partRatio blk g H ∅ = 1 := by
    unfold partRatio
    rw [partFn_empty, Finset.prod_empty, div_one]
  have h := exp_bounds_of_pinned_sum (partRatio blk g H) (kpAct blk g H) ha h0
    (fun T b hb ↦ partRatio_rec blk g hg H hc hc1 hΛ hH hpos hb)
    (fun b ↦ (pinned_sum_kpAct_le blk g hg hc hc1 hΛ Bg kg hBg hH hμ0 hμ1 hz hZ a hrow
      hsmall b).trans (hpin b)) T
  unfold partRatio at h
  have hlow := (le_div_iff₀ hP).mp h.1
  have hup := (div_le_iff₀ hP).mp h.2
  exact ⟨lt_of_lt_of_le (mul_pos (Real.exp_pos _) hP) hlow, hlow, hup⟩

/-- **THE PARTITION FUNCTION WITH ONE MORE BLOCK.** With the hypotheses of
    `kpMajorant_kpAct_le`, for a block `b` of `T`: the partition function of `T` lies between
    `exp (-a)` and `exp a` times the partition function of `b` times the partition function of
    `T` without `b`. -/
theorem partFn_one_block_bounds (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    (Bg : V → ℝ) (kg : V → ℕ) (hBg : ∀ b v, |g b v| ≤ Bg b * (1 + bsq blk b v) ^ (kg b))
    {H : Matrix I I ℝ} (hH : Adm c Λ H) {μ D z : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hz : 0 < z)
    (hZ : ∀ b, z ≤ partFn blk g H {b}) {a : ℝ} (ha : 0 ≤ a)
    (hrow : ∀ b : V, ∑ u ∈ coords blk {b}, ∑ w,
      offBlock blk H u w * linkWt blk c μ Bg kg (blk w) ≤ D)
    (hsmall : Real.exp a / z * (4 / c) * D ≤ μ)
    (hpin : ∀ b : V, Real.exp a / z * (Bg b * (Real.exp a / z * (4 / c) * D / μ) *
      (blockC blk c b (kg b) * (((1 - μ)⁻¹) ^ (kg b + 1) - 1))) ≤ a) {T : Finset V} {b : V}
    (hb : b ∈ T) :
    Real.exp (-a) * (partFn blk g H {b} * partFn blk g H (T.erase b)) ≤ partFn blk g H T ∧
      partFn blk g H T ≤ Real.exp a * (partFn blk g H {b} * partFn blk g H (T.erase b)) := by
  have hpos : ∀ b : V, 0 < partFn blk g H {b} := fun b ↦ hz.trans_le (hZ b)
  have hP' : (0 : ℝ) < ∏ c' ∈ T.erase b, partFn blk g H {c'} :=
    Finset.prod_pos fun c' _ ↦ hpos c'
  have hPb : ∏ c' ∈ T, partFn blk g H {c'} =
      partFn blk g H {b} * ∏ c' ∈ T.erase b, partFn blk g H {c'} :=
    (Finset.mul_prod_erase T (fun c' ↦ partFn blk g H {c'}) hb).symm
  have h := (partRatio_bounds blk g hg hc hc1 hΛ Bg kg hBg hH hμ0 hμ1 hz hZ ha hrow hsmall
    hpin T).2 b hb
  unfold partRatio at h
  rw [hPb] at h
  have hQ : (0 : ℝ) < partFn blk g H {b} * ∏ c' ∈ T.erase b, partFn blk g H {c'} :=
    mul_pos (hpos b) hP'
  have e : ∀ r : ℝ, r * (partFn blk g H (T.erase b) / ∏ c' ∈ T.erase b, partFn blk g H {c'}) *
      (partFn blk g H {b} * ∏ c' ∈ T.erase b, partFn blk g H {c'}) =
      r * (partFn blk g H {b} * partFn blk g H (T.erase b)) := fun r ↦ by
    have hd : (∏ c' ∈ T.erase b, partFn blk g H {c'}) /
        (∏ c' ∈ T.erase b, partFn blk g H {c'}) = 1 := div_self hP'.ne'
    calc r * (partFn blk g H (T.erase b) / ∏ c' ∈ T.erase b, partFn blk g H {c'}) *
          (partFn blk g H {b} * ∏ c' ∈ T.erase b, partFn blk g H {c'})
        = r * (partFn blk g H {b} * partFn blk g H (T.erase b)) *
            ((∏ c' ∈ T.erase b, partFn blk g H {c'}) /
              ∏ c' ∈ T.erase b, partFn blk g H {c'}) := by ring
      _ = r * (partFn blk g H {b} * partFn blk g H (T.erase b)) := by rw [hd, mul_one]
  have hlow := (le_div_iff₀ hQ).mp h.1
  have hup := (div_le_iff₀ hQ).mp h.2
  rw [e] at hlow hup
  exact ⟨hlow, hup⟩

end Bounds

end

end Aperanton.GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D
