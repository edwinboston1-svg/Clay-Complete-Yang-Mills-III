/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D

/-!
# The covariance of a sum of local terms with the square of a sum over the shells holds no size
# of the region

Namespace
`Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The covariance `boxCov` of a box law and the covariance of two finite sums from the covariances
of the pairs (`abs_boxCov_sum_sum_le`, root 2051); the series `shellConst` (root 1985) and the
sum over a region with a power of the distance (`sum_le_of_shell_decay_poly`, root 2156).

## What it proves

1. `shellGap a b k`: the distance of the shell `k` from the shells `a, …, b`.
   `card_filter_shellGap_le`: with at most `N (k + 1) ^ P` points at the shell `k` and `a ≤ b`,
   the points at the distance `k` from the shells `a, …, b` are at most
   `2 N (b + 1) ^ (P + 1) (k + 1) ^ P`.
2. `sum_le_of_shellGap_decay`: numbers `c p ≤ B θ ^ shellGap a b (dS p)` over a finite set have
   a sum of at most `B (2 N (b + 1) ^ (P + 1)) shellConst P θ`.
3. `sum_sum_sum_le_of_shellGap_decay`: THE TRIPLE SUM. For numbers
   `c p q q' ≤ B θ ^ shellGap (min (dT q) (dT q')) (max (dT q) (dT q')) (dS p)
   (ϑ ^ dT q ϑ ^ dT q')`, with at most `N (k + 1) ^ P` points `p` and `N' (k + 1) ^ P'` points
   `q` at the shell `k`:
   `∑ p, ∑ q, ∑ q', c p q q' ≤ 2 B N shellConst P θ (N' shellConst (P + 1 + P') ϑ) ^ 2`.
4. `abs_boxCov_sum_sq_sum_shells_le`: THE COVARIANCE WITH THE SQUARE OF A SUM. If the
   covariance of a term `g p` with the product `u q u q'` of two terms is at most the bound of
   3, the covariance of the sum of the `g p` with the square of the sum of the `u q` is at most
   `2 B N shellConst P θ (N' shellConst (P + 1 + P') ϑ) ^ 2`.

## Its place

The data of a step of root 2153 ask `c₃`, a bound of the covariance of the function (a sum of
local terms over the whole region) with the SQUARE of a change of the potential (a sum of local
terms whose sizes fall with the shell). The product of two local terms on the shells `m`, `m'`
reads the shells between them: it is a pickup of the inner shells against a term beyond the
greater of the two shells, and a pickup of the outer shells against a term before the smaller.
Its Lipschitz constant is a supremum times a Lipschitz constant, of the size
`ϑ ^ m ϑ ^ m'`. Statement 4 is the sum over the triples. It works towards the hypothesis
`hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Every finite index set, every `P`, `P'`, `0 ≤ θ < 1`, `0 ≤ ϑ < 1`; for statement 4 every
dimension and every box, continuous functions.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D

noncomputable section

/-! ## Section 1. The distance of a shell from a block of shells -/

/-- The distance of the shell `k` from the shells `a, …, b`. -/
def shellGap (a b k : ℕ) : ℕ := (a - k) + (k - b)

/-- **The points at a distance from a block of shells.** With at most `N (k + 1) ^ P` points at
    the shell `k` and `a ≤ b`, the points at the distance `k` from the shells `a, …, b` are at
    most `2 N (b + 1) ^ (P + 1) (k + 1) ^ P`. -/
theorem card_filter_shellGap_le {ι : Type*} (S : Finset ι) (d : ι → ℕ) {N : ℝ} {P : ℕ}
    (hN : 0 ≤ N)
    (hcard : ∀ k : ℕ, ((S.filter fun p ↦ d p = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ P)
    {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    ((S.filter fun p ↦ shellGap a b (d p) = k).card : ℝ) ≤
      (2 * N * ((b : ℝ) + 1) ^ (P + 1)) * ((k : ℝ) + 1) ^ P := by
  classical
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hb1 : (1 : ℝ) ≤ (b : ℝ) + 1 := by linarith
  have hbP : (0 : ℝ) ≤ ((b : ℝ) + 1) ^ P := by positivity
  have hkP : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ P := one_le_pow₀ (by linarith)
  have hbP1 : ((b : ℝ) + 1) ^ P ≤ ((b : ℝ) + 1) ^ (P + 1) := by
    rw [pow_succ]
    nlinarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hsub : (S.filter fun p ↦ shellGap a b (d p) = 0) ⊆
        (Finset.Icc a b).biUnion (fun j ↦ S.filter fun p ↦ d p = j) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_biUnion]
      have h := hp.2
      unfold shellGap at h
      exact ⟨d p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_filter.mpr ⟨hp.1, rfl⟩⟩
    have h1 : ((S.filter fun p ↦ shellGap a b (d p) = 0).card : ℝ) ≤
        ∑ j ∈ Finset.Icc a b, ((S.filter fun p ↦ d p = j).card : ℝ) := by
      have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast h
    have h2 : ∑ j ∈ Finset.Icc a b, ((S.filter fun p ↦ d p = j).card : ℝ) ≤
        ∑ _j ∈ Finset.Icc a b, N * ((b : ℝ) + 1) ^ P := by
      refine Finset.sum_le_sum fun j hj ↦ (hcard j).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ P) hN)
      have hjb : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      linarith
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h2
    have h3 : ((b + 1 - a : ℕ) : ℝ) ≤ (b : ℝ) + 1 := by
      have h : b + 1 - a ≤ b + 1 := Nat.sub_le _ _
      exact_mod_cast h
    have h4 : ((b + 1 - a : ℕ) : ℝ) * (N * ((b : ℝ) + 1) ^ P) ≤
        ((b : ℝ) + 1) * (N * ((b : ℝ) + 1) ^ P) :=
      mul_le_mul_of_nonneg_right h3 (mul_nonneg hN hbP)
    have h5 : ((b : ℝ) + 1) * (N * ((b : ℝ) + 1) ^ P) = N * ((b : ℝ) + 1) ^ (P + 1) := by
      rw [pow_succ]
      ring
    have h6 : (0 : ℝ) ≤ N * ((b : ℝ) + 1) ^ (P + 1) := mul_nonneg hN (by positivity)
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
    linarith
  · have hsub : (S.filter fun p ↦ shellGap a b (d p) = k) ⊆
        (S.filter fun p ↦ d p = b + k) ∪ (S.filter fun p ↦ d p = a - k) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have h := hp.2
      unfold shellGap at h
      rcases Nat.lt_or_ge (d p) a with hlt | hge
      · exact Or.inr ⟨hp.1, by omega⟩
      · exact Or.inl ⟨hp.1, by omega⟩
    have hc1 := hcard (b + k)
    have hc2 := hcard (a - k)
    have hle : ((S.filter fun p ↦ shellGap a b (d p) = k).card : ℝ) ≤
        ((S.filter fun p ↦ d p = b + k).card : ℝ) +
          ((S.filter fun p ↦ d p = a - k).card : ℝ) := by
      have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast h
    have hbk : (0 : ℝ) ≤ (b : ℝ) * (k : ℝ) := mul_nonneg hb0 hk0
    have hx1 : (((b + k : ℕ) : ℝ) + 1) ^ P ≤ ((b : ℝ) + 1) ^ P * ((k : ℝ) + 1) ^ P := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ P
      push_cast
      nlinarith
    have hx2 : (((a - k : ℕ) : ℝ) + 1) ^ P ≤ ((b : ℝ) + 1) ^ P * ((k : ℝ) + 1) ^ P := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ P
      have h1 : ((a - k : ℕ) : ℝ) ≤ (b : ℝ) := by
        have h : a - k ≤ b := (Nat.sub_le a k).trans hab
        exact_mod_cast h
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left hx1 hN
    have h4 := mul_le_mul_of_nonneg_left hx2 hN
    have h5 : N * (((b : ℝ) + 1) ^ P * ((k : ℝ) + 1) ^ P) ≤
        N * (((b : ℝ) + 1) ^ (P + 1) * ((k : ℝ) + 1) ^ P) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbP1 (by positivity)) hN
    linarith

/-- **A sum over a region of terms that decay with the distance from a block of shells.** -/
theorem sum_le_of_shellGap_decay {ι : Type*} (S : Finset ι) (d : ι → ℕ) (c : ι → ℝ)
    {B N θ : ℝ} {P : ℕ} (hB : 0 ≤ B) (hN : 0 ≤ N) (h0 : 0 ≤ θ) (h1 : θ < 1)
    {a b : ℕ} (hab : a ≤ b)
    (hc : ∀ p ∈ S, c p ≤ B * θ ^ shellGap a b (d p))
    (hcard : ∀ k : ℕ, ((S.filter fun p ↦ d p = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ P) :
    ∑ p ∈ S, c p ≤ B * (2 * N * ((b : ℝ) + 1) ^ (P + 1)) * shellConst P θ := by
  have h := sum_le_of_shell_decay_poly S (fun p ↦ shellGap a b (d p)) c (B := B)
    (N := 2 * N * ((b : ℝ) + 1) ^ (P + 1)) (θ := θ) (P := 0) (p := P) hB (by positivity) h0 h1
    (fun p hp ↦ by
      have h0' := hc p hp
      rw [pow_zero, one_mul]
      exact h0')
    (fun k ↦ card_filter_shellGap_le S d hN hcard hab k)
  rw [Nat.zero_add] at h
  exact h

/-! ## Section 2. The triple sum -/

/-- **THE TRIPLE SUM OVER THE SHELLS.** Numbers `c p q q'` at most
    `B θ ^ (the distance of the shell of p from the shells between those of q and q')
    (ϑ ^ dT q ϑ ^ dT q')`, with at most `N (k + 1) ^ P` points `p` and `N' (k + 1) ^ P'` points
    `q` at the shell `k`, have a triple sum of at most
    `2 B N shellConst P θ (N' shellConst (P + 1 + P') ϑ) ^ 2`. -/
theorem sum_sum_sum_le_of_shellGap_decay {ι ι' : Type*} (S : Finset ι) (T : Finset ι')
    (dS : ι → ℕ) (dT : ι' → ℕ) (c : ι → ι' → ι' → ℝ) {B N N' θ ϑ : ℝ} {P P' : ℕ}
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hN' : 0 ≤ N') (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (hc : ∀ p ∈ S, ∀ q ∈ T, ∀ q' ∈ T, c p q q' ≤
      B * (θ ^ shellGap (min (dT q) (dT q')) (max (dT q) (dT q')) (dS p) *
        (ϑ ^ dT q * ϑ ^ dT q')))
    (hcardS : ∀ k : ℕ, ((S.filter fun p ↦ dS p = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ P)
    (hcardT : ∀ k : ℕ, ((T.filter fun q ↦ dT q = k).card : ℝ) ≤ N' * ((k : ℝ) + 1) ^ P') :
    ∑ p ∈ S, ∑ q ∈ T, ∑ q' ∈ T, c p q q' ≤
      2 * B * N * shellConst P θ * (N' * shellConst (P + 1 + P') ϑ) ^ 2 := by
  have hsc : 0 ≤ shellConst P θ := shellConst_nonneg P hθ0
  -- the weight of one point of `T`
  have hA0 : ∀ q : ι', 0 ≤ (((dT q : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q := fun q ↦
    mul_nonneg (by positivity) (pow_nonneg hϑ0 _)
  have hinner : ∀ q ∈ T, ∀ q' ∈ T, ∑ p ∈ S, c p q q' ≤
      (2 * B * N * shellConst P θ) *
        (((((dT q : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q) *
          ((((dT q' : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q')) := by
    intro q hq q' hq'
    have hmm : min (dT q) (dT q') ≤ max (dT q) (dT q') := le_trans (min_le_left _ _)
      (le_max_left _ _)
    have h := sum_le_of_shellGap_decay S dS (fun p ↦ c p q q')
      (B := B * (ϑ ^ dT q * ϑ ^ dT q')) (N := N) (θ := θ) (P := P)
      (mul_nonneg hB (mul_nonneg (pow_nonneg hϑ0 _) (pow_nonneg hϑ0 _))) hN hθ0 hθ1 hmm
      (fun p hp ↦ by
        have h0 := hc p hp q hq q' hq'
        calc c p q q' ≤ B * (θ ^ shellGap (min (dT q) (dT q')) (max (dT q) (dT q')) (dS p) *
              (ϑ ^ dT q * ϑ ^ dT q')) := h0
          _ = B * (ϑ ^ dT q * ϑ ^ dT q') *
              θ ^ shellGap (min (dT q) (dT q')) (max (dT q) (dT q')) (dS p) := by ring)
      hcardS
    have hm0 : (0 : ℝ) ≤ ((dT q : ℕ) : ℝ) := Nat.cast_nonneg _
    have hm0' : (0 : ℝ) ≤ ((dT q' : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmax : (((max (dT q) (dT q') : ℕ) : ℝ) + 1) ^ (P + 1) ≤
        ((((dT q : ℕ) : ℝ) + 1) * (((dT q' : ℕ) : ℝ) + 1)) ^ (P + 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ (P + 1)
      rcases le_total (dT q) (dT q') with hle | hle
      · rw [max_eq_right hle]
        nlinarith [mul_nonneg hm0 hm0']
      · rw [max_eq_left hle]
        nlinarith [mul_nonneg hm0 hm0']
    rw [mul_pow] at hmax
    have hw : (0 : ℝ) ≤ B * (ϑ ^ dT q * ϑ ^ dT q') * (2 * N) * shellConst P θ :=
      mul_nonneg (mul_nonneg (mul_nonneg hB (mul_nonneg (pow_nonneg hϑ0 _)
        (pow_nonneg hϑ0 _))) (by positivity)) hsc
    have h2 := mul_le_mul_of_nonneg_left hmax hw
    calc ∑ p ∈ S, c p q q'
        ≤ B * (ϑ ^ dT q * ϑ ^ dT q') *
            (2 * N * (((max (dT q) (dT q') : ℕ) : ℝ) + 1) ^ (P + 1)) * shellConst P θ := h
      _ = B * (ϑ ^ dT q * ϑ ^ dT q') * (2 * N) * shellConst P θ *
            (((max (dT q) (dT q') : ℕ) : ℝ) + 1) ^ (P + 1) := by ring
      _ ≤ B * (ϑ ^ dT q * ϑ ^ dT q') * (2 * N) * shellConst P θ *
            ((((dT q : ℕ) : ℝ) + 1) ^ (P + 1) * (((dT q' : ℕ) : ℝ) + 1) ^ (P + 1)) := h2
      _ = (2 * B * N * shellConst P θ) *
            (((((dT q : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q) *
              ((((dT q' : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q')) := by ring
  -- the sum of the weights
  have hAsum : ∑ q ∈ T, (((dT q : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q ≤
      N' * shellConst (P + 1 + P') ϑ := by
    have h := sum_le_of_shell_decay_poly T dT
      (fun q ↦ (((dT q : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q) (B := 1) (N := N') (θ := ϑ)
      (P := P + 1) (p := P') zero_le_one hN' hϑ0 hϑ1 (fun q _ ↦ by rw [one_mul]) hcardT
    rw [one_mul] at h
    exact h
  have hAsum0 : 0 ≤ ∑ q ∈ T, (((dT q : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q :=
    Finset.sum_nonneg fun q _ ↦ hA0 q
  have hK : (0 : ℝ) ≤ 2 * B * N * shellConst P θ := by positivity
  have hswap : ∑ p ∈ S, ∑ q ∈ T, ∑ q' ∈ T, c p q q' =
      ∑ q ∈ T, ∑ q' ∈ T, ∑ p ∈ S, c p q q' := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
  rw [hswap]
  calc ∑ q ∈ T, ∑ q' ∈ T, ∑ p ∈ S, c p q q'
      ≤ ∑ q ∈ T, ∑ q' ∈ T, (2 * B * N * shellConst P θ) *
          (((((dT q : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q) *
            ((((dT q' : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q')) :=
        Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun q' hq' ↦ hinner q hq q' hq'
    _ = (2 * B * N * shellConst P θ) *
          ((∑ q ∈ T, (((dT q : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q) *
            (∑ q ∈ T, (((dT q : ℕ) : ℝ) + 1) ^ (P + 1) * ϑ ^ dT q)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ (2 * B * N * shellConst P θ) *
          ((N' * shellConst (P + 1 + P') ϑ) * (N' * shellConst (P + 1 + P') ϑ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hAsum hAsum hAsum0 (hAsum0.trans hAsum)) hK
    _ = 2 * B * N * shellConst P θ * (N' * shellConst (P + 1 + P') ϑ) ^ 2 := by ring

/-! ## Section 3. The covariance of a sum with the square of a sum -/

/-- **THE COVARIANCE OF A SUM OF LOCAL TERMS WITH THE SQUARE OF A SUM OVER THE SHELLS.** If the
    covariance of a term `g p` with the product of two terms `u q`, `u q'` under a box law is
    at most `B θ ^ (the distance of the shell of p from the shells between those of q and q')
    (ϑ ^ dT q ϑ ^ dT q')`, the covariance of the sum of the `g p` with the square of the sum
    of the `u q` is at most `2 B N shellConst P θ (N' shellConst (P + 1 + P') ϑ) ^ 2`. -/
theorem abs_boxCov_sum_sq_sum_shells_le {D : ℕ} {lo hi : ℝ} {ι ι' : Type*} (S : Finset ι)
    (T : Finset ι') (dS : ι → ℕ) (dT : ι' → ℕ) {Q : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (g : ι → (Fin D → ℝ) → ℝ) (u : ι' → (Fin D → ℝ) → ℝ)
    (hg : ∀ p ∈ S, Continuous (g p)) (hu : ∀ q ∈ T, Continuous (u q))
    {B N N' θ ϑ : ℝ} {P P' : ℕ} (hB : 0 ≤ B) (hN : 0 ≤ N) (hN' : 0 ≤ N')
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (htriple : ∀ p ∈ S, ∀ q ∈ T, ∀ q' ∈ T,
      |boxCov D lo hi Q (g p) (fun x ↦ u q x * u q' x)| ≤
        B * (θ ^ shellGap (min (dT q) (dT q')) (max (dT q) (dT q')) (dS p) *
          (ϑ ^ dT q * ϑ ^ dT q')))
    (hcardS : ∀ k : ℕ, ((S.filter fun p ↦ dS p = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ P)
    (hcardT : ∀ k : ℕ, ((T.filter fun q ↦ dT q = k).card : ℝ) ≤ N' * ((k : ℝ) + 1) ^ P') :
    |boxCov D lo hi Q (fun x ↦ ∑ p ∈ S, g p x)
        (fun x ↦ (∑ q ∈ T, u q x) * (∑ q ∈ T, u q x))| ≤
      2 * B * N * shellConst P θ * (N' * shellConst (P + 1 + P') ϑ) ^ 2 := by
  have esq : (fun x : Fin D → ℝ ↦ (∑ q ∈ T, u q x) * (∑ q ∈ T, u q x)) =
      fun x ↦ ∑ j ∈ T ×ˢ T, u j.1 x * u j.2 x := by
    funext x
    rw [Finset.sum_mul_sum, Finset.sum_product]
  rw [esq]
  have hpair := abs_boxCov_sum_sum_le (D := D) (lo := lo) (hi := hi) S (T ×ˢ T) hQ g
    (fun j : ι' × ι' ↦ fun x ↦ u j.1 x * u j.2 x) hg
    (fun j hj ↦ (hu j.1 (Finset.mem_product.mp hj).1).mul
      (hu j.2 (Finset.mem_product.mp hj).2))
    (fun p j ↦ B * (θ ^ shellGap (min (dT j.1) (dT j.2)) (max (dT j.1) (dT j.2)) (dS p) *
      (ϑ ^ dT j.1 * ϑ ^ dT j.2)))
    (fun p hp j hj ↦ htriple p hp j.1 (Finset.mem_product.mp hj).1 j.2
      (Finset.mem_product.mp hj).2)
  refine hpair.trans ?_
  have e3 : ∑ p ∈ S, ∑ j ∈ T ×ˢ T,
      B * (θ ^ shellGap (min (dT j.1) (dT j.2)) (max (dT j.1) (dT j.2)) (dS p) *
        (ϑ ^ dT j.1 * ϑ ^ dT j.2)) =
      ∑ p ∈ S, ∑ q ∈ T, ∑ q' ∈ T,
        B * (θ ^ shellGap (min (dT q) (dT q')) (max (dT q) (dT q')) (dS p) *
          (ϑ ^ dT q * ϑ ^ dT q')) :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_product _ _ _
  rw [e3]
  exact sum_sum_sum_le_of_shellGap_decay S T dS dT
    (fun p q q' ↦ B * (θ ^ shellGap (min (dT q) (dT q')) (max (dT q) (dT q')) (dS p) *
      (ϑ ^ dT q * ϑ ^ dT q'))) hB hN hN' hθ0 hθ1 hϑ0 hϑ1 (fun _ _ _ _ _ _ ↦ le_rfl)
    hcardS hcardT

end

end Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D
