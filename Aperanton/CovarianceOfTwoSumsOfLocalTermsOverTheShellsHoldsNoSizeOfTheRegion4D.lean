/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
import Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
import Aperanton.BoxMarginalFirstAndSecondVariation4D

/-!
# The covariance of two sums of local terms over the shells holds no size of the region

Namespace
`Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The box mean `boxProbExpect` and the covariance `boxCov` of a box law with their rules of
linearity; the variance bound `L² / κ` of a Lipschitz function under a midpoint convex law
(`boxProbExpect_variance_le_of_midpoint_convex`) and the sign of the variance
(`boxVariance_nonneg`); the covariance of two finite sums from the covariances of the pairs
(`abs_boxCov_sum_sum_le`, root 2051); the series `shellConst p θ` of `(k + 1) ^ p θ ^ k`
(root 1985).

## What it proves

1. `abs_boxCov_le_of_lipschitz`: THE COVARIANCE OF TWO LIPSCHITZ FUNCTIONS. Under a law that is
   midpoint convex with the modulus `κ` on a box, two continuous functions that are `L_f`- and
   `L_g`-Lipschitz on the box (`L_f, L_g > 0`) have `|boxCov f g| ≤ L_f L_g / κ`.
2. `sum_le_of_shell_decay_poly`: a sum over a finite set of terms at most
   `B (d + 1) ^ P θ ^ d` in a distance `d`, with at most `N (k + 1) ^ p` points at the distance
   `k`, is at most `B N shellConst (P + p) θ`.
3. `card_filter_natDist_le`: with at most `N (k + 1) ^ P` points at the shell `k`, the points
   whose shell is at the distance `k` from a shell `m` are at most `2 N (m + 1) ^ P (k + 1) ^ P`.
4. `sum_sum_le_of_shell_decay`: THE DOUBLE SUM OVER THE SHELLS. For two finite sets with shells
   `dS`, `dT`, at most `N (k + 1) ^ P` and `N' (k + 1) ^ P'` points at the shell `k`, and
   numbers `c p q ≤ B θ ^ |dS p - dT q| ϑ ^ (dT q)`:
   `∑ p, ∑ q, c p q ≤ 2 B N N' shellConst P θ shellConst (P + P') ϑ`.
5. `abs_boxCov_sum_sum_shells_le`: THE COVARIANCE OF TWO SUMS OF LOCAL TERMS. If the covariance
   of the terms `g p` and `u q` is at most `B θ ^ |dS p - dT q| ϑ ^ (dT q)`, the covariance of
   the two sums is at most `2 B N N' shellConst P θ shellConst (P + P') ϑ`: no number of the
   terms and no number of the shells.
   `abs_boxProbExpect_sum_shells_le`: a sum of terms with means at most `B ϑ ^ (dT q)` has a
   mean of at most `B N' shellConst P' ϑ`.
6. `pair_bound_merge`: a bound `C w` for every pair and a bound `C θ ^ (d - 3) w` for the pairs
   at the distance `d ≥ 3` are together the bound `(C / θ ^ 3) θ ^ d w`, the form of 4 and 5.

## Its place

The data of a step of root 2153 ask the covariances of the dilation defect of a chart potential
(a sum over all the plaquettes and the coarse links of the region, with terms of one size) with
the changes of the potential between two frames (sums of local terms whose sizes fall with the
shell, because the frames move little far from the coarse link). The covariance of two terms on
shells that are `n + 3` apart falls like `θ ^ n` (root 2154); on near shells it is at most the
product of the Lipschitz constants over the modulus (statement 1). Statement 5 is the sum of
these over the pairs. It works towards the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

1: every dimension and box `a < b`, `κ > 0`. 2 to 6: every finite index set, every `P`, `P'`,
`0 ≤ θ < 1`, `0 ≤ ϑ < 1` (6: `0 < θ ≤ 1`).
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D

noncomputable section

/-! ## Section 1. The covariance of two Lipschitz functions under a midpoint convex law -/

/-- **THE COVARIANCE OF TWO LIPSCHITZ FUNCTIONS UNDER A MIDPOINT CONVEX LAW.** Under a law
    that is midpoint convex with the modulus `κ` on the box, two continuous functions that are
    `L_f`- and `L_g`-Lipschitz on the box have a covariance of at most `L_f L_g / κ`. -/
theorem abs_boxCov_le_of_lipschitz {D : ℕ} {a b κ L_f L_g : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hLf : 0 < L_f) (hLg : 0 < L_g) {W f g : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hf : Continuous f) (hg : Continuous g)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L_f * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |boxCov D a b W f g| ≤ L_f * L_g / κ := by
  obtain ⟨t, ht_pos, htL⟩ : ∃ t : ℝ, 0 < t ∧ t * L_f = L_g :=
    ⟨L_g / L_f, div_pos hLg hLf, div_mul_cancel₀ L_g hLf.ne'⟩
  have hp_c : Continuous fun x ↦ t * f x + g x := (continuous_const.mul hf).add hg
  have hm_c : Continuous fun x ↦ t * f x - g x := (continuous_const.mul hf).sub hg
  have hp_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(t * f x + g x) - (t * f y + g y)| ≤
        (2 * L_g) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro x y hx hy
    have h1 := mul_le_mul_of_nonneg_left (hf_lip x y hx hy) ht_pos.le
    have h2 := hg_lip x y hx hy
    have e : (t * f x + g x) - (t * f y + g y) = t * (f x - f y) + (g x - g y) := by ring
    have h3 := abs_add_le (t * (f x - f y)) (g x - g y)
    rw [abs_mul, abs_of_pos ht_pos] at h3
    rw [e]
    have e2 : t * (L_f * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) =
        L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
      rw [← mul_assoc, htL]
    linarith
  have hm_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(t * f x - g x) - (t * f y - g y)| ≤
        (2 * L_g) * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
    intro x y hx hy
    have h1 := mul_le_mul_of_nonneg_left (hf_lip x y hx hy) ht_pos.le
    have h2 := hg_lip x y hx hy
    have e : (t * f x - g x) - (t * f y - g y) = t * (f x - f y) + -(g x - g y) := by ring
    have h3 := abs_add_le (t * (f x - f y)) (-(g x - g y))
    rw [abs_mul, abs_of_pos ht_pos, abs_neg] at h3
    rw [e]
    have e2 : t * (L_f * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) =
        L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2) := by
      rw [← mul_assoc, htL]
    linarith
  have h2L : (0 : ℝ) ≤ 2 * L_g := by linarith
  have hVp := boxProbExpect_variance_le_of_midpoint_convex hlt hκ h2L hW hp_c hW_sc hp_lip
  have hVm := boxProbExpect_variance_le_of_midpoint_convex hlt hκ h2L hW hm_c hW_sc hm_lip
  have hNp := boxVariance_nonneg hlt hW hp_c
  have hNm := boxVariance_nonneg hlt hW hm_c
  have h1 : boxProbExpect D a b W
      (fun x ↦ (t * f x + g x) ^ 2 - (t * f x - g x) ^ 2) =
      boxProbExpect D a b W (fun x ↦ (t * f x + g x) ^ 2) -
        boxProbExpect D a b W (fun x ↦ (t * f x - g x) ^ 2) :=
    boxProbExpect_sub hW (hp_c.pow 2) (hm_c.pow 2)
  have h2 : boxProbExpect D a b W
      (fun x ↦ (t * f x + g x) ^ 2 - (t * f x - g x) ^ 2) =
      boxProbExpect D a b W (fun x ↦ (4 * t) * (f x * g x)) :=
    congrArg (boxProbExpect D a b W) (funext fun x ↦ by ring)
  have h3 : boxProbExpect D a b W (fun x ↦ (4 * t) * (f x * g x)) =
      (4 * t) * boxProbExpect D a b W (fun x ↦ f x * g x) :=
    boxProbExpect_const_mul hW (hf.mul hg) (4 * t)
  have hct : Continuous fun x ↦ t * f x := continuous_const.mul hf
  have e4 : boxProbExpect D a b W (fun x ↦ t * f x + g x) =
      t * boxProbExpect D a b W f + boxProbExpect D a b W g :=
    (boxProbExpect_add hW hct hg).trans
      (congrArg (fun r ↦ r + boxProbExpect D a b W g) (boxProbExpect_const_mul hW hf t))
  have e5 : boxProbExpect D a b W (fun x ↦ t * f x - g x) =
      t * boxProbExpect D a b W f - boxProbExpect D a b W g :=
    (boxProbExpect_sub hW hct hg).trans
      (congrArg (fun r ↦ r - boxProbExpect D a b W g) (boxProbExpect_const_mul hW hf t))
  rw [e4] at hVp hNp
  rw [e5] at hVm hNm
  have hrhs : (2 * L_g) ^ 2 / κ = 4 * t * (L_f * L_g / κ) := by
    rw [← htL]
    ring
  rw [hrhs] at hVp hVm
  have h4t : (0 : ℝ) < 4 * t := by linarith
  unfold boxCov
  rw [abs_le]
  constructor
  · have hkey : 4 * t * (-(L_f * L_g / κ)) ≤
        4 * t * (boxProbExpect D a b W (fun x ↦ f x * g x) -
          boxProbExpect D a b W f * boxProbExpect D a b W g) := by
      nlinarith
    exact le_of_mul_le_mul_left hkey h4t
  · have hkey : 4 * t * (boxProbExpect D a b W (fun x ↦ f x * g x) -
          boxProbExpect D a b W f * boxProbExpect D a b W g) ≤
        4 * t * (L_f * L_g / κ) := by
      nlinarith
    exact le_of_mul_le_mul_left hkey h4t

/-! ## Section 2. Sums over the shells -/

/-- **A sum over a region of terms with a power of the distance and a decay.** Terms at most
    `B (d + 1) ^ P θ ^ d` in a distance `d`, with at most `N (k + 1) ^ p` points at the distance
    `k`, have a sum of at most `B N shellConst (P + p) θ`. -/
theorem sum_le_of_shell_decay_poly {ι : Type*} (S : Finset ι) (d : ι → ℕ) (c : ι → ℝ)
    {B N θ : ℝ} {P p : ℕ} (hB : 0 ≤ B) (hN : 0 ≤ N) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (hc : ∀ q ∈ S, c q ≤ B * (((d q : ℝ) + 1) ^ P * θ ^ d q))
    (hcard : ∀ k : ℕ, ((S.filter fun q ↦ d q = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ p) :
    ∑ q ∈ S, c q ≤ B * N * shellConst (P + p) θ := by
  have hsum := summable_shell_weight (P + p) h0 h1
  calc ∑ q ∈ S, c q ≤ ∑ q ∈ S, B * (((d q : ℝ) + 1) ^ P * θ ^ d q) := Finset.sum_le_sum hc
    _ = ∑ k ∈ S.image d,
          (S.filter fun q ↦ d q = k).card • (B * (((k : ℝ) + 1) ^ P * θ ^ k)) :=
        Finset.sum_comp (fun k : ℕ ↦ B * (((k : ℝ) + 1) ^ P * θ ^ k)) d
    _ ≤ ∑ k ∈ S.image d, B * N * (((k : ℝ) + 1) ^ (P + p) * θ ^ k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [nsmul_eq_mul]
        calc ((S.filter fun q ↦ d q = k).card : ℝ) * (B * (((k : ℝ) + 1) ^ P * θ ^ k))
            ≤ N * ((k : ℝ) + 1) ^ p * (B * (((k : ℝ) + 1) ^ P * θ ^ k)) :=
              mul_le_mul_of_nonneg_right (hcard k)
                (mul_nonneg hB (mul_nonneg (by positivity) (pow_nonneg h0 k)))
          _ = B * N * (((k : ℝ) + 1) ^ (P + p) * θ ^ k) := by
              rw [pow_add]
              ring
    _ ≤ ∑' k : ℕ, B * N * (((k : ℝ) + 1) ^ (P + p) * θ ^ k) :=
        Summable.sum_le_tsum _
          (fun k _ ↦ mul_nonneg (mul_nonneg hB hN)
            (mul_nonneg (by positivity) (pow_nonneg h0 k)))
          (hsum.mul_left (B * N))
    _ = B * N * shellConst (P + p) θ := by
        rw [tsum_mul_left]
        rfl

/-- **The points at a distance from a shell.** With at most `N (k + 1) ^ P` points at the shell
    `k`, the points whose shell is at the distance `k` from the shell `m` are at most
    `2 N (m + 1) ^ P (k + 1) ^ P`. -/
theorem card_filter_natDist_le {ι : Type*} (S : Finset ι) (d : ι → ℕ) {N : ℝ} {P : ℕ}
    (hN : 0 ≤ N)
    (hcard : ∀ k : ℕ, ((S.filter fun p ↦ d p = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ P)
    (m k : ℕ) :
    ((S.filter fun p ↦ Nat.dist (d p) m = k).card : ℝ) ≤
      (2 * N * ((m : ℝ) + 1) ^ P) * ((k : ℝ) + 1) ^ P := by
  classical
  have hsub : (S.filter fun p ↦ Nat.dist (d p) m = k) ⊆
      (S.filter fun p ↦ d p = m + k) ∪ (S.filter fun p ↦ d p = m - k) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have h := hp.2
    unfold Nat.dist at h
    rcases Nat.le_total (d p) m with hle | hle
    · exact Or.inr ⟨hp.1, by omega⟩
    · exact Or.inl ⟨hp.1, by omega⟩
  have hc1 := hcard (m + k)
  have hc2 := hcard (m - k)
  have hle : ((S.filter fun p ↦ Nat.dist (d p) m = k).card : ℝ) ≤
      ((S.filter fun p ↦ d p = m + k).card : ℝ) + ((S.filter fun p ↦ d p = m - k).card : ℝ) := by
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmk : (0 : ℝ) ≤ (m : ℝ) * (k : ℝ) := mul_nonneg hm0 hk0
  have hb1 : (((m + k : ℕ) : ℝ) + 1) ^ P ≤ ((m : ℝ) + 1) ^ P * ((k : ℝ) + 1) ^ P := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ P
    push_cast
    nlinarith
  have hb2 : (((m - k : ℕ) : ℝ) + 1) ^ P ≤ ((m : ℝ) + 1) ^ P * ((k : ℝ) + 1) ^ P := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ P
    have h1 : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hb1 hN
  have h4 := mul_le_mul_of_nonneg_left hb2 hN
  linarith

/-- **THE DOUBLE SUM OVER THE SHELLS.** For two finite sets with shells `dS`, `dT`, at most
    `N (k + 1) ^ P` and `N' (k + 1) ^ P'` points at the shell `k`, and numbers
    `c p q ≤ B θ ^ |dS p - dT q| ϑ ^ (dT q)`, the double sum is at most
    `2 B N N' shellConst P θ shellConst (P + P') ϑ`. -/
theorem sum_sum_le_of_shell_decay {ι ι' : Type*} (S : Finset ι) (T : Finset ι')
    (dS : ι → ℕ) (dT : ι' → ℕ) (c : ι → ι' → ℝ) {B N N' θ ϑ : ℝ} {P P' : ℕ}
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hN' : 0 ≤ N') (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (hc : ∀ p ∈ S, ∀ q ∈ T, c p q ≤ B * (θ ^ Nat.dist (dS p) (dT q) * ϑ ^ dT q))
    (hcardS : ∀ k : ℕ, ((S.filter fun p ↦ dS p = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ P)
    (hcardT : ∀ k : ℕ, ((T.filter fun q ↦ dT q = k).card : ℝ) ≤ N' * ((k : ℝ) + 1) ^ P') :
    ∑ p ∈ S, ∑ q ∈ T, c p q ≤
      2 * B * N * N' * shellConst P θ * shellConst (P + P') ϑ := by
  have hsc : 0 ≤ shellConst P θ := shellConst_nonneg P hθ0
  have hinner : ∀ q ∈ T, ∑ p ∈ S, c p q ≤
      (2 * B * N * shellConst P θ) * ((((dT q : ℕ) : ℝ) + 1) ^ P * ϑ ^ dT q) := by
    intro q hq
    have h := sum_le_of_shell_decay_poly S (fun p ↦ Nat.dist (dS p) (dT q)) (fun p ↦ c p q)
      (B := B * ϑ ^ dT q) (N := 2 * N * (((dT q : ℕ) : ℝ) + 1) ^ P) (θ := θ) (P := 0)
      (p := P) (mul_nonneg hB (pow_nonneg hϑ0 _)) (by positivity) hθ0 hθ1
      (fun p hp ↦ by
        have h0 := hc p hp q hq
        calc c p q ≤ B * (θ ^ Nat.dist (dS p) (dT q) * ϑ ^ dT q) := h0
          _ = B * ϑ ^ dT q *
              ((((Nat.dist (dS p) (dT q) : ℕ) : ℝ) + 1) ^ 0 *
                θ ^ Nat.dist (dS p) (dT q)) := by ring)
      (fun k ↦ card_filter_natDist_le S dS hN hcardS (dT q) k)
    rw [Nat.zero_add] at h
    calc ∑ p ∈ S, c p q
        ≤ B * ϑ ^ dT q * (2 * N * (((dT q : ℕ) : ℝ) + 1) ^ P) * shellConst P θ := h
      _ = (2 * B * N * shellConst P θ) * ((((dT q : ℕ) : ℝ) + 1) ^ P * ϑ ^ dT q) := by ring
  rw [Finset.sum_comm]
  have houter := sum_le_of_shell_decay_poly T dT (fun q ↦ ∑ p ∈ S, c p q)
    (B := 2 * B * N * shellConst P θ) (N := N') (θ := ϑ) (P := P) (p := P')
    (by positivity) hN' hϑ0 hϑ1 hinner hcardT
  calc ∑ q ∈ T, ∑ p ∈ S, c p q ≤ 2 * B * N * shellConst P θ * N' * shellConst (P + P') ϑ :=
        houter
    _ = 2 * B * N * N' * shellConst P θ * shellConst (P + P') ϑ := by ring

/-! ## Section 3. The covariance and the mean of sums of local terms over the shells -/

/-- **THE COVARIANCE OF TWO SUMS OF LOCAL TERMS OVER THE SHELLS.** If the covariance of the
    terms `g p` and `u q` under a box law is at most `B θ ^ |dS p - dT q| ϑ ^ (dT q)`, with at
    most `N (k + 1) ^ P` terms `g` and `N' (k + 1) ^ P'` terms `u` at the shell `k`, then the
    covariance of the two sums is at most
    `2 B N N' shellConst P θ shellConst (P + P') ϑ`. -/
theorem abs_boxCov_sum_sum_shells_le {D : ℕ} {lo hi : ℝ} {ι ι' : Type*} (S : Finset ι)
    (T : Finset ι') (dS : ι → ℕ) (dT : ι' → ℕ) {Q : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (g : ι → (Fin D → ℝ) → ℝ) (u : ι' → (Fin D → ℝ) → ℝ)
    (hg : ∀ p ∈ S, Continuous (g p)) (hu : ∀ q ∈ T, Continuous (u q))
    {B N N' θ ϑ : ℝ} {P P' : ℕ} (hB : 0 ≤ B) (hN : 0 ≤ N) (hN' : 0 ≤ N')
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (hpair : ∀ p ∈ S, ∀ q ∈ T, |boxCov D lo hi Q (g p) (u q)| ≤
      B * (θ ^ Nat.dist (dS p) (dT q) * ϑ ^ dT q))
    (hcardS : ∀ k : ℕ, ((S.filter fun p ↦ dS p = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ P)
    (hcardT : ∀ k : ℕ, ((T.filter fun q ↦ dT q = k).card : ℝ) ≤ N' * ((k : ℝ) + 1) ^ P') :
    |boxCov D lo hi Q (fun x ↦ ∑ p ∈ S, g p x) (fun x ↦ ∑ q ∈ T, u q x)| ≤
      2 * B * N * N' * shellConst P θ * shellConst (P + P') ϑ :=
  (abs_boxCov_sum_sum_le S T hQ g u hg hu
    (fun p q ↦ B * (θ ^ Nat.dist (dS p) (dT q) * ϑ ^ dT q)) hpair).trans
    (sum_sum_le_of_shell_decay S T dS dT
      (fun p q ↦ B * (θ ^ Nat.dist (dS p) (dT q) * ϑ ^ dT q)) hB hN hN' hθ0 hθ1 hϑ0 hϑ1
      (fun _ _ _ _ ↦ le_rfl) hcardS hcardT)

/-- **The mean of a sum of local terms whose means fall with the shell.** -/
theorem abs_boxProbExpect_sum_shells_le {D : ℕ} {lo hi : ℝ} {ι' : Type*} (T : Finset ι')
    (dT : ι' → ℕ) {Q : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) (u : ι' → (Fin D → ℝ) → ℝ)
    (hu : ∀ q ∈ T, Continuous (u q)) {B N' ϑ : ℝ} {P' : ℕ} (hB : 0 ≤ B) (hN' : 0 ≤ N')
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (hmean : ∀ q ∈ T, |boxProbExpect D lo hi Q (u q)| ≤ B * ϑ ^ dT q)
    (hcardT : ∀ k : ℕ, ((T.filter fun q ↦ dT q = k).card : ℝ) ≤ N' * ((k : ℝ) + 1) ^ P') :
    |boxProbExpect D lo hi Q (fun x ↦ ∑ q ∈ T, u q x)| ≤ B * N' * shellConst P' ϑ := by
  refine (abs_boxProbExpect_sum_le T hQ u hu (fun q ↦ B * ϑ ^ dT q) hmean).trans ?_
  have h := sum_le_of_shell_decay_poly T dT (fun q ↦ B * ϑ ^ dT q) (B := B) (N := N')
    (θ := ϑ) (P := 0) (p := P') hB hN' hϑ0 hϑ1
    (fun q _ ↦ by rw [pow_zero, one_mul]) hcardT
  rw [Nat.zero_add] at h
  exact h

/-- **The bound of every pair and the bound of the far pairs, in one form.** A bound `C w` for
    every pair and a bound `C θ ^ (d - 3) w` for the pairs at the distance `d ≥ 3`, with
    `0 < θ ≤ 1`, give `(C / θ ^ 3) (θ ^ d w)` at every distance. -/
theorem pair_bound_merge {θ C w x : ℝ} {d : ℕ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (hw : 0 ≤ w) (hnear : x ≤ C * w) (hfar : 3 ≤ d → x ≤ C * θ ^ (d - 3) * w) :
    x ≤ C / θ ^ 3 * (θ ^ d * w) := by
  have hθ3 : 0 < θ ^ 3 := pow_pos hθ 3
  by_cases hd : 3 ≤ d
  · have h := hfar hd
    have e : θ ^ d = θ ^ (d - 3) * θ ^ 3 := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : C / θ ^ 3 * (θ ^ d * w) = C * θ ^ (d - 3) * w := by
      rw [e]
      field_simp
    rw [e2]
    exact h
  · have hd' : d ≤ 3 := by omega
    have hpow : θ ^ 3 ≤ θ ^ d := pow_le_pow_of_le_one hθ.le hθ1 hd'
    have h1 : C * w ≤ C / θ ^ 3 * (θ ^ d * w) := by
      have h2 : C * w = C / θ ^ 3 * (θ ^ 3 * w) := by
        field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hw)
        (div_nonneg hC hθ3.le)
    exact hnear.trans h1

end

end Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D
