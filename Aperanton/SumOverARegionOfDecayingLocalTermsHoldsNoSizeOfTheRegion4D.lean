/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A sum over a region of terms that decay with a distance holds no size of the region

Namespace `Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D`.

## What it proves

* `add_one_pow_le`: `(k + 1) ^ p ≤ 2 ^ p (1 + k ^ p)` for every natural `k`.
* `summable_shell_weight`: for `0 ≤ θ < 1` the series of `(k + 1) ^ p θ ^ k` converges.
* `shellConst p θ`: its sum, a number that depends on `p` and `θ` alone.
* `abs_sum_le_of_shell_decay`: THE SUM OVER A REGION. For a finite set `S` of any type, a
  distance `d : S → ℕ`, numbers `c q` with `|c q| ≤ B θ ^ (d q)`, and the count of the points
  at each distance `k` at most `N (k + 1) ^ p`:
  `|∑ q ∈ S, c q| ≤ B N shellConst p θ`. The right side does not hold the number of the points
  of `S`.

## How it is used

Root 1980 bounds the covariance and the second response of a pickup with a term at the distance
`M` by a multiple of `ρ ^ M` (and of `ρ ^ (M / 2)` after the choice of the tilt). In four
dimensions the number of the local terms at the distance `k` from a link is at most a multiple
of `(k + 1) ^ 3`. So the response of the mean of a sum of local terms over a region, which the
second variation of the pinned block of a rung asks (root 1010), has a bound with no size of
the region.

## Its strength

Every finite index set, every distance, every `p`, every `0 ≤ θ < 1`.
-/

namespace Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D

set_option autoImplicit false

noncomputable section

/-- `(k + 1) ^ p ≤ 2 ^ p (1 + k ^ p)`. -/
theorem add_one_pow_le (p k : ℕ) : ((k : ℝ) + 1) ^ p ≤ 2 ^ p * (1 + (k : ℝ) ^ p) := by
  have h2 : (0 : ℝ) ≤ 2 ^ p := by positivity
  have hkp : (0 : ℝ) ≤ (k : ℝ) ^ p := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    simp only [Nat.cast_zero, zero_add, one_pow]
    nlinarith [mul_nonneg h2 (pow_nonneg (le_refl (0 : ℝ)) p)]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc ((k : ℝ) + 1) ^ p ≤ (2 * (k : ℝ)) ^ p :=
          pow_le_pow_left₀ (by positivity) (by linarith) p
      _ = 2 ^ p * (k : ℝ) ^ p := mul_pow _ _ _
      _ ≤ 2 ^ p * (1 + (k : ℝ) ^ p) := by nlinarith

/-- The series of `(k + 1) ^ p θ ^ k` converges for `0 ≤ θ < 1`. -/
theorem summable_shell_weight (p : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * θ ^ k := by
  have hg : Summable fun k : ℕ ↦ θ ^ k := summable_geometric_of_lt_one h0 h1
  have hp : Summable fun k : ℕ ↦ (k : ℝ) ^ p * θ ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one p (by rwa [Real.norm_of_nonneg h0])
  have hm : Summable fun k : ℕ ↦ 2 ^ p * (θ ^ k + (k : ℝ) ^ p * θ ^ k) :=
    (hg.add hp).mul_left (2 ^ p)
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (pow_nonneg h0 k)) (fun k ↦ ?_) hm
  calc ((k : ℝ) + 1) ^ p * θ ^ k ≤ 2 ^ p * (1 + (k : ℝ) ^ p) * θ ^ k :=
        mul_le_mul_of_nonneg_right (add_one_pow_le p k) (pow_nonneg h0 k)
    _ = 2 ^ p * (θ ^ k + (k : ℝ) ^ p * θ ^ k) := by ring

/-- The sum of the series of `(k + 1) ^ p θ ^ k`. -/
def shellConst (p : ℕ) (θ : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ p * θ ^ k

theorem shellConst_nonneg (p : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) : 0 ≤ shellConst p θ :=
  tsum_nonneg fun k ↦ mul_nonneg (by positivity) (pow_nonneg h0 k)

/-- **The sum over a region.** Terms that decay as `θ ^ distance`, with the points at each
    distance `k` at most `N (k + 1) ^ p` in number, have a sum that is bounded with no size of
    the region. -/
theorem abs_sum_le_of_shell_decay {ι : Type*} (S : Finset ι) (d : ι → ℕ) (c : ι → ℝ)
    {B N θ : ℝ} {p : ℕ} (hB : 0 ≤ B) (hN : 0 ≤ N) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (hc : ∀ q ∈ S, |c q| ≤ B * θ ^ d q)
    (hcard : ∀ k : ℕ, ((S.filter fun q ↦ d q = k).card : ℝ) ≤ N * ((k : ℝ) + 1) ^ p) :
    |∑ q ∈ S, c q| ≤ B * N * shellConst p θ := by
  have hsum := summable_shell_weight p h0 h1
  calc |∑ q ∈ S, c q| ≤ ∑ q ∈ S, |c q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ S, B * θ ^ d q := Finset.sum_le_sum hc
    _ = ∑ k ∈ S.image d, (S.filter fun q ↦ d q = k).card • (B * θ ^ k) :=
        Finset.sum_comp (fun k ↦ B * θ ^ k) d
    _ ≤ ∑ k ∈ S.image d, B * N * (((k : ℝ) + 1) ^ p * θ ^ k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [nsmul_eq_mul]
        calc ((S.filter fun q ↦ d q = k).card : ℝ) * (B * θ ^ k)
            ≤ N * ((k : ℝ) + 1) ^ p * (B * θ ^ k) :=
              mul_le_mul_of_nonneg_right (hcard k) (mul_nonneg hB (pow_nonneg h0 k))
          _ = B * N * (((k : ℝ) + 1) ^ p * θ ^ k) := by ring
    _ ≤ ∑' k : ℕ, B * N * (((k : ℝ) + 1) ^ p * θ ^ k) :=
        Summable.sum_le_tsum _
          (fun k _ ↦ mul_nonneg (mul_nonneg hB hN)
            (mul_nonneg (by positivity) (pow_nonneg h0 k)))
          (hsum.mul_left (B * N))
    _ = B * N * shellConst p θ := by
        rw [tsum_mul_left]
        rfl

end

end Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
