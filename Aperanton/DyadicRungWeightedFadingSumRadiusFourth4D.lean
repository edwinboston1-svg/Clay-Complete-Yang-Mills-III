/-
  Aperanton.DyadicRungWeightedFadingSumRadiusFourth4D
  The sum over the rungs: weights `16^{-j}` times fading factors that decay at a fixed rate
  below one in the number of shells `ρ / 2^j` add up to at most a constant over `ρ^4`.
-/
import Aperanton.LayerChainConditionalMeanGlobalSlope4D

/-!
# The sum over the dyadic rungs of weights `16^{-j}` times fading factors

At the rung `j` the blocks have the side `2^j`; a pickup of the cell field carries the weight
`16^{-j}`, and between the origin and the radius `ρ` there are about `ρ / 2^j` shells of
blocks. A fading factor `g j` that is at most `1` at every rung and decays at a fixed rate
`θ < 1` in the number of shells gives a total of order `ρ^{-4}`.

WHAT THE MODULE PROVES.

* `DRS0` (`sum_two_pow_below_le`). The powers of two below `ρ` add up to at most `2 ρ`.
* `DRS1` (`sum_dyadic_above_le`, `sum_dyadic_above_le_two`). The numbers `ρ / 2^j` over the
  `j` with `ρ ≤ 2^j` add up to at most `2`.
* `DRS2` (`sum_sixteenth_pow_mul_le`). THE SUM OVER THE RUNGS: for `ρ > 0`, `K₅ ≥ 0` and
  `g : ℕ → ℝ` with `g j ≤ 1` and `g j ≤ K₅ (2^j / ρ)^5` whenever `2^j < ρ`, for every `J`,
  `Σ_{j < J} (1/16)^j g j ≤ (2 K₅ + 2) / ρ^4`.
* `DRS3` (`natCast_pow_mul_pow_le`). For `0 < θ < 1` and natural numbers `n`, `N`:
  `N^n θ^N ≤ n! / (-log θ)^n`.
* `DRS4` (`sum_sixteenth_pow_mul_fading_le`). THE SAME FROM A RATE: for `0 < θ < 1`, `A ≥ 0`,
  numbers of shells `Nsh j` with `ρ ≤ 2^j (Nsh j + 1)` and `g j ≤ A θ^(Nsh j)` whenever
  `2^j < ρ`, and `g j ≤ 1`: `Σ_{j < J} (1/16)^j g j ≤ (2 A (120 / (θ (-log θ)^5)) + 2) / ρ^4`.

THE DOMAIN OF THE THEOREMS. Real numbers and finite sums; `ρ > 0`; every number `J` of rungs
(the bound does not depend on `J`); no measure and no lattice.
-/

open Finset

namespace Aperanton.DyadicRungWeightedFadingSumRadiusFourth4D

/-! ## Section 0 (`DRS0`, `DRS1`). Powers of two on one side of `ρ` -/

/-- **`DRS0` (`sum_two_pow_below_le`).** The powers of two below `ρ` add up to at most `2 ρ`
    (and the first `J` of them to at most `2^J`). -/
theorem sum_two_pow_below_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ J : ℕ,
      (∑ j ∈ Finset.range J, (if (2 : ℝ) ^ j < ρ then (2 : ℝ) ^ j else 0)) ≤ 2 * ρ ∧
        (∑ j ∈ Finset.range J, (if (2 : ℝ) ^ j < ρ then (2 : ℝ) ^ j else 0)) ≤ (2 : ℝ) ^ J
  | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
      exact ⟨by linarith, zero_le_one⟩
  | J + 1 => by
      obtain ⟨h1, h2⟩ := sum_two_pow_below_le hρ J
      have hp : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      have e : (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J := by
        rw [pow_succ]
        ring
      rw [Finset.sum_range_succ, e]
      split_ifs with hc
      · constructor <;> linarith
      · constructor <;> linarith

/-- **`DRS1` (`sum_dyadic_above_le`).** The numbers `ρ / 2^j` over the `j < J` with
    `ρ ≤ 2^j`, with the invariant of the induction. -/
theorem sum_dyadic_above_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ J : ℕ,
      (∑ j ∈ Finset.range J, (if (2 : ℝ) ^ j < ρ then 0 else ρ / (2 : ℝ) ^ j)) ≤
        max 0 (2 - 2 * (ρ / (2 : ℝ) ^ J))
  | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty]
      exact le_max_left _ _
  | J + 1 => by
      have ih := sum_dyadic_above_le hρ J
      have hp : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ρ / (2 : ℝ) ^ J := ⟨_, rfl⟩
      have hu0 : 0 < u := by
        rw [hu]
        positivity
      have e : ρ / (2 : ℝ) ^ (J + 1) = u / 2 := by
        rw [hu, pow_succ]
        ring
      rw [Finset.sum_range_succ, e]
      rw [← hu] at ih ⊢
      split_ifs with hc
      · rw [add_zero]
        exact ih.trans (max_le_max le_rfl (by linarith))
      · have hu1 : u ≤ 1 := by
          rw [hu, div_le_one hp]
          exact not_lt.mp hc
        have h2 : max 0 (2 - 2 * u) = 2 - 2 * u := max_eq_right (by linarith)
        rw [h2] at ih
        exact le_trans (by linarith) (le_max_right _ _)

/-- **`DRS1` (`sum_dyadic_above_le_two`).** The numbers `ρ / 2^j` over the `j` with
    `ρ ≤ 2^j` add up to at most `2`. -/
theorem sum_dyadic_above_le_two {ρ : ℝ} (hρ : 0 < ρ) (J : ℕ) :
    (∑ j ∈ Finset.range J, (if (2 : ℝ) ^ j < ρ then 0 else ρ / (2 : ℝ) ^ j)) ≤ 2 := by
  have h := sum_dyadic_above_le hρ J
  have hp : (0 : ℝ) < ρ / (2 : ℝ) ^ J := by positivity
  exact h.trans (max_le (by norm_num) (by linarith))

/-! ## Section 1 (`DRS2`). The sum over the rungs -/

/-- **`DRS2` (`sum_sixteenth_pow_mul_le`).** THE SUM OVER THE RUNGS OF THE WEIGHTS `16^{-j}`
    TIMES FADING FACTORS THAT BEAT THE FIFTH POWER OF THE NUMBER OF SHELLS. -/
theorem sum_sixteenth_pow_mul_le {ρ K₅ : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K₅) {g : ℕ → ℝ}
    (hg1 : ∀ j, g j ≤ 1)
    (hfade : ∀ j, (2 : ℝ) ^ j < ρ → g j ≤ K₅ * ((2 : ℝ) ^ j / ρ) ^ 5) (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 16 : ℝ) ^ j * g j ≤ (2 * K₅ + 2) / ρ ^ 4 := by
  have hρ4 : (0 : ℝ) < ρ ^ 4 := by positivity
  have hρ5 : (0 : ℝ) < ρ ^ 5 := by positivity
  have hterm : ∀ j : ℕ, (1 / 16 : ℝ) ^ j * g j ≤
      K₅ * (if (2 : ℝ) ^ j < ρ then (2 : ℝ) ^ j else 0) / ρ ^ 5 +
        (if (2 : ℝ) ^ j < ρ then 0 else ρ / (2 : ℝ) ^ j) / ρ ^ 4 := by
    intro j
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ j := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 / 16 : ℝ) ^ j := ⟨_, rfl⟩
    have hp : 0 < x := by
      rw [hx]
      positivity
    have ht0 : 0 < t := by
      rw [ht]
      positivity
    have hx4 : t * x ^ 4 = 1 := by
      rw [ht, hx, ← pow_mul, mul_comm j 4, pow_mul, ← mul_pow]
      norm_num
    have hfj : x < ρ → g j ≤ K₅ * (x / ρ) ^ 5 := by
      intro hc
      rw [hx] at hc ⊢
      exact hfade j hc
    rw [← hx, ← ht]
    split_ifs with hc
    · have hf := hfj hc
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ hρ5] at hf
      have h1 := mul_le_mul_of_nonneg_left hf ht0.le
      have e : t * (K₅ * x ^ 5) = K₅ * x * (t * x ^ 4) := by ring
      rw [e, hx4, mul_one] at h1
      rw [zero_div, add_zero, le_div_iff₀ hρ5]
      linarith
    · have hρx : ρ ≤ x := not_lt.mp hc
      have hρx3 : ρ ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hρ.le hρx 3
      have h1 : t * g j ≤ t := by
        have h0 := mul_le_mul_of_nonneg_left (hg1 j) ht0.le
        linarith
      have h2 := mul_le_mul_of_nonneg_left hρx3
        (mul_nonneg (mul_nonneg ht0.le hp.le) hρ.le)
      have e : t * x * ρ * x ^ 3 = ρ * (t * x ^ 4) := by ring
      rw [e, hx4, mul_one] at h2
      have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hρ4.le hp.le)
      rw [mul_zero, zero_div, zero_add, le_div_iff₀ hρ4, le_div_iff₀ hp]
      linarith
  have hS1 := (sum_two_pow_below_le hρ.le J).1
  have hS2 := sum_dyadic_above_le_two hρ J
  have hsum : ∑ j ∈ Finset.range J, (1 / 16 : ℝ) ^ j * g j ≤
      K₅ * (∑ j ∈ Finset.range J, (if (2 : ℝ) ^ j < ρ then (2 : ℝ) ^ j else 0)) / ρ ^ 5 +
        (∑ j ∈ Finset.range J, (if (2 : ℝ) ^ j < ρ then 0 else ρ / (2 : ℝ) ^ j)) / ρ ^ 4 := by
    have h0 := Finset.sum_le_sum (s := Finset.range J) fun j _ ↦ hterm j
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum] at h0
    exact h0
  have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS1 hK) hρ5.le
  have h4 := div_le_div_of_nonneg_right hS2 hρ4.le
  have e : K₅ * (2 * ρ) / ρ ^ 5 + 2 / ρ ^ 4 = (2 * K₅ + 2) / ρ ^ 4 := by
    rw [div_add_div _ _ hρ5.ne' hρ4.ne', div_eq_div_iff (mul_pos hρ5 hρ4).ne' hρ4.ne']
    ring
  linarith

/-! ## Section 2 (`DRS3`, `DRS4`). From a rate below one -/

/-- **`DRS3` (`natCast_pow_mul_pow_le`).** A power of `N` times `θ^N` is bounded. -/
theorem natCast_pow_mul_pow_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (n N : ℕ) :
    (N : ℝ) ^ n * θ ^ N ≤ (n.factorial : ℝ) / (-Real.log θ) ^ n := by
  have hs : 0 < -Real.log θ := by
    have h0 := Real.log_neg hθ0 hθ1
    linarith
  have hsn : 0 < (-Real.log θ) ^ n := pow_pos hs n
  have hfact : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hx0 : 0 ≤ -Real.log θ * N := mul_nonneg hs.le (Nat.cast_nonneg N)
  have h1 := Real.pow_div_factorial_le_exp (-Real.log θ * N) hx0 n
  rw [div_le_iff₀ hfact] at h1
  have hθN : θ ^ N = Real.exp (N * Real.log θ) := by
    rw [Real.exp_nat_mul, Real.exp_log hθ0]
  have hprod : Real.exp (-Real.log θ * N) * θ ^ N = 1 := by
    rw [hθN, ← Real.exp_add]
    have e : -Real.log θ * N + N * Real.log θ = 0 := by ring
    rw [e, Real.exp_zero]
  have hθN0 : 0 ≤ θ ^ N := pow_nonneg hθ0.le N
  have h2 := mul_le_mul_of_nonneg_right h1 hθN0
  have e2 : Real.exp (-Real.log θ * N) * (n.factorial : ℝ) * θ ^ N =
      (n.factorial : ℝ) * (Real.exp (-Real.log θ * N) * θ ^ N) := by ring
  rw [e2, hprod, mul_one, mul_pow] at h2
  rw [le_div_iff₀ hsn]
  linarith

/-- **`DRS4` (`sum_sixteenth_pow_mul_fading_le`).** THE SUM OVER THE RUNGS FROM A FADING RATE
    `θ < 1` IN THE NUMBER OF SHELLS. -/
theorem sum_sixteenth_pow_mul_fading_le {θ A ρ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hA : 0 ≤ A) (hρ : 0 < ρ) {g : ℕ → ℝ} {Nsh : ℕ → ℕ}
    (hg1 : ∀ j, g j ≤ 1)
    (hfade : ∀ j, (2 : ℝ) ^ j < ρ → g j ≤ A * θ ^ (Nsh j))
    (hshell : ∀ j, (2 : ℝ) ^ j < ρ → ρ ≤ (2 : ℝ) ^ j * ((Nsh j : ℝ) + 1)) (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 16 : ℝ) ^ j * g j ≤
      (2 * (A * ((120 : ℝ) / (θ * (-Real.log θ) ^ 5))) + 2) / ρ ^ 4 := by
  have hs : 0 < -Real.log θ := by
    have h0 := Real.log_neg hθ0 hθ1
    linarith
  have hs5 : 0 < (-Real.log θ) ^ 5 := pow_pos hs 5
  have hK : 0 ≤ A * ((120 : ℝ) / (θ * (-Real.log θ) ^ 5)) :=
    mul_nonneg hA (div_nonneg (by norm_num) (mul_pos hθ0 hs5).le)
  refine sum_sixteenth_pow_mul_le hρ hK hg1 ?_ J
  intro j hj
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Nsh j := ⟨_, rfl⟩
  have hf := hfade j hj
  have hsh := hshell j hj
  rw [← hN] at hf hsh
  have hθN : 0 ≤ θ ^ N := pow_nonneg hθ0.le N
  have hC := natCast_pow_mul_pow_le hθ0 hθ1 5 (N + 1)
  have h120 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h120, le_div_iff₀ hs5] at hC
  push_cast at hC
  rw [pow_succ θ N] at hC
  have hC5 : θ ^ N * ((N : ℝ) + 1) ^ 5 ≤ 120 / (θ * (-Real.log θ) ^ 5) := by
    rw [le_div_iff₀ (mul_pos hθ0 hs5)]
    linarith
  have hr : 1 ≤ (2 : ℝ) ^ j * ((N : ℝ) + 1) / ρ := (one_le_div hρ).mpr hsh
  have hr5 : 1 ≤ ((2 : ℝ) ^ j * ((N : ℝ) + 1) / ρ) ^ 5 := one_le_pow₀ hr
  have e5 : ((2 : ℝ) ^ j * ((N : ℝ) + 1) / ρ) ^ 5 =
      ((2 : ℝ) ^ j / ρ) ^ 5 * ((N : ℝ) + 1) ^ 5 := by ring
  rw [e5] at hr5
  have hq5 : 0 ≤ ((2 : ℝ) ^ j / ρ) ^ 5 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hr5 (mul_nonneg hA hθN)
  have h2 := mul_le_mul_of_nonneg_left hC5 (mul_nonneg hA hq5)
  linarith

end Aperanton.DyadicRungWeightedFadingSumRadiusFourth4D
