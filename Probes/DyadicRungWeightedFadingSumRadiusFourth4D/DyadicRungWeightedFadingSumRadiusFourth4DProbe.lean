import Aperanton.DyadicRungWeightedFadingSumRadiusFourth4D

open Finset
open Aperanton.DyadicRungWeightedFadingSumRadiusFourth4D

/-- The powers of two below `3` among the first three add up to at most `2 * 3`. -/
example : (∑ j ∈ Finset.range 3, (if (2 : ℝ) ^ j < 3 then (2 : ℝ) ^ j else 0)) ≤ 2 * 3 :=
  (sum_two_pow_below_le (by norm_num) 3).1

/-- The known answer of the power bound at the power `0`: `θ^N ≤ 1`. -/
example {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (N : ℕ) : θ ^ N ≤ 1 := by
  have h := natCast_pow_mul_pow_le hθ0 hθ1 0 N
  simpa using h

/-- The known answer of the sum over the rungs with one rung, no fading and `ρ ≤ 1`: the
    rung `0` alone weighs `1`, and the bound is `2 / ρ^4`. -/
example (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : (1 : ℝ) ≤ 2 / ρ ^ 4 := by
  have h := sum_sixteenth_pow_mul_le (K₅ := 0) (g := fun _ ↦ (1 : ℝ)) hρ le_rfl
    (fun _ ↦ le_rfl)
    (fun j hj ↦ absurd hj (not_lt.mpr (hρ1.trans (one_le_pow₀ one_le_two)))) 1
  simpa using h

/-- The sum over any number of rungs is bounded with a constant that does not depend on the
    number of rungs. -/
example (ρ : ℝ) (hρ : 0 < ρ) (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 16 : ℝ) ^ j * (0 : ℝ) ≤ (2 * 0 + 2) / ρ ^ 4 :=
  sum_sixteenth_pow_mul_le (K₅ := 0) (g := fun _ ↦ (0 : ℝ)) hρ le_rfl
    (fun _ ↦ zero_le_one) (fun j _ ↦ by simp) J
