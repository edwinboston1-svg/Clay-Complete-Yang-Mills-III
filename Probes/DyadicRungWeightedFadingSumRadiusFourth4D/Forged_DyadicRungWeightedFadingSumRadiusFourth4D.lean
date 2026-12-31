import Aperanton.DyadicRungWeightedFadingSumRadiusFourth4D

open Finset
open Aperanton.DyadicRungWeightedFadingSumRadiusFourth4D

/- FORGED CONTROL. A false claim that must be rejected: the sum over the rungs is claimed with
   the constant `2 K₅ + 1` in the place of `2 K₅ + 2` (at `K₅ = 0`, `ρ = 1` and `g = 1` the sum
   over two rungs is `1 + 1/16`, above `1`). -/
example {ρ K₅ : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K₅) {g : ℕ → ℝ} (hg1 : ∀ j, g j ≤ 1)
    (hfade : ∀ j, (2 : ℝ) ^ j < ρ → g j ≤ K₅ * ((2 : ℝ) ^ j / ρ) ^ 5) (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 16 : ℝ) ^ j * g j ≤ (2 * K₅ + 1) / ρ ^ 4 :=
  sum_sixteenth_pow_mul_le hρ hK hg1 hfade J
