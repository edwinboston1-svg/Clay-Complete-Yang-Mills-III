import Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D

set_option autoImplicit false

open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D

/- FORGED CONTROL. A false claim that must be rejected: the rise along the powers of one
   element claimed from the ceiling of the second differences alone, with no minimum at the
   start. ARGUED on the integers written as a multiplicative group, with `w` the generator,
   `v` the unit, `F (wᵏ) = k` and `c = 0`: every second difference
   `F (wᵏ⁺¹) + F (wᵏ⁻¹) − 2 F (wᵏ)` is `0`, and `F (wⁿ) − F (1) = n`, which is above
   `0 · n (n + 1) / 2 = 0` at every `n ≥ 1`. The hypothesis the claim leaves out,
   `F v ≤ F (v w⁻¹)`, reads `0 ≤ −1` there. The statement that holds is taken from the
   module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] {F : G → ℝ} {v w : G} {c : ℝ}
    (hceil : ∀ k : ℕ, F (v * w ^ k * w) + F (v * w ^ k * w⁻¹) - 2 * F (v * w ^ k) ≤ c)
    (n : ℕ) :
    F (v * w ^ n) - F v ≤ c * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
  have htrue := fun hmin : F v ≤ F (v * w⁻¹) ↦ pow_rise_le hceil hmin n
  exact htrue
