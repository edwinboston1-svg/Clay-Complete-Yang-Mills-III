/-
  Aperanton.OneStepDerivativeFromTwoReadingsWithOneDerivative4D
  The derivative of the one-step coupling map from two readings that are regular changes with
  one derivative: it is within a second-order bound of one.
-/
import Aperanton.OneStepCouplingFromTwoReadingsThatAreRegularChanges4D

set_option linter.style.header false

/-!
# The derivative of the one-step coupling from two readings with one derivative

`OneStepCouplingFromTwoReadingsThatAreRegularChanges4D` gives the one-step map `S` to second
order from two readings matched by `S`. The slope of the box test under a matching along the
flow asks one derivative more: the bounds `|S' − 1| ≤ ε_j` along the orbit. Here that derivative
is derived from the derivatives of the two readings and of the matching error.

* `deriv_mul_eq_of_matched_readings`: the chain rule of a matched pair,
  `s' (S b) · S' (b) = l' (b) + e' (b)`.
* `abs_step_deriv_sub_one_le`: with `|l' − 1| ≤ A₁ / b²`, `|s' − 1| ≤ A₂ / x²` at `x ≥ b / 2`,
  `|e'| ≤ E' / b²` and `4 A₂ / b² ≤ 1 / 2`: `|S' − 1| ≤ 2 (A₁ + 4 A₂ + E') / b²`.
* `abs_deriv_step_sub_one_le_of_two_readings`: the same for reading functions on `[β₁, ∞)` and a
  map `S` with a bounded displacement, at every `b > 2 β₁` with `b ≥ 2 D₀`.
-/

namespace Aperanton.OneStepDerivativeFromTwoReadingsWithOneDerivative4D

open Filter Topology

/-- **The chain rule of a matched pair of readings.** If `s (S y) = l y + e y` near `b`, then
`s' · S' = l' + e'` for the derivatives at `S b` and `b`. -/
theorem deriv_mul_eq_of_matched_readings {l s S e : ℝ → ℝ} {l' s' S' e' b : ℝ}
    (hl : HasDerivAt l l' b) (hs : HasDerivAt s s' (S b)) (hS : HasDerivAt S S' b)
    (he : HasDerivAt e e' b) (hm : (fun y => s (S y)) =ᶠ[𝓝 b] fun y => l y + e y) :
    s' * S' = l' + e' := by
  have h1 : HasDerivAt (fun y => s (S y)) (s' * S') b := hs.comp b hS
  have h2 : HasDerivAt (fun y => l y + e y) (l' + e') b := hl.add he
  exact h1.unique (h2.congr_of_eventuallyEq hm)

/-- **The derivative of the one-step map is within a second-order bound of one.** -/
theorem abs_step_deriv_sub_one_le {l' s' S' e' A₁ A₂ E' b x : ℝ} (hb : 0 < b) (hx : b / 2 ≤ x)
    (hchain : s' * S' = l' + e')
    (hl' : |l' - 1| ≤ A₁ / b ^ 2) (hs' : |s' - 1| ≤ A₂ / x ^ 2) (he' : |e'| ≤ E' / b ^ 2)
    (hsmall : 4 * A₂ / b ^ 2 ≤ 1 / 2) :
    |S' - 1| ≤ 2 * (A₁ + 4 * A₂ + E') / b ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hb2 : 0 < b ^ 2 := by positivity
  have hx2 : 0 < x ^ 2 := by positivity
  have hA₂ : 0 ≤ A₂ := by
    have h := le_trans (abs_nonneg _) hs'
    by_contra hneg
    rw [not_le] at hneg
    have := div_neg_of_neg_of_pos hneg hx2
    linarith
  have hs1 : |s' - 1| ≤ 4 * A₂ / b ^ 2 := by
    refine hs'.trans ?_
    rw [div_le_div_iff₀ hx2 hb2]
    have h2x : b ≤ 2 * x := by linarith
    have hxb : b ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ hb.le h2x 2
    have h3 : A₂ * b ^ 2 ≤ A₂ * (2 * x) ^ 2 := mul_le_mul_of_nonneg_left hxb hA₂
    have h4 : A₂ * (2 * x) ^ 2 = 4 * A₂ * x ^ 2 := by ring
    linarith
  have hs_half : 1 / 2 ≤ s' := by
    have := (abs_le.mp (hs1.trans hsmall)).1
    linarith
  have hs_pos : 0 < s' := by linarith
  have hnum : |l' + e' - s'| ≤ (A₁ + 4 * A₂ + E') / b ^ 2 := by
    obtain ⟨h1a, h1b⟩ := abs_le.mp hl'
    obtain ⟨h2a, h2b⟩ := abs_le.mp he'
    obtain ⟨h3a, h3b⟩ := abs_le.mp hs1
    have e2 : (A₁ + 4 * A₂ + E') / b ^ 2 = A₁ / b ^ 2 + E' / b ^ 2 + 4 * A₂ / b ^ 2 := by ring
    rw [e2, abs_le]
    constructor <;> linarith
  have hS1 : S' - 1 = (l' + e' - s') / s' := by
    rw [← hchain]
    field_simp
  have hC : 0 ≤ (A₁ + 4 * A₂ + E') / b ^ 2 := le_trans (abs_nonneg _) hnum
  rw [hS1, abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
  have e3 : 2 * (A₁ + 4 * A₂ + E') / b ^ 2 = 2 * ((A₁ + 4 * A₂ + E') / b ^ 2) := by ring
  rw [e3]
  nlinarith

/-- **M3 with one derivative.** For reading functions on `[β₁, ∞)` with derivatives within
`A₁ / b²` and `A₂ / x²` of one, matched by a map `S` with a displacement at most `D₀` and an error
whose derivative is at most `E' / b²`: at every `b > 2 β₁` with `b ≥ 2 D₀` and
`4 A₂ / b² ≤ 1 / 2`, the derivative of `S` is within `2 (A₁ + 4 A₂ + E') / b²` of one. -/
theorem abs_deriv_step_sub_one_le_of_two_readings {l s S e l' s' S' e' : ℝ → ℝ}
    {A₁ A₂ E' D₀ β₁ : ℝ} (hβ₁ : 0 < β₁)
    (hl : ∀ b, β₁ ≤ b → HasDerivAt l (l' b) b)
    (hs : ∀ x, β₁ ≤ x → HasDerivAt s (s' x) x)
    (hS : ∀ b, β₁ ≤ b → HasDerivAt S (S' b) b)
    (he : ∀ b, β₁ ≤ b → HasDerivAt e (e' b) b)
    (hm : ∀ b, β₁ ≤ b → s (S b) = l b + e b)
    (hD : ∀ b, β₁ ≤ b → |S b - b| ≤ D₀)
    (hl' : ∀ b, β₁ ≤ b → |l' b - 1| ≤ A₁ / b ^ 2)
    (hs' : ∀ x, β₁ ≤ x → |s' x - 1| ≤ A₂ / x ^ 2)
    (he' : ∀ b, β₁ ≤ b → |e' b| ≤ E' / b ^ 2)
    {b : ℝ} (hb1 : 2 * β₁ < b) (hbD : 2 * D₀ ≤ b) (hsmall : 4 * A₂ / b ^ 2 ≤ 1 / 2) :
    |S' b - 1| ≤ 2 * (A₁ + 4 * A₂ + E') / b ^ 2 := by
  have hbβ : β₁ ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hx : b / 2 ≤ S b := by
    have := (abs_le.mp (hD b hbβ)).1
    linarith
  have hxβ : β₁ ≤ S b := by linarith
  have hev : (fun y => s (S y)) =ᶠ[𝓝 b] fun y => l y + e y := by
    have hnear : ∀ᶠ y in 𝓝 b, β₁ ≤ y :=
      (eventually_gt_nhds (by linarith : β₁ < b)).mono fun y hy => le_of_lt hy
    exact hnear.mono fun y hy => hm y hy
  have hchain := deriv_mul_eq_of_matched_readings (hl b hbβ) (hs (S b) hxβ) (hS b hbβ)
    (he b hbβ) hev
  exact abs_step_deriv_sub_one_le hb0 hx hchain (hl' b hbβ) (hs' (S b) hxβ) (he' b hbβ) hsmall

end Aperanton.OneStepDerivativeFromTwoReadingsWithOneDerivative4D
