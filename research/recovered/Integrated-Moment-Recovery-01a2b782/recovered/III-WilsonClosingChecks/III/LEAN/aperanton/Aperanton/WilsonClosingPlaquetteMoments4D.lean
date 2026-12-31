import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite Ward recursion and the signed observation price
The input envelope already includes the contractions of two fields.
-/

namespace Aperanton.WilsonClosingPlaquetteMoments4D

open MeasureTheory

/-- Finite iteration without assuming A * δ is small. -/
theorem envelope {A δ x : ℝ} (hA : 1 ≤ A) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hx : 0 ≤ x) (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) (n : ℕ)
    (step : ∀ i < n, s i ≤ A * (1 + x + δ * s (i+1))) :
    s 0 ≤ (2*A)^n * (1 + x + δ^n * s n) := by
  have ha : 0 ≤ A := by linarith
  induction n generalizing s with
  | zero => simp; linarith
  | succ n ih =>
    have h := ih (fun i => s (i+1)) (fun i => hs (i+1))
      (fun i hi => step (i+1) (by omega))
    have hpow : 1 ≤ (2*A)^n := one_le_pow₀ (by linarith)
    have hx' : 0 ≤ 1+x := by positivity
    have h0 : 0 ≤ (2*A)^n := by positivity
    have tail := hs (n+1)
    have h1 := le_mul_of_one_le_left hx' hpow
    have h2 := mul_le_mul_of_nonneg_right hd1 (mul_nonneg h0 hx')
    refine (step 0 (Nat.zero_lt_succ n)).trans ?_
    rw [pow_succ, pow_succ]
    change s 1 ≤ _ * (1+x+δ^n * s (n+1)) at h
    have h3 := mul_le_mul_of_nonneg_left h hd
    have h4 := mul_nonneg h0 (mul_nonneg (pow_nonneg hd n) (mul_nonneg hd tail))
    rw [show (2*A)^n * (2*A) * (1+x+δ^n*δ*s (n+1)) =
        A * (2 * (2*A)^n * (1+x+δ^n*δ*s (n+1))) by ring]
    apply mul_le_mul_of_nonneg_left _ ha
    linarith only [h1, h2, h3, h4]

/-- Only the two-field return needs a small coefficient. -/
theorem absorb {A δ x b h z : ℝ} (hA : 1 ≤ A) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hx : 0 ≤ x) (hh : 0 ≤ h) (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) (n : ℕ)
    (step : ∀ i < n, s i ≤ A * (1 + x + δ * s (i+1)))
    (tail : δ^n * s n ≤ z) (start : x ≤ b + h * s 0)
    (small : h * (2*A)^n ≤ 1/2) :
    x ≤ 2*b + 1 + z := by
  have hz := (mul_nonneg (pow_nonneg hd n) (hs n)).trans tail
  have ha : 0 ≤ A := by linarith
  have mid := (envelope hA hd hd1 hx s hs n step).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right tail (1+x)) (by positivity))
  have eh := start.trans (add_le_add_right (mul_le_mul_of_nonneg_left mid hh) b)
  linarith only [eh, mul_le_mul_of_nonneg_right small
    (show 0 ≤ 1+x+z by positivity)]

/-- Cost of moving the square across the posterior integral at one point. -/
theorem inverse_density_remainder {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (p a : ℝ)
    (h : Integrable f μ) (h2 : Integrable (fun x => f x ^ 2) μ)
    (ha : (∫ x, f x ∂μ) = a) :
    (∫ x, (f x - a)^2 ∂μ) / p =
      (∫ x, f x ^ 2 ∂μ) / p - a^2 / p := by
  have eq (x : Ω) : (f x - a)^2 = f x^2 - f x * (2*a) + a^2 := by ring
  simp_rw [eq]
  have hh : Integrable (fun x => f x^2 - f x * (2*a)) μ := h2.sub (h.mul_const (2*a))
  rw [integral_add hh (integrable_const (a^2)),
      integral_sub h2 (h.mul_const _), integral_mul_const, ha]
  simp
  ring

/-- Keep the cross term between spectator and observation increments. -/
theorem joint_increment (g dg dx f fx slope : ℝ) :
    (g + dg) * fx - g * f =
    dg * f + g * slope * dx + g * (fx - f - slope * dx) + dg * (fx - f) := by
  ring

/-- Directional posterior derivative. The common score of the seen staples
    cancels, whereas the explicit derivative of the insertion survives. -/
theorem posterior_direction {z : ℝ} (hz : 0 < z)
    (u du seen rest mixed : ℝ) :
    ((z * (du + seen * u + mixed)) * z -
         (z * u) * (z * (seen + rest))) / z^2 =
      du + (mixed - u * rest) := by
  apply (div_eq_iff (pow_ne_zero 2 hz.ne')).2
  ring

/-- Product rule in the Gaussian observation identity. Here L is the
    predictive likelihood, lap is the Laplacian of the response, cross
    the gradient pairing, and energy its squared gradient. -/
theorem gaussian_response (L f lap cross energy : ℝ)
    (harmonic : L * lap + 2 * cross = 0) :
    L * f^2 + 4 * f * cross + 2 * L * (f * lap + energy) - L * f^2 =
      2 * L * energy := by
  linarith only [congrArg (fun x : ℝ => 2 * f * x) harmonic]

/-- The angular cap calculation with two unknown and four known staples. -/
theorem cap_exponent (β a : ℝ)
    (ha : (4 * (1 - 1/128) - 2) * β ≤ a) :
    57/8 * β ≤ 4 * (a - 6/32 * β) := by
  linarith

end Aperanton.WilsonClosingPlaquetteMoments4D
