/-
  Aperanton.SecondDerivativeOfTheLogOfAnIntegralOfExponentials4D
  The analytic half of the consequence of item N2: on a compact probability space the logarithm of
  an integral of exponentials exp(h(v, e)) has first derivative N1/N and second derivative N2/N -
  (N1/N)^2, the mean of the second derivative of the exponent plus the variance of the first under
  the tilted measure, with the curves written out (root 1211 proves only that bounded curves
  exist); a tool on the route to S1 that proves no statement of the seven.
-/
import Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D

set_option linter.style.header false

/-
  Aperanton.SecondDerivativeOfTheLogOfAnIntegralOfExponentials4D
  The first and the second derivative of the logarithm of an integral of exponentials over a
  compact probability space, with the derivative curves written out: the second is the second
  cumulant of the exponent under the tilted measure. FROM the derivative of a dominated
  parametric integral, used twice; no hypothesis on Wilson's weight.
-/

/-!
The second derivative of the logarithm of an integral of exponentials.

WHAT IT BINDS. A compact space `X` with a probability measure `μ`, and an exponent
`h : X → ℝ → ℝ` with two derivative curves `h₁`, `h₂` in the real variable, each continuous in
the point of `X` and bounded. Root 1211's `PScalarJet.log_integral_exp` proves that the
logarithm of the integral has two bounded derivative curves; it does not name them. Here they
are named.

WHAT IT PROVES. `LD1`: `(N₂ N − N₁ N₁) / N² = N₂ / N − (N₁ / N)²`. `LD2`: with
`N e = ∫ exp (h v e)`, `N₁ e = ∫ exp (h v e) h₁ v e`,
`N₂ e = ∫ (exp (h v e) h₁ v e h₁ v e + exp (h v e) h₂ v e)`: the function `e ↦ log (N e)` has
the derivative `N₁ / N` at every point, and `e ↦ N₁ e / N e` has the derivative
`N₂ / N − (N₁ / N)²`: THE SECOND CUMULANT, the mean of `h₂` plus the variance of `h₁` under the
measure `exp (h) dμ / N`. `LD3`: the same as the value of `deriv (deriv (log ∘ N))`.

ITS STRENGTH. Every compact space with a probability measure on its open sets; the curves need
no joint continuity, only continuity in the point at each value of the variable and bounds that
hold everywhere. It is the analytic half of the consequence of item N2 (Task B1, the route to
the first marked statement) and proves no statement of the seven.

THE DOMAIN. The bounds `c₀`, `c₁`, `c₂` hold for every point and every real value of the
variable, as the bounds of a `PScalarJet` do.
-/

namespace Aperanton.SecondDerivativeOfTheLogOfAnIntegralOfExponentials4D

open MeasureTheory

/-- **`LD1` (`quotient_rule_eq_cumulant`).** The quotient rule in the form of a cumulant. -/
theorem quotient_rule_eq_cumulant (N N1 N2 : ℝ) (hN : N ≠ 0) :
    (N2 * N - N1 * N1) / N ^ 2 = N2 / N - (N1 / N) ^ 2 := by
  have hu : N * N⁻¹ = 1 := mul_inv_cancel₀ hN
  linear_combination (N2 * N⁻¹) * hu

/-- **`LD2` (`hasDerivAt_log_integral_exp_and_quotient`).** THE TWO DERIVATIVES OF THE LOGARITHM
    OF AN INTEGRAL OF EXPONENTIALS, with the curves written out: the first is `N₁ / N`, and the
    derivative of `N₁ / N` is the second cumulant `N₂ / N − (N₁ / N)²`. -/
theorem hasDerivAt_log_integral_exp_and_quotient {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {h h₁ h₂ : X → ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (d1 : ∀ v ε, HasDerivAt (h v) (h₁ v ε) ε) (d2 : ∀ v ε, HasDerivAt (h₁ v) (h₂ v ε) ε)
    (ch : ∀ ε, Continuous (fun v ↦ h v ε)) (ch1 : ∀ ε, Continuous (fun v ↦ h₁ v ε))
    (ch2 : ∀ ε, Continuous (fun v ↦ h₂ v ε))
    (b0 : ∀ v ε, |h v ε| ≤ c₀) (b1 : ∀ v ε, |h₁ v ε| ≤ c₁) (b2 : ∀ v ε, |h₂ v ε| ≤ c₂)
    (ε : ℝ) :
    HasDerivAt (fun e : ℝ ↦ Real.log (∫ v, Real.exp (h v e) ∂μ))
        ((∫ v, Real.exp (h v ε) * h₁ v ε ∂μ) / ∫ v, Real.exp (h v ε) ∂μ) ε ∧
      HasDerivAt
        (fun e : ℝ ↦ (∫ v, Real.exp (h v e) * h₁ v e ∂μ) / ∫ v, Real.exp (h v e) ∂μ)
        ((∫ v, (Real.exp (h v ε) * h₁ v ε * h₁ v ε + Real.exp (h v ε) * h₂ v ε) ∂μ) /
            (∫ v, Real.exp (h v ε) ∂μ) -
          ((∫ v, Real.exp (h v ε) * h₁ v ε ∂μ) / ∫ v, Real.exp (h v ε) ∂μ) ^ 2) ε := by
  have cE : ∀ e : ℝ, Continuous (fun v : X ↦ Real.exp (h v e)) :=
    fun e ↦ Real.continuous_exp.comp (ch e)
  have cE1 : ∀ e : ℝ, Continuous (fun v : X ↦ Real.exp (h v e) * h₁ v e) :=
    fun e ↦ (cE e).mul (ch1 e)
  have cE2 : ∀ e : ℝ, Continuous (fun v : X ↦
      Real.exp (h v e) * h₁ v e * h₁ v e + Real.exp (h v e) * h₂ v e) :=
    fun e ↦ ((cE1 e).mul (ch1 e)).add ((cE e).mul (ch2 e))
  have eE : ∀ (v : X) (e : ℝ), Real.exp (h v e) ≤ Real.exp c₀ := fun v e ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans (b0 v e))
  have bE1 : ∀ (e : ℝ) (v : X), ‖Real.exp (h v e) * h₁ v e‖ ≤ c₁ * Real.exp c₀ := by
    intro e v
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      mul_comm (Real.exp (h v e)) |h₁ v e|]
    exact mul_le_mul (b1 v e) (eE v e) (Real.exp_pos _).le ((abs_nonneg _).trans (b1 v e))
  have bE2 : ∀ (e : ℝ) (v : X),
      ‖Real.exp (h v e) * h₁ v e * h₁ v e + Real.exp (h v e) * h₂ v e‖ ≤
        (c₁ * c₁ + c₂) * Real.exp c₀ := by
    intro e v
    have he := (Real.exp_pos (h v e)).le
    have hc1 : 0 ≤ c₁ := (abs_nonneg _).trans (b1 v e)
    have hc2 : 0 ≤ c₂ := (abs_nonneg _).trans (b2 v e)
    have hA : |Real.exp (h v e) * h₁ v e * h₁ v e| ≤ c₁ * c₁ * Real.exp c₀ := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (h v e) * |h₁ v e| * |h₁ v e|
          ≤ Real.exp c₀ * c₁ * c₁ :=
            mul_le_mul (mul_le_mul (eE v e) (b1 v e) (abs_nonneg _) (Real.exp_pos _).le)
              (b1 v e) (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hc1)
        _ = c₁ * c₁ * Real.exp c₀ := by ring
    have hB : |Real.exp (h v e) * h₂ v e| ≤ c₂ * Real.exp c₀ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp (h v e)) |h₂ v e|]
      exact mul_le_mul (b2 v e) (eE v e) he hc2
    rw [Real.norm_eq_abs]
    calc |Real.exp (h v e) * h₁ v e * h₁ v e + Real.exp (h v e) * h₂ v e|
        ≤ |Real.exp (h v e) * h₁ v e * h₁ v e| + |Real.exp (h v e) * h₂ v e| :=
          abs_add_le _ _
      _ ≤ c₁ * c₁ * Real.exp c₀ + c₂ * Real.exp c₀ := add_le_add hA hB
      _ = (c₁ * c₁ + c₂) * Real.exp c₀ := by ring
  have iE : ∀ e : ℝ, Integrable (fun v : X ↦ Real.exp (h v e)) μ := fun e ↦
    (cE e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iE1 : ∀ e : ℝ, Integrable (fun v : X ↦ Real.exp (h v e) * h₁ v e) μ := fun e ↦
    (cE1 e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hN : HasDerivAt (fun e : ℝ ↦ ∫ v, Real.exp (h v e) ∂μ)
      (∫ v, Real.exp (h v ε) * h₁ v ε ∂μ) ε :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun (e : ℝ) (v : X) ↦ Real.exp (h v e))
      (F' := fun (e : ℝ) (v : X) ↦ Real.exp (h v e) * h₁ v e)
      (x₀ := ε) (bound := fun _ ↦ c₁ * Real.exp c₀) (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun e ↦ (cE e).aestronglyMeasurable) (iE ε)
      (cE1 ε).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v e _ ↦ bE1 e v) (integrable_const _)
      (Filter.Eventually.of_forall fun v e _ ↦ (d1 v e).exp)).2
  have hN1 : HasDerivAt (fun e : ℝ ↦ ∫ v, Real.exp (h v e) * h₁ v e ∂μ)
      (∫ v, (Real.exp (h v ε) * h₁ v ε * h₁ v ε + Real.exp (h v ε) * h₂ v ε) ∂μ) ε :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun (e : ℝ) (v : X) ↦ Real.exp (h v e) * h₁ v e)
      (F' := fun (e : ℝ) (v : X) ↦
        Real.exp (h v e) * h₁ v e * h₁ v e + Real.exp (h v e) * h₂ v e)
      (x₀ := ε) (bound := fun _ ↦ (c₁ * c₁ + c₂) * Real.exp c₀) (s := Set.univ)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun e ↦ (cE1 e).aestronglyMeasurable) (iE1 ε)
      (cE2 ε).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v e _ ↦ bE2 e v) (integrable_const _)
      (Filter.Eventually.of_forall fun v e _ ↦ (d1 v e).exp.mul (d2 v e))).2
  have hZ : (∫ v, Real.exp (h v ε) ∂μ) ≠ 0 := (integral_exp_pos (iE ε)).ne'
  exact ⟨hN.log hZ, (hN1.div hN hZ).congr_deriv (quotient_rule_eq_cumulant _ _ _ hZ)⟩

/-- **`LD3` (`deriv_deriv_log_integral_exp`).** THE SECOND DERIVATIVE OF THE LOGARITHM OF AN
    INTEGRAL OF EXPONENTIALS IS THE SECOND CUMULANT:
    `(log ∘ N)'' = N₂ / N − (N₁ / N)²` at every point. -/
theorem deriv_deriv_log_integral_exp {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {h h₁ h₂ : X → ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (d1 : ∀ v ε, HasDerivAt (h v) (h₁ v ε) ε) (d2 : ∀ v ε, HasDerivAt (h₁ v) (h₂ v ε) ε)
    (ch : ∀ ε, Continuous (fun v ↦ h v ε)) (ch1 : ∀ ε, Continuous (fun v ↦ h₁ v ε))
    (ch2 : ∀ ε, Continuous (fun v ↦ h₂ v ε))
    (b0 : ∀ v ε, |h v ε| ≤ c₀) (b1 : ∀ v ε, |h₁ v ε| ≤ c₁) (b2 : ∀ v ε, |h₂ v ε| ≤ c₂)
    (ε : ℝ) :
    deriv (deriv fun e : ℝ ↦ Real.log (∫ v, Real.exp (h v e) ∂μ)) ε =
      (∫ v, (Real.exp (h v ε) * h₁ v ε * h₁ v ε + Real.exp (h v ε) * h₂ v ε) ∂μ) /
          (∫ v, Real.exp (h v ε) ∂μ) -
        ((∫ v, Real.exp (h v ε) * h₁ v ε ∂μ) / ∫ v, Real.exp (h v ε) ∂μ) ^ 2 := by
  have hfun : deriv (fun e : ℝ ↦ Real.log (∫ v, Real.exp (h v e) ∂μ)) =
      fun e ↦ (∫ v, Real.exp (h v e) * h₁ v e ∂μ) / ∫ v, Real.exp (h v e) ∂μ :=
    funext fun e ↦
      (hasDerivAt_log_integral_exp_and_quotient μ d1 d2 ch ch1 ch2 b0 b1 b2 e).1.deriv
  rw [hfun]
  exact (hasDerivAt_log_integral_exp_and_quotient μ d1 d2 ch ch1 ch2 b0 b1 b2 ε).2.deriv

end Aperanton.SecondDerivativeOfTheLogOfAnIntegralOfExponentials4D
