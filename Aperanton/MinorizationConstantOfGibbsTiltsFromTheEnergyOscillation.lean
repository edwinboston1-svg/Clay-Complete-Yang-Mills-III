/-
  Aperanton.MinorizationConstantOfGibbsTiltsFromTheEnergyOscillation
  The fraction by which two Gibbs tilts of one reference measure dominate one another is
  exp (-2 Ω), where Ω bounds the difference of their exponents; with root 1095 this gives the
  contraction factor of a Gibbs step in terms of the oscillation of its conditional energy.
-/
import Aperanton.OscillationContractionOfPositiveKernelSteps

set_option linter.style.header false

/-!
# The minorization constant of Gibbs tilts

Root 1095 contracts the oscillation of a log-ratio of weights under a step whose conditional
measures dominate one another by a fraction `ε`, and takes `ε` as a hypothesis. For measures of
Gibbs form the fraction is explicit.

* `tilted_minorization`: for exponents `f₁`, `f₂` with `|f₁ x − f₂ x| ≤ Ω` and every nonnegative
  `g`, `exp (−2 Ω) ∫ g d(μ.tilted f₂) ≤ ∫ g d(μ.tilted f₁)`. One factor `exp (−Ω)` comes from the
  density `exp f₁ ≥ exp (−Ω) exp f₂`, the other from the normalisation `Z₁ ≤ exp Ω Z₂`.
* `tilted_minorization_of_energy`: for energies `H₁`, `H₂` with `|H₁ x − H₂ x| ≤ Δ` at the
  coupling `β ≥ 0`, the fraction is `exp (−2 β Δ)`.
* `tilted_kernel_oscillation_contract`: a family of tilts `f v` of one probability measure with
  `|f v x − f v' x| ≤ Ω` contracts the oscillation of a function `h` with `lo ≤ h ≤ hi`,
  `hi − lo ≤ ω₀`, by the factor `1 − exp (−2 Ω) exp (−ω₀)`:
  `|log ∫ e^h d(μ.tilted (f v)) − log ∫ e^h d(μ.tilted (f v'))| ≤ (1 − e^{−2Ω} e^{−ω₀}) (hi − lo)`.

The fraction depends on the coupling and on the number of variables through `Ω` alone. It is
bounded below along a family of steps exactly when the oscillation of the conditional exponent
over the conditioning variable is bounded along that family.
-/

namespace Aperanton.MinorizationConstantOfGibbsTiltsFromTheEnergyOscillation

open MeasureTheory
open Aperanton.OscillationContractionOfPositiveKernelSteps

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- the density of a tilt against the reference measure, integrable against a function that is
integrable for the tilt -/
theorem integrable_tiltDensity_mul {f g : α → ℝ} (hf : Integrable (fun x => Real.exp (f x)) μ)
    (hg : Integrable g (μ.tilted f)) :
    Integrable (fun x => Real.exp (f x) / (∫ y, Real.exp (f y) ∂μ) * g x) μ := by
  have h1 := ((integrable_tilted_iff hf g).mp hg).div_const (∫ y, Real.exp (f y) ∂μ)
  refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  ring

/-- **The minorization constant of two Gibbs tilts.** -/
theorem tilted_minorization {f₁ f₂ : α → ℝ} {Ω : ℝ}
    (hf₁ : Integrable (fun x => Real.exp (f₁ x)) μ) (hf₂ : Integrable (fun x => Real.exp (f₂ x)) μ)
    (hΩ : ∀ x, |f₁ x - f₂ x| ≤ Ω) (g : α → ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hg₁ : Integrable g (μ.tilted f₁)) (hg₂ : Integrable g (μ.tilted f₂)) :
    Real.exp (-(2 * Ω)) * ∫ x, g x ∂(μ.tilted f₂) ≤ ∫ x, g x ∂(μ.tilted f₁) := by
  rcases eq_zero_or_neZero μ with hμ | hμ
  · simp [hμ]
  have hZ₁ : 0 < ∫ y, Real.exp (f₁ y) ∂μ := integral_exp_pos hf₁
  have hZ₂ : 0 < ∫ y, Real.exp (f₂ y) ∂μ := integral_exp_pos hf₂
  have hZ : ∫ y, Real.exp (f₁ y) ∂μ ≤ Real.exp Ω * ∫ y, Real.exp (f₂ y) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hf₁ (hf₂.const_mul _) fun x => ?_
    change Real.exp (f₁ x) ≤ Real.exp Ω * Real.exp (f₂ x)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hΩ x)).2])
  have hone : Real.exp (-(2 * Ω)) * (Real.exp Ω * Real.exp Ω) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have e : -(2 * Ω) + (Ω + Ω) = 0 := by ring
    rw [e, Real.exp_zero]
  have hpt : ∀ x, Real.exp (-(2 * Ω)) * (Real.exp (f₂ x) / ∫ y, Real.exp (f₂ y) ∂μ) ≤
      Real.exp (f₁ x) / ∫ y, Real.exp (f₁ y) ∂μ := by
    intro x
    rw [← mul_div_assoc, div_le_div_iff₀ hZ₂ hZ₁]
    have h1 : Real.exp (f₂ x) ≤ Real.exp Ω * Real.exp (f₁ x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hΩ x)).1])
    calc Real.exp (-(2 * Ω)) * Real.exp (f₂ x) * ∫ y, Real.exp (f₁ y) ∂μ
        ≤ Real.exp (-(2 * Ω)) * (Real.exp Ω * Real.exp (f₁ x)) *
            (Real.exp Ω * ∫ y, Real.exp (f₂ y) ∂μ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hZ hZ₁.le
            (by positivity)
      _ = Real.exp (-(2 * Ω)) * (Real.exp Ω * Real.exp Ω) *
            (Real.exp (f₁ x) * ∫ y, Real.exp (f₂ y) ∂μ) := by ring
      _ = Real.exp (f₁ x) * ∫ y, Real.exp (f₂ y) ∂μ := by rw [hone, one_mul]
  rw [integral_tilted, integral_tilted]
  simp only [smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_mono ((integrable_tiltDensity_mul hf₂ hg₂).const_mul _)
    (integrable_tiltDensity_mul hf₁ hg₁) fun x => ?_
  have h2 := mul_le_mul_of_nonneg_right (hpt x) (hg0 x)
  calc Real.exp (-(2 * Ω)) * (Real.exp (f₂ x) / (∫ y, Real.exp (f₂ y) ∂μ) * g x)
      = Real.exp (-(2 * Ω)) * (Real.exp (f₂ x) / ∫ y, Real.exp (f₂ y) ∂μ) * g x := by ring
    _ ≤ Real.exp (f₁ x) / (∫ y, Real.exp (f₁ y) ∂μ) * g x := h2

/-- **The minorization constant at the coupling `β`.** Energies within `Δ` of one another give
the fraction `exp (−2 β Δ)`. -/
theorem tilted_minorization_of_energy {H₁ H₂ : α → ℝ} {β Δ : ℝ} (hβ : 0 ≤ β)
    (hH₁ : Integrable (fun x => Real.exp (-(β * H₁ x))) μ)
    (hH₂ : Integrable (fun x => Real.exp (-(β * H₂ x))) μ)
    (hΔ : ∀ x, |H₁ x - H₂ x| ≤ Δ) (g : α → ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hg₁ : Integrable g (μ.tilted fun x => -(β * H₁ x)))
    (hg₂ : Integrable g (μ.tilted fun x => -(β * H₂ x))) :
    Real.exp (-(2 * (β * Δ))) * ∫ x, g x ∂(μ.tilted fun x => -(β * H₂ x)) ≤
      ∫ x, g x ∂(μ.tilted fun x => -(β * H₁ x)) := by
  refine tilted_minorization hH₁ hH₂ (fun x => ?_) g hg0 hg₁ hg₂
  have e : -(β * H₁ x) - -(β * H₂ x) = -(β * (H₁ x - H₂ x)) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left (hΔ x) hβ

/-- **The contraction factor of a Gibbs step.** -/
theorem tilted_kernel_oscillation_contract [NeZero μ] {ι : Type*} (f : ι → α → ℝ) {Ω : ℝ}
    (hΩ0 : 0 ≤ Ω) (hf : ∀ v, Integrable (fun x => Real.exp (f v x)) μ)
    (hΩ : ∀ v v' x, |f v x - f v' x| ≤ Ω)
    {lo hi ω₀ : ℝ} {h : α → ℝ} (hb : ∀ x, lo ≤ h x ∧ h x ≤ hi) (hlohi : lo ≤ hi)
    (hω : hi - lo ≤ ω₀)
    (hint : ∀ v, Integrable (fun x => Real.exp (h x)) (μ.tilted (f v))) (v v' : ι) :
    |Real.log (∫ x, Real.exp (h x) ∂(μ.tilted (f v))) -
        Real.log (∫ x, Real.exp (h x) ∂(μ.tilted (f v')))| ≤
      (1 - Real.exp (-(2 * Ω)) * Real.exp (-ω₀)) * (hi - lo) := by
  have : ∀ v, IsProbabilityMeasure (μ.tilted (f v)) := fun v => isProbabilityMeasure_tilted (hf v)
  refine kernel_oscillation_contract (fun v => μ.tilted (f v)) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith))
    (fun v v' g hg0 hgv hgv' => tilted_minorization (hf v) (hf v') (hΩ v v') g hg0 hgv hgv')
    hb hlohi hω hint v v'

end Aperanton.MinorizationConstantOfGibbsTiltsFromTheEnergyOscillation
