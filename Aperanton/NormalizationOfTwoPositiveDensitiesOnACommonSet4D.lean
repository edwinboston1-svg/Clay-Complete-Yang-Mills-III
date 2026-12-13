/-
  Aperanton.NormalizationOfTwoPositiveDensitiesOnACommonSet4D
  The last link of the comparison of two cutoffs (S1 and Task B3): two positive densities
  whose ratio lies within the factors exp(-eta) and exp(eta) on a set G, which each of their
  probability laws charges with mass at least 1 - eps, have partition functions within the
  factor exp(eta + 2 eps).
-/
import Aperanton.LadderWeightIsCovariantUnderTheAxisPermutations4D

set_option linter.style.header false

/-!
# Normalization of two positive densities on a common set

The comparison of the box test at two cutoffs ends in a comparison of partition functions. Closeness
of the coefficients of two effective densities does not compare their integrals when the densities
carry signed sums; what does is a RELATIVE bound on a common set that both probability laws charge
heavily (Lemma 8.9 of OpenAI's *Sharp mass bounds for the two-dimensional O(4) model*, 2026-09-23,
transcribed here and proved from the Bochner integral). This module proves, for integrable
nonnegative densities `f₁`, `f₂` with integrals `Z₁`, `Z₂` and a measurable set `G`:

* `exp(−η) (1 − ε₁) Z₁ ≤ Z₂` when `exp(−η) f₁ ≤ f₂` on `G` and `∫_{Gᶜ} f₁ ≤ ε₁ Z₁`
  (`exp_neg_mul_le_partition`);
* `(1 − ε₂) Z₂ ≤ exp(η) Z₁` when `f₂ ≤ exp(η) f₁` on `G` and `∫_{Gᶜ} f₂ ≤ ε₂ Z₂`
  (`partition_le_exp_mul`);
* `|log(Z₂ / Z₁)| ≤ η + 2ε` when both hold with `ε₁ = ε₂ = ε ∈ [0, 1/2]` and `Z₁, Z₂ > 0`
  (`abs_log_partition_div_le`), through `log(1 − ε) ≥ −2ε` on `[0, 1/2]`
  (`neg_two_mul_le_log_one_sub`).
-/

set_option autoImplicit false

namespace Aperanton.NormalizationOfTwoPositiveDensitiesOnACommonSet4D

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- The lower comparison: `exp(−η) (1 − ε₁) Z₁ ≤ Z₂`. -/
theorem exp_neg_mul_le_partition {f₁ f₂ : α → ℝ} (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν)
    (hf₂ : ∀ x, 0 ≤ f₂ x) {G : Set α} (hG : MeasurableSet G) {η ε₁ : ℝ}
    (hlow : ∀ x ∈ G, Real.exp (-η) * f₁ x ≤ f₂ x)
    (hout₁ : ∫ x in Gᶜ, f₁ x ∂ν ≤ ε₁ * ∫ x, f₁ x ∂ν) :
    Real.exp (-η) * (1 - ε₁) * ∫ x, f₁ x ∂ν ≤ ∫ x, f₂ x ∂ν := by
  have hsplit₁ := integral_add_compl hG h₁
  have hsplit₂ := integral_add_compl hG h₂
  have hG2 : Real.exp (-η) * ∫ x in G, f₁ x ∂ν ≤ ∫ x in G, f₂ x ∂ν := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (h₁.const_mul (Real.exp (-η))).integrableOn h₂.integrableOn hG hlow
  have hc₂ : 0 ≤ ∫ x in Gᶜ, f₂ x ∂ν := setIntegral_nonneg hG.compl (fun x _ => hf₂ x)
  have he : 0 ≤ Real.exp (-η) := (Real.exp_pos _).le
  have h3 : Real.exp (-η) * (1 - ε₁) * ∫ x, f₁ x ∂ν ≤ Real.exp (-η) * ∫ x in G, f₁ x ∂ν := by
    have : (1 - ε₁) * ∫ x, f₁ x ∂ν ≤ ∫ x in G, f₁ x ∂ν := by linarith
    calc Real.exp (-η) * (1 - ε₁) * ∫ x, f₁ x ∂ν
        = Real.exp (-η) * ((1 - ε₁) * ∫ x, f₁ x ∂ν) := by ring
      _ ≤ Real.exp (-η) * ∫ x in G, f₁ x ∂ν := mul_le_mul_of_nonneg_left this he
  linarith

/-- The upper comparison: `(1 − ε₂) Z₂ ≤ exp(η) Z₁`. -/
theorem partition_le_exp_mul {f₁ f₂ : α → ℝ} (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν)
    (hf₁ : ∀ x, 0 ≤ f₁ x) {G : Set α} (hG : MeasurableSet G) {η ε₂ : ℝ}
    (hup : ∀ x ∈ G, f₂ x ≤ Real.exp η * f₁ x)
    (hout₂ : ∫ x in Gᶜ, f₂ x ∂ν ≤ ε₂ * ∫ x, f₂ x ∂ν) :
    (1 - ε₂) * ∫ x, f₂ x ∂ν ≤ Real.exp η * ∫ x, f₁ x ∂ν := by
  have hsplit₁ := integral_add_compl hG h₁
  have hsplit₂ := integral_add_compl hG h₂
  have hG2 : ∫ x in G, f₂ x ∂ν ≤ Real.exp η * ∫ x in G, f₁ x ∂ν := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on h₂.integrableOn (h₁.const_mul (Real.exp η)).integrableOn hG hup
  have hc₁ : 0 ≤ ∫ x in Gᶜ, f₁ x ∂ν := setIntegral_nonneg hG.compl (fun x _ => hf₁ x)
  have he : 0 ≤ Real.exp η := (Real.exp_pos _).le
  have h3 : Real.exp η * ∫ x in G, f₁ x ∂ν ≤ Real.exp η * ∫ x, f₁ x ∂ν := by
    apply mul_le_mul_of_nonneg_left _ he
    linarith
  linarith

/-- `log(1 − ε) ≥ −2ε` on `[0, 1/2]`. -/
theorem neg_two_mul_le_log_one_sub {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    -(2 * ε) ≤ Real.log (1 - ε) := by
  have h1e : 0 < 1 - ε := by linarith
  rw [Real.le_log_iff_exp_le h1e]
  have hpos : 0 < 2 * ε + 1 := by linarith
  have h := Real.add_one_le_exp (2 * ε)
  rw [Real.exp_neg]
  calc (Real.exp (2 * ε))⁻¹ ≤ (2 * ε + 1)⁻¹ := inv_anti₀ hpos h
    _ ≤ 1 - ε := by
        rw [inv_eq_one_div, div_le_iff₀ hpos]
        nlinarith [mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]

/-- **Normalization on a common set.** Two nonnegative integrable densities with positive integrals,
whose ratio lies within the factors `exp(∓η)` on a measurable set `G` that each probability law
charges with mass at least `1 − ε`, `0 ≤ ε ≤ 1/2`, have `|log(Z₂ / Z₁)| ≤ η + 2ε`. -/
theorem abs_log_partition_div_le {f₁ f₂ : α → ℝ} (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x)
    (hZ₁ : 0 < ∫ x, f₁ x ∂ν) (hZ₂ : 0 < ∫ x, f₂ x ∂ν)
    {G : Set α} (hG : MeasurableSet G) {η ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hlow : ∀ x ∈ G, Real.exp (-η) * f₁ x ≤ f₂ x)
    (hup : ∀ x ∈ G, f₂ x ≤ Real.exp η * f₁ x)
    (hout₁ : ∫ x in Gᶜ, f₁ x ∂ν ≤ ε * ∫ x, f₁ x ∂ν)
    (hout₂ : ∫ x in Gᶜ, f₂ x ∂ν ≤ ε * ∫ x, f₂ x ∂ν) :
    |Real.log ((∫ x, f₂ x ∂ν) / ∫ x, f₁ x ∂ν)| ≤ η + 2 * ε := by
  have hlo := exp_neg_mul_le_partition h₁ h₂ hf₂ hG hlow hout₁
  have hhi := partition_le_exp_mul h₁ h₂ hf₁ hG hup hout₂
  have h1e : 0 < 1 - ε := by linarith
  have hlog1 := neg_two_mul_le_log_one_sub hε0 hε
  have hratio : 0 < (∫ x, f₂ x ∂ν) / ∫ x, f₁ x ∂ν := div_pos hZ₂ hZ₁
  rw [abs_le]
  constructor
  · have hl0 : Real.exp (-η) * (1 - ε) ≤ (∫ x, f₂ x ∂ν) / ∫ x, f₁ x ∂ν := by
      rw [le_div_iff₀ hZ₁]; linarith
    have hl := Real.log_le_log (mul_pos (Real.exp_pos _) h1e) hl0
    rw [Real.log_mul (Real.exp_pos _).ne' h1e.ne', Real.log_exp] at hl
    linarith
  · have hu0 : (∫ x, f₂ x ∂ν) / ∫ x, f₁ x ∂ν ≤ Real.exp η / (1 - ε) := by
      rw [div_le_div_iff₀ hZ₁ h1e]; linarith
    have hl := Real.log_le_log hratio hu0
    rw [Real.log_div (Real.exp_pos _).ne' h1e.ne', Real.log_exp] at hl
    linarith

end Aperanton.NormalizationOfTwoPositiveDensitiesOnACommonSet4D
