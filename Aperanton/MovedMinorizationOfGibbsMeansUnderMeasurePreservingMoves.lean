/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D

/-!
# Minorization of Gibbs means in moved variables
(`Aperanton.Measure`, `MMG1` to `MMG6`)

Two Gibbs measures on a product space are compared after each is read through its own
measure-preserving equivalence of the configuration space (for Haar measure: a right
multiplication by a fixed field). The constant of the comparison is the oscillation of the log
ratio of the two weights IN THE MOVED VARIABLES, on a good event; the two laws are compared up to
the transport map `T = e₁ ∘ e₂⁻¹`.

## What it binds

`gibbs`, `Weight`, `Obs`, `conf` of `Aperanton.DobrushinMeasure` with `integrable_W`,
`integrable_W_mul`, `integral_W_pos`, `gibbs_sub`, `abs_gibbs_le`, `le_gibbs_of_le`,
`gibbs_le_of_le`; `gibbs_const_sbr`.

## What it proves

1. **`MMG1` (`moved_ratio_le_on`).** The inequality on the four integrals.
2. **`MMG2` (`gibbs_comp_measurePreserving`).** A Gibbs mean read through a measure-preserving
   equivalence `e`: `E_{W ∘ e}[f ∘ e] = E_W[f]`.
3. **`MMG3` (`moved_minorization_on`).** Two weights `W₁`, `W₂`, two measure-preserving
   equivalences `e₁`, `e₂`, a measurable event `E` of the moved variable with
   `c e^{-Ω} W₂(e₂ ω) ≤ W₁(e₁ ω) ≤ c e^{Ω} W₂(e₂ ω)` on `E` for one constant `c > 0`, and the
   masses of the complement of `E` at most `η₁` under the first moved weight and `η₂` under the
   second. For `0 ≤ g ≤ B`:
   `(1 - η₁) e^{-2Ω} (E_{W₂}[g ∘ T] - B η₂) ≤ E_{W₁}[g]`, `T = e₁ ∘ e₂⁻¹`.
4. **`MMG4` (`moved_minorization`).** The case of the whole space:
   `e^{-2Ω} E_{W₂}[g ∘ T] ≤ E_{W₁}[g]`.
5. **`MMG5` (`abs_gibbs_sub_gibbs_moved_le_on`).** For `a ≤ g ≤ b`:
   `|E_{W₁}[g] - E_{W₂}[g ∘ T]| ≤ (1 - (1 - η₁) e^{-2Ω} (1 - η₂)) (b - a)`.
6. **`MMG6` (`abs_gibbs_sub_gibbs_le_of_moved_on`).** With `|g ∘ T - g| ≤ D`:
   `|E_{W₁}[g] - E_{W₂}[g]| ≤ (1 - (1 - η₁) e^{-2Ω} (1 - η₂)) (b - a) + D`.

## Its strength

No hypothesis beyond the ones named. With `e₁ = e₂` the identity and `E` the whole space this is
the minorization of two tilts by the oscillation of the exponent. The constant `c` is free, so
only the oscillation of `log W₁(e₁ ω) - log W₂(e₂ ω)` over the good event enters, and an additive
constant of the exponent (the action of the two backgrounds) does not. For the ladder's fibre at
two coarse fields the moves, the good event and the three numbers `Ω`, `η₁`, `η₂` are not
supplied here. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

/-- **`MMG1` (`moved_ratio_le_on`).** The inequality on the four integrals: from
    `c a (N₂ - B η₂ D₂) ≤ N₁` and `(1 - η) D₁ ≤ c b D₂` with `a b = 1`:
    `(1 - η) a² (N₂ / D₂ - B η₂) ≤ N₁ / D₁`. -/
theorem moved_ratio_le_on {N₁ D₁ N₂ D₂ c a b η B η₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hN₁ : 0 ≤ N₁) (ha : 0 ≤ a) (hab : a * b = 1) (hη : η ≤ 1)
    (hN : c * a * (N₂ - B * η₂ * D₂) ≤ N₁) (hD : (1 - η) * D₁ ≤ c * b * D₂) :
    (1 - η) * (a * a) * (N₂ / D₂ - B * η₂) ≤ N₁ / D₁ := by
  have hX : (N₂ - B * η₂ * D₂) / D₂ = N₂ / D₂ - B * η₂ := by
    rw [sub_div, mul_div_assoc, div_self hD₂.ne', mul_one]
  rw [← hX]
  rcases le_or_gt (N₂ - B * η₂ * D₂) 0 with hneg | hpos
  · have h1 : (1 - η) * (a * a) * ((N₂ - B * η₂ * D₂) / D₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hη) (mul_nonneg ha ha))
        (div_nonpos_of_nonpos_of_nonneg hneg hD₂.le)
    exact h1.trans (div_nonneg hN₁ hD₁.le)
  · rw [show (1 - η) * (a * a) * ((N₂ - B * η₂ * D₂) / D₂) =
        ((1 - η) * (a * a) * (N₂ - B * η₂ * D₂)) / D₂ by ring, div_le_div_iff₀ hD₂ hD₁]
    have step1 : a * a * (N₂ - B * η₂ * D₂) * ((1 - η) * D₁) ≤
        a * a * (N₂ - B * η₂ * D₂) * (c * b * D₂) :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg (mul_nonneg ha ha) hpos.le)
    have step2 : a * a * (N₂ - B * η₂ * D₂) * (c * b * D₂) =
        (a * b) * (c * a * (N₂ - B * η₂ * D₂) * D₂) := by ring
    have step3 : c * a * (N₂ - B * η₂ * D₂) * D₂ ≤ N₁ * D₂ :=
      mul_le_mul_of_nonneg_right hN hD₂.le
    rw [step2, hab, one_mul] at step1
    calc (1 - η) * (a * a) * (N₂ - B * η₂ * D₂) * D₁
        = a * a * (N₂ - B * η₂ * D₂) * ((1 - η) * D₁) := by ring
      _ ≤ c * a * (N₂ - B * η₂ * D₂) * D₂ := step1
      _ ≤ N₁ * D₂ := step3

section MMGGeneral

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

omit [IsProbabilityMeasure μ] [Nonempty G] in
/-- **`MMG2` (`gibbs_comp_measurePreserving`).** A Gibbs mean read through a measure-preserving
    equivalence of the configuration space. -/
theorem gibbs_comp_measurePreserving (e : (S → G) ≃ᵐ (S → G))
    (he : MeasurePreserving e (conf μ) (conf μ)) (W f : (S → G) → ℝ) :
    gibbs μ (fun ω ↦ W (e ω)) (fun ω ↦ f (e ω)) = gibbs μ W f := by
  have h1 : ∫ ω, W (e ω) * f (e ω) ∂(conf μ) = ∫ ω, W ω * f ω ∂(conf μ) :=
    he.integral_comp' (fun ω ↦ W ω * f ω)
  have h2 : ∫ ω, W (e ω) ∂(conf μ) = ∫ ω, W ω ∂(conf μ) := he.integral_comp' W
  unfold gibbs
  rw [h1, h2]

/-- **`MMG3` (`moved_minorization_on`).** Minorization of two Gibbs means in moved variables, on
    a good event of the moved variable. -/
theorem moved_minorization_on {W₁ W₂ : (S → G) → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hW₁ : Weight W₁ m₁ M₁) (hW₂ : Weight W₂ m₂ M₂)
    (e₁ e₂ : (S → G) ≃ᵐ (S → G))
    (he₁ : MeasurePreserving e₁ (conf μ) (conf μ))
    (he₂ : MeasurePreserving e₂ (conf μ) (conf μ))
    {E : Set (S → G)} (hE : MeasurableSet E) {c Ω η₁ η₂ : ℝ} (hc : 0 < c) (hη₁ : η₁ ≤ 1)
    (hlo : ∀ ω ∈ E, c * Real.exp (-Ω) * W₂ (e₂ ω) ≤ W₁ (e₁ ω))
    (hhi : ∀ ω ∈ E, W₁ (e₁ ω) ≤ c * Real.exp Ω * W₂ (e₂ ω))
    (hbad₁ : ∫ ω in Eᶜ, W₁ (e₁ ω) ∂(conf μ) ≤ η₁ * ∫ ω, W₁ (e₁ ω) ∂(conf μ))
    (hbad₂ : ∫ ω in Eᶜ, W₂ (e₂ ω) ∂(conf μ) ≤ η₂ * ∫ ω, W₂ (e₂ ω) ∂(conf μ))
    {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K) (hg0 : ∀ ω, 0 ≤ g ω) {B : ℝ}
    (hgB : ∀ ω, g ω ≤ B) :
    (1 - η₁) * Real.exp (-(2 * Ω)) * (gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω))) - B * η₂) ≤
      gibbs μ W₁ g := by
  classical
  obtain ⟨ω₀⟩ : Nonempty (S → G) := ⟨fun _ ↦ Classical.arbitrary G⟩
  have hB : 0 ≤ B := le_trans (hg0 ω₀) (hgB ω₀)
  have hW₁' : Weight (fun ω ↦ W₁ (e₁ ω)) m₁ M₁ :=
    ⟨hW₁.meas.comp e₁.measurable, hW₁.mpos, fun ω ↦ hW₁.lo _, fun ω ↦ hW₁.hi _⟩
  have hW₂' : Weight (fun ω ↦ W₂ (e₂ ω)) m₂ M₂ :=
    ⟨hW₂.meas.comp e₂.measurable, hW₂.mpos, fun ω ↦ hW₂.lo _, fun ω ↦ hW₂.hi _⟩
  have hg' : Obs (fun ω ↦ g (e₁ ω)) K := ⟨hg.meas.comp e₁.measurable, fun ω ↦ hg.bd _⟩
  have hw₁pos : ∀ ω, 0 ≤ W₁ (e₁ ω) := fun ω ↦ le_trans hW₁.mpos.le (hW₁.lo _)
  have hw₂pos : ∀ ω, 0 ≤ W₂ (e₂ ω) := fun ω ↦ le_trans hW₂.mpos.le (hW₂.lo _)
  have i1 : Integrable (fun ω ↦ W₁ (e₁ ω) * g (e₁ ω)) (conf μ) :=
    integrable_W_mul (μ := μ) hW₁' hg'
  have i2 : Integrable (fun ω ↦ W₂ (e₂ ω) * g (e₁ ω)) (conf μ) :=
    integrable_W_mul (μ := μ) hW₂' hg'
  have j1 : Integrable (fun ω ↦ W₁ (e₁ ω)) (conf μ) := integrable_W (μ := μ) hW₁'
  have j2 : Integrable (fun ω ↦ W₂ (e₂ ω)) (conf μ) := integrable_W (μ := μ) hW₂'
  have hD₁ : 0 < ∫ ω, W₁ (e₁ ω) ∂(conf μ) := integral_W_pos (μ := μ) hW₁'
  have hD₂ : 0 < ∫ ω, W₂ (e₂ ω) ∂(conf μ) := integral_W_pos (μ := μ) hW₂'
  have hN₁ : 0 ≤ ∫ ω, W₁ (e₁ ω) * g (e₁ ω) ∂(conf μ) :=
    integral_nonneg (fun ω ↦ mul_nonneg (hw₁pos ω) (hg0 _))
  have hab : Real.exp (-Ω) * Real.exp Ω = 1 := by
    rw [← Real.exp_add]; simp
  have hca : 0 ≤ c * Real.exp (-Ω) := mul_nonneg hc.le (Real.exp_pos _).le
  have hcb : 0 ≤ c * Real.exp Ω := mul_nonneg hc.le (Real.exp_pos _).le
  -- the numerator
  have n1 : ∫ ω in E, W₁ (e₁ ω) * g (e₁ ω) ∂(conf μ) ≤
      ∫ ω, W₁ (e₁ ω) * g (e₁ ω) ∂(conf μ) :=
    setIntegral_le_integral i1
      (Filter.Eventually.of_forall (fun ω ↦ mul_nonneg (hw₁pos ω) (hg0 _)))
  have n2 : c * Real.exp (-Ω) * ∫ ω in E, W₂ (e₂ ω) * g (e₁ ω) ∂(conf μ) ≤
      ∫ ω in E, W₁ (e₁ ω) * g (e₁ ω) ∂(conf μ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (i2.const_mul _).integrableOn i1.integrableOn hE
      (fun ω hω ↦ ?_)
    have h := mul_le_mul_of_nonneg_right (hlo ω hω) (hg0 (e₁ ω))
    calc c * Real.exp (-Ω) * (W₂ (e₂ ω) * g (e₁ ω))
        = c * Real.exp (-Ω) * W₂ (e₂ ω) * g (e₁ ω) := by ring
      _ ≤ W₁ (e₁ ω) * g (e₁ ω) := h
  have n3 := integral_add_compl hE i2
  have n4 : ∫ ω in Eᶜ, W₂ (e₂ ω) * g (e₁ ω) ∂(conf μ) ≤
      B * ∫ ω in Eᶜ, W₂ (e₂ ω) ∂(conf μ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono i2.integrableOn (j2.const_mul _).integrableOn (fun ω ↦ ?_)
    change W₂ (e₂ ω) * g (e₁ ω) ≤ B * W₂ (e₂ ω)
    have h := mul_le_mul_of_nonneg_left (hgB (e₁ ω)) (hw₂pos ω)
    linarith [mul_comm (W₂ (e₂ ω)) B]
  have n5 : B * ∫ ω in Eᶜ, W₂ (e₂ ω) ∂(conf μ) ≤
      B * (η₂ * ∫ ω, W₂ (e₂ ω) ∂(conf μ)) := mul_le_mul_of_nonneg_left hbad₂ hB
  have n6 : (∫ ω, W₂ (e₂ ω) * g (e₁ ω) ∂(conf μ)) - B * η₂ * ∫ ω, W₂ (e₂ ω) ∂(conf μ) ≤
      ∫ ω in E, W₂ (e₂ ω) * g (e₁ ω) ∂(conf μ) := by linarith
  have hNN : c * Real.exp (-Ω) * ((∫ ω, W₂ (e₂ ω) * g (e₁ ω) ∂(conf μ)) -
      B * η₂ * ∫ ω, W₂ (e₂ ω) ∂(conf μ)) ≤ ∫ ω, W₁ (e₁ ω) * g (e₁ ω) ∂(conf μ) :=
    (mul_le_mul_of_nonneg_left n6 hca).trans (n2.trans n1)
  -- the denominator
  have d1 : ∫ ω in E, W₁ (e₁ ω) ∂(conf μ) ≤
      c * Real.exp Ω * ∫ ω in E, W₂ (e₂ ω) ∂(conf μ) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on j1.integrableOn (j2.const_mul _).integrableOn hE hhi
  have d2 : ∫ ω in E, W₂ (e₂ ω) ∂(conf μ) ≤ ∫ ω, W₂ (e₂ ω) ∂(conf μ) :=
    setIntegral_le_integral j2 (Filter.Eventually.of_forall hw₂pos)
  have d3 := integral_add_compl hE j1
  have d4 := mul_le_mul_of_nonneg_left d2 hcb
  have hDD : (1 - η₁) * ∫ ω, W₁ (e₁ ω) ∂(conf μ) ≤
      c * Real.exp Ω * ∫ ω, W₂ (e₂ ω) ∂(conf μ) := by linarith
  -- the two means in moved variables
  have e1 : gibbs μ W₁ g = gibbs μ (fun ω ↦ W₁ (e₁ ω)) (fun ω ↦ g (e₁ ω)) :=
    (gibbs_comp_measurePreserving e₁ he₁ W₁ g).symm
  have e2 : gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω))) =
      gibbs μ (fun ω ↦ W₂ (e₂ ω)) (fun ω ↦ g (e₁ ω)) := by
    have h := (gibbs_comp_measurePreserving e₂ he₂ W₂ (fun ω ↦ g (e₁ (e₂.symm ω)))).symm
    simpa only [MeasurableEquiv.symm_apply_apply] using h
  have h2 : Real.exp (-(2 * Ω)) = Real.exp (-Ω) * Real.exp (-Ω) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, h2]
  exact moved_ratio_le_on hD₁ hD₂ hN₁ (Real.exp_pos _).le hab hη₁ hNN hDD

/-- **`MMG4` (`moved_minorization`).** Minorization of two Gibbs means in moved variables, on the
    whole space: `e^{-2Ω} E_{W₂}[g ∘ T] ≤ E_{W₁}[g]`. -/
theorem moved_minorization {W₁ W₂ : (S → G) → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hW₁ : Weight W₁ m₁ M₁) (hW₂ : Weight W₂ m₂ M₂)
    (e₁ e₂ : (S → G) ≃ᵐ (S → G))
    (he₁ : MeasurePreserving e₁ (conf μ) (conf μ))
    (he₂ : MeasurePreserving e₂ (conf μ) (conf μ))
    {c Ω : ℝ} (hc : 0 < c)
    (hlo : ∀ ω, c * Real.exp (-Ω) * W₂ (e₂ ω) ≤ W₁ (e₁ ω))
    (hhi : ∀ ω, W₁ (e₁ ω) ≤ c * Real.exp Ω * W₂ (e₂ ω))
    {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K) (hg0 : ∀ ω, 0 ≤ g ω) :
    Real.exp (-(2 * Ω)) * gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω))) ≤ gibbs μ W₁ g := by
  classical
  have h := moved_minorization_on hW₁ hW₂ e₁ e₂ he₁ he₂ (E := Set.univ) MeasurableSet.univ
    (η₁ := 0) (η₂ := 0) hc (by norm_num) (fun ω _ ↦ hlo ω) (fun ω _ ↦ hhi ω)
    (by simp) (by simp) hg hg0 (B := K) (fun ω ↦ (le_abs_self _).trans (hg.bd ω))
  simpa using h

/-- **`MMG5` (`abs_gibbs_sub_gibbs_moved_le_on`).** The comparison of two Gibbs means up to the
    transport map, for an observable with values in `[a, b]`. -/
theorem abs_gibbs_sub_gibbs_moved_le_on {W₁ W₂ : (S → G) → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hW₁ : Weight W₁ m₁ M₁) (hW₂ : Weight W₂ m₂ M₂)
    (e₁ e₂ : (S → G) ≃ᵐ (S → G))
    (he₁ : MeasurePreserving e₁ (conf μ) (conf μ))
    (he₂ : MeasurePreserving e₂ (conf μ) (conf μ))
    {E : Set (S → G)} (hE : MeasurableSet E) {c Ω η₁ η₂ : ℝ} (hc : 0 < c) (hΩ : 0 ≤ Ω)
    (hη₁0 : 0 ≤ η₁) (hη₁ : η₁ ≤ 1) (hη₂0 : 0 ≤ η₂)
    (hlo : ∀ ω ∈ E, c * Real.exp (-Ω) * W₂ (e₂ ω) ≤ W₁ (e₁ ω))
    (hhi : ∀ ω ∈ E, W₁ (e₁ ω) ≤ c * Real.exp Ω * W₂ (e₂ ω))
    (hbad₁ : ∫ ω in Eᶜ, W₁ (e₁ ω) ∂(conf μ) ≤ η₁ * ∫ ω, W₁ (e₁ ω) ∂(conf μ))
    (hbad₂ : ∫ ω in Eᶜ, W₂ (e₂ ω) ∂(conf μ) ≤ η₂ * ∫ ω, W₂ (e₂ ω) ∂(conf μ))
    {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K) {a b : ℝ} (hga : ∀ ω, a ≤ g ω)
    (hgb : ∀ ω, g ω ≤ b) :
    |gibbs μ W₁ g - gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω)))| ≤
      (1 - (1 - η₁) * Real.exp (-(2 * Ω)) * (1 - η₂)) * (b - a) := by
  classical
  have hgT : Obs (fun ω ↦ g (e₁ (e₂.symm ω))) K :=
    ⟨hg.meas.comp (e₁.measurable.comp e₂.symm.measurable), fun ω ↦ hg.bd _⟩
  have hca : Obs (fun _ : S → G ↦ a) |a| := ⟨measurable_const, fun _ ↦ le_refl _⟩
  have hcb : Obs (fun _ : S → G ↦ b) |b| := ⟨measurable_const, fun _ ↦ le_refl _⟩
  have hga' : Obs (fun ω ↦ g ω - a) (K + |a|) :=
    ⟨hg.meas.sub measurable_const, fun ω ↦ (abs_sub _ _).trans (add_le_add (hg.bd ω) le_rfl)⟩
  have hgb' : Obs (fun ω ↦ b - g ω) (|b| + K) :=
    ⟨measurable_const.sub hg.meas, fun ω ↦ (abs_sub _ _).trans (add_le_add le_rfl (hg.bd ω))⟩
  have m1 : (1 - η₁) * Real.exp (-(2 * Ω)) *
      (gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω)) - a) - (b - a) * η₂) ≤
      gibbs μ W₁ (fun ω ↦ g ω - a) :=
    moved_minorization_on hW₁ hW₂ e₁ e₂ he₁ he₂ hE hc hη₁ hlo hhi hbad₁ hbad₂ hga'
      (fun ω ↦ sub_nonneg.mpr (hga ω)) (B := b - a) (fun ω ↦ by linarith [hgb ω])
  have m2 : (1 - η₁) * Real.exp (-(2 * Ω)) *
      (gibbs μ W₂ (fun ω ↦ b - g (e₁ (e₂.symm ω))) - (b - a) * η₂) ≤
      gibbs μ W₁ (fun ω ↦ b - g ω) :=
    moved_minorization_on hW₁ hW₂ e₁ e₂ he₁ he₂ hE hc hη₁ hlo hhi hbad₁ hbad₂ hgb'
      (fun ω ↦ sub_nonneg.mpr (hgb ω)) (B := b - a) (fun ω ↦ by linarith [hga ω])
  have r1 : gibbs μ W₁ (fun ω ↦ g ω - a) = gibbs μ W₁ g - a := by
    rw [gibbs_sub hW₁ hg hca, gibbs_const_sbr hW₁]
  have r2 : gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω)) - a) =
      gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω))) - a := by
    rw [gibbs_sub hW₂ hgT hca, gibbs_const_sbr hW₂]
  have r3 : gibbs μ W₁ (fun ω ↦ b - g ω) = b - gibbs μ W₁ g := by
    rw [gibbs_sub hW₁ hcb hg, gibbs_const_sbr hW₁]
  have r4 : gibbs μ W₂ (fun ω ↦ b - g (e₁ (e₂.symm ω))) =
      b - gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω))) := by
    rw [gibbs_sub hW₂ hcb hgT, gibbs_const_sbr hW₂]
  rw [r1, r2] at m1
  rw [r3, r4] at m2
  have hE₂a : a ≤ gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω))) :=
    le_gibbs_of_le hW₂ hgT a (fun ω ↦ hga _)
  have hE₂b : gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω))) ≤ b :=
    gibbs_le_of_le hW₂ hgT b (fun ω ↦ hgb _)
  have he0 : 0 ≤ (1 - η₁) * Real.exp (-(2 * Ω)) :=
    mul_nonneg (sub_nonneg.mpr hη₁) (Real.exp_pos _).le
  have hexp1 : Real.exp (-(2 * Ω)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he1 : (1 - η₁) * Real.exp (-(2 * Ω)) ≤ 1 := by
    have h := mul_le_mul (sub_le_self 1 hη₁0) hexp1 (Real.exp_pos _).le zero_le_one
    simpa using h
  generalize (1 - η₁) * Real.exp (-(2 * Ω)) = ε at m1 m2 he0 he1 ⊢
  generalize gibbs μ W₁ g = x₁ at m1 m2 ⊢
  generalize gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω))) = x₂ at m1 m2 hE₂a hE₂b ⊢
  have p1 : 0 ≤ (1 - ε) * (b - x₂) := mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hE₂b)
  have p2 : 0 ≤ (1 - ε) * (x₂ - a) := mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hE₂a)
  have p3 : 0 ≤ ε * ((b - a) * η₂) :=
    mul_nonneg he0 (mul_nonneg (by linarith) hη₂0)
  rw [abs_le]
  constructor <;> nlinarith [m1, m2, p1, p2, p3]

/-- **`MMG6` (`abs_gibbs_sub_gibbs_le_of_moved_on`).** The comparison of two Gibbs means of one
    observable: the minorization defect in moved variables plus the change of the observable
    under the transport map. -/
theorem abs_gibbs_sub_gibbs_le_of_moved_on {W₁ W₂ : (S → G) → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hW₁ : Weight W₁ m₁ M₁) (hW₂ : Weight W₂ m₂ M₂)
    (e₁ e₂ : (S → G) ≃ᵐ (S → G))
    (he₁ : MeasurePreserving e₁ (conf μ) (conf μ))
    (he₂ : MeasurePreserving e₂ (conf μ) (conf μ))
    {E : Set (S → G)} (hE : MeasurableSet E) {c Ω η₁ η₂ : ℝ} (hc : 0 < c) (hΩ : 0 ≤ Ω)
    (hη₁0 : 0 ≤ η₁) (hη₁ : η₁ ≤ 1) (hη₂0 : 0 ≤ η₂)
    (hlo : ∀ ω ∈ E, c * Real.exp (-Ω) * W₂ (e₂ ω) ≤ W₁ (e₁ ω))
    (hhi : ∀ ω ∈ E, W₁ (e₁ ω) ≤ c * Real.exp Ω * W₂ (e₂ ω))
    (hbad₁ : ∫ ω in Eᶜ, W₁ (e₁ ω) ∂(conf μ) ≤ η₁ * ∫ ω, W₁ (e₁ ω) ∂(conf μ))
    (hbad₂ : ∫ ω in Eᶜ, W₂ (e₂ ω) ∂(conf μ) ≤ η₂ * ∫ ω, W₂ (e₂ ω) ∂(conf μ))
    {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K) {a b : ℝ} (hga : ∀ ω, a ≤ g ω)
    (hgb : ∀ ω, g ω ≤ b) {D : ℝ} (hD : ∀ ω, |g (e₁ (e₂.symm ω)) - g ω| ≤ D) :
    |gibbs μ W₁ g - gibbs μ W₂ g| ≤
      (1 - (1 - η₁) * Real.exp (-(2 * Ω)) * (1 - η₂)) * (b - a) + D := by
  classical
  have hgT : Obs (fun ω ↦ g (e₁ (e₂.symm ω))) K :=
    ⟨hg.meas.comp (e₁.measurable.comp e₂.symm.measurable), fun ω ↦ hg.bd _⟩
  have h1 := abs_gibbs_sub_gibbs_moved_le_on hW₁ hW₂ e₁ e₂ he₁ he₂ hE hc hΩ hη₁0 hη₁ hη₂0
    hlo hhi hbad₁ hbad₂ hg hga hgb
  have hdiff : Obs (fun ω ↦ g (e₁ (e₂.symm ω)) - g ω) (K + K) :=
    ⟨hgT.meas.sub hg.meas, fun ω ↦ (abs_sub _ _).trans (add_le_add (hg.bd _) (hg.bd ω))⟩
  have h2 : |gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω))) - gibbs μ W₂ g| ≤ D := by
    rw [← gibbs_sub hW₂ hgT hg]
    exact abs_gibbs_le hW₂ hdiff D hD
  have h3 := abs_sub_le (gibbs μ W₁ g) (gibbs μ W₂ (fun ω ↦ g (e₁ (e₂.symm ω))))
    (gibbs μ W₂ g)
  linarith

end MMGGeneral

end

end Aperanton.Measure
