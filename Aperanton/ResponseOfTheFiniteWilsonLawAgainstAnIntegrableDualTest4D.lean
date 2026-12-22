/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D

/-!
# Integrable dual tests of a continuous tilt

Differentiate the law while holding a possibly discontinuous test
fixed. Its absolute value enters the majorant. The normalized
derivative is a single centred pairing with the test.
-/
namespace Aperanton.ResponseOfTheFiniteWilsonLawAgainstAnIntegrableDualTest4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D

set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] {A f g : X → ℝ}

omit [IsFiniteMeasure μ] in
theorem integrable_left (hf : Continuous f) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine (hg.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (Set.mem_univ _)) (norm_nonneg _)

omit [IsFiniteMeasure μ] in
theorem tilt_test_deriv (hA : Continuous A) (hf : Continuous f) (hg : Integrable g μ) (u : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, Real.exp (A x + t * f x) * g x ∂μ)
      (∫ x, Real.exp (A x + u * f x) * (g x * f x) ∂μ) u := by
  let d := fun (p : ℝ × X) ↦ Real.exp (A p.2 + p.1 * f p.2) * f p.2
  have hd : Continuous d :=
    (Real.continuous_exp.comp ((hA.comp continuous_snd).add
      (continuous_fst.mul (hf.comp continuous_snd)))).mul (hf.comp continuous_snd)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall u 1).prod
    (isCompact_univ (X := X))).exists_bound_of_continuousOn hd.continuousOn
  have hc (t : ℝ) : Continuous (fun x ↦ Real.exp (A x + t * f x)) :=
    Real.continuous_exp.comp (hA.add (continuous_const.mul hf))
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball u 1,
      HasDerivAt (fun t ↦ Real.exp (A x + t * f x) * g x) (d (t,x) * g x) t := by
    refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    have h : HasDerivAt (fun t ↦ A x + t * f x) (f x) t := by
      simpa using (((hasDerivAt_id' t).mul_const (f x)).const_add (A x))
    exact (h.exp.mul_const (g x)).congr_deriv (by unfold d; ring)
  have dh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t x ↦ Real.exp (A x + t * f x) * g x)
    (F' := fun t x ↦ d (t, x) * g x) (x₀ := u) (bound := fun x ↦ C * ‖g x‖)
    (Metric.ball_mem_nhds u one_pos)
    (Filter.Eventually.of_forall fun t ↦ (hc t).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (integrable_left μ (hc u) hg)
    ((hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x t ht ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC (t,x)
        ⟨Metric.ball_subset_closedBall ht, Set.mem_univ _⟩) (norm_nonneg _))
    (hg.norm.const_mul C) hdiff).2
  exact dh.congr_deriv (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by unfold d; ring))

theorem mean_test_deriv (hA : Continuous A) (hf : Continuous f) (hg : Integrable g μ) (u : ℝ) :
    HasDerivAt (fun t ↦ finiteMean μ (fun x ↦ A x + t * f x) g)
      (finiteCov μ (fun x ↦ A x + u * f x) g f) u := by
  by_cases h : μ = 0
  · subst μ
    simp only [finiteCov, finiteMean, finiteMass, integral_zero_measure, zero_div, mul_zero,
      sub_zero]
    exact hasDerivAt_const _ _
  have : NeZero μ := ⟨h⟩
  have hp := (finite_mass_pos μ (hA.add (continuous_const.mul hf)) (A :=
    fun x ↦ A x + u * f x)).ne'
  exact ((tilt_test_deriv μ hA hf hg u).div (finite_mass_deriv μ hA hf u) hp).congr_deriv
    (quot_deriv_eq _ _ _ _ hp)

omit [IsFiniteMeasure μ] in
theorem covariance_centre (hA : Continuous A) (hf : Continuous f) (hg : Integrable g μ) :
    finiteCov μ A g f =
      finiteMean μ A (fun x ↦ (f x - finiteMean μ A f) * g x) := by
  let m := finiteMean μ A f
  have hi : Integrable (fun x ↦ Real.exp (A x) * g x) μ :=
    integrable_left μ (Real.continuous_exp.comp hA) hg
  have hj : Integrable (fun x ↦ Real.exp (A x) * f x * g x) μ :=
    integrable_left μ ((Real.continuous_exp.comp hA).mul hf) hg
  have he : (fun x ↦ Real.exp (A x) * ((f x - m) * g x)) =
      (fun x ↦ Real.exp (A x) * f x * g x - Real.exp (A x) * g x * m) :=
    funext fun _ ↦ by ring
  change finiteMean μ A (fun x ↦ g x * f x) - finiteMean μ A g * m =
    finiteMean μ A (fun x ↦ (f x - m) * g x)
  unfold finiteMean
  have ht : (fun x ↦ Real.exp (A x) * (g x * f x)) = (fun x ↦ Real.exp (A x) * f x * g x) :=
    funext fun _ ↦ by ring
  rw [he, integral_sub hj (hi.mul_const m), integral_mul_const, sub_div, div_mul_eq_mul_div, ht]

end
end Aperanton.ResponseOfTheFiniteWilsonLawAgainstAnIntegrableDualTest4D
