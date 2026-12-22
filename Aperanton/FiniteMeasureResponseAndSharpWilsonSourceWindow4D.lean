/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FiniteSourceBoundsThroughTwoWilsonBlocks4D

/-!
# Logarithms and centred insertions under a finite measure

A microscopic restriction changes the measure. Compactness still
bounds the continuous integrands on every compact time interval.
The logarithm and normalized quotient on an empty fibre are identically
zero. This gives the same response equation on all fibres.
-/
namespace Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def finiteMass (A : X → ℝ) := ∫ x, Real.exp (A x) ∂μ

def finiteMean (A f : X → ℝ) := (∫ x, Real.exp (A x) * f x ∂μ) / finiteMass μ A

def finiteCov (A f g : X → ℝ) :=
  finiteMean μ A (fun x ↦ f x * g x) - finiteMean μ A f * finiteMean μ A g

variable [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] [IsFiniteMeasure μ]
  {A f g : X → ℝ}

theorem finite_tilt_deriv (hA : Continuous A) (hf : Continuous f) (hg : Continuous g) (u : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, Real.exp (A x + t * f x) * g x ∂μ)
      (∫ x, Real.exp (A x + u * f x) * (g x * f x) ∂μ) u := by
  let d := fun (p : ℝ × X) ↦ Real.exp (A p.2 + p.1 * f p.2) * (g p.2 * f p.2)
  have hd : Continuous d :=
    (Real.continuous_exp.comp ((hA.comp continuous_snd).add
      (continuous_fst.mul (hf.comp continuous_snd)))).mul
      ((hg.comp continuous_snd).mul (hf.comp continuous_snd))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall u 1).prod
    (isCompact_univ (X := X))).exists_bound_of_continuousOn hd.continuousOn
  have hc (t : ℝ) : Continuous (fun x ↦ Real.exp (A x + t * f x) * g x) :=
    (Real.continuous_exp.comp (hA.add (continuous_const.mul hf))).mul hg
  have hi := (hc u).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball u 1,
      HasDerivAt (fun t ↦ Real.exp (A x + t * f x) * g x) (d (t,x)) t := by
    refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    have h : HasDerivAt (fun t ↦ A x + t * f x) (f x) t := by
      simpa using (((hasDerivAt_id' t).mul_const (f x)).const_add (A x))
    exact (h.exp.mul_const (g x)).congr_deriv (by unfold d; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t x ↦ Real.exp (A x + t * f x) * g x)
    (F' := fun t x ↦ d (t, x)) (x₀ := u) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds u one_pos)
    (Filter.Eventually.of_forall fun t ↦ (hc t).aestronglyMeasurable) hi
    (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x t ht ↦ hC (t,x)
      ⟨Metric.ball_subset_closedBall ht, Set.mem_univ _⟩)
    (integrable_const _) hdiff).2

theorem finite_mass_deriv (hA : Continuous A) (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun t ↦ finiteMass μ (fun x ↦ A x + t * f x))
      (∫ x, Real.exp (A x + u * f x) * f x ∂μ) u := by
  simpa only [finiteMass, one_mul, mul_one] using
    finite_tilt_deriv μ hA hf (g := fun _ ↦ 1) continuous_const u

theorem finite_mass_pos [NeZero μ] (hA : Continuous A) : 0 < finiteMass μ A :=
  integral_exp_pos ((Real.continuous_exp.comp hA).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem finite_log_deriv (hA : Continuous A) (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun t ↦ Real.log (finiteMass μ (fun x ↦ A x + t * f x)))
      (finiteMean μ (fun x ↦ A x + u * f x) f) u := by
  by_cases h : μ = 0
  · subst μ
    simp only [finiteMean, finiteMass, integral_zero_measure, zero_div]
    exact hasDerivAt_const _ _
  have : NeZero μ := ⟨h⟩
  exact (finite_mass_deriv μ hA hf u).log
    (finite_mass_pos μ (hA.add (continuous_const.mul hf))).ne'

theorem finite_mean_deriv (hA : Continuous A) (hf : Continuous f) (hg : Continuous g) (u : ℝ) :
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
  exact ((finite_tilt_deriv μ hA hf hg u).div (finite_mass_deriv μ hA hf u) hp).congr_deriv
    (quot_deriv_eq _ _ _ _ hp)

theorem finite_var_bound (hA : Continuous A) (hf : Continuous f) {ρ : ℝ}
    (hb : ∀ x, |f x| ≤ ρ) : finiteCov μ A f f ∈ Set.Icc 0 (ρ ^ 2) := by
  by_cases h : μ = 0
  · subst μ
    simp [finiteCov, finiteMean, finiteMass, sq_nonneg]
  have : NeZero μ := ⟨h⟩
  let w := fun x ↦ Real.exp (A x)
  let m := finiteMean μ A f
  have hw : Integrable w μ := (Real.continuous_exp.comp hA).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun x ↦ w x * f x) μ :=
    ((Real.continuous_exp.comp hA).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x ↦ w x * (f x * f x)) μ :=
    ((Real.continuous_exp.comp hA).mul (hf.mul hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp := finite_mass_pos μ hA
  have he : (∫ x, w x * f x ∂μ) = m * finiteMass μ A :=
    (div_mul_cancel₀ _ hp.ne').symm
  have lo := integral_mono ((hi.mul_const (2*m)).sub (hw.mul_const (m*m))) h2
    (fun x ↦ show w x * f x * (2*m) - w x * (m*m) ≤ w x * (f x * f x) from by
      unfold w
      nlinarith only [mul_nonneg (Real.exp_pos (A x)).le (sq_nonneg (f x - m))])
  have up := integral_mono h2 (hw.mul_const (ρ ^ 2)) fun x ↦
    mul_le_mul_of_nonneg_left (show f x * f x ≤ ρ ^ 2 by
      simpa only [← sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
      (Real.exp_pos (A x)).le
  change (∫ x, w x * f x * (2*m) - w x * (m*m) ∂μ) ≤ _ at lo
  rw [integral_sub (hi.mul_const (2*m)) (hw.mul_const (m*m)), integral_mul_const,
    integral_mul_const, he] at lo
  rw [integral_mul_const] at up
  change (∫ x, w x * (f x * f x) ∂μ) / finiteMass μ A - m * m ∈ Set.Icc 0 (ρ ^ 2)
  change m * finiteMass μ A * (2*m) - finiteMass μ A * (m*m) ≤ _ at lo
  change _ ≤ finiteMass μ A * ρ ^ 2 at up
  constructor
  · rw [sub_nonneg, le_div_iff₀ hp]
    linarith
  · exact (sub_le_self _ (mul_self_nonneg _)).trans
      ((div_le_iff₀ hp).mpr (up.trans_eq (mul_comm _ _)))

theorem finite_log_window (hA : Continuous A) (hf : Continuous f) {ρ : ℝ}
    (hb : ∀ x, |f x| ≤ ρ) (t : ℝ) :
    Real.log (finiteMass μ (fun x ↦ A x + t * f x)) - Real.log (finiteMass μ A) -
      finiteMean μ A f * t ∈ Set.Icc 0 (ρ ^ 2 * t ^ 2 / 2) := by
  have hd := finite_log_deriv μ hA hf
  have hv := finite_mean_deriv μ hA hf hf
  have hc (u : ℝ) : Continuous (fun x ↦ A x + u * f x) := hA.add (continuous_const.mul hf)
  have hi := le_taylor_two_of_deriv2_le hd hv t (v := ρ ^ 2)
    (fun u _ ↦ (finite_var_bound μ (hc u) hf hb).2)
  have lo := le_taylor_two_of_deriv2_le
    (g := fun u ↦ -Real.log (finiteMass μ (fun x ↦ A x + u * f x)))
    (g' := fun u ↦ -finiteMean μ (fun x ↦ A x + u * f x) f)
    (g'' := fun u ↦ -finiteCov μ (fun x ↦ A x + u * f x) f f) (v := 0)
    (fun u ↦ (hd u).neg) (fun u ↦ (hv u).neg) t
    (fun u _ ↦ neg_nonpos.mpr (finite_var_bound μ (hc u) hf hb).1)
  simp only [zero_mul, add_zero] at hi lo
  constructor <;> linarith

end
end Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D
