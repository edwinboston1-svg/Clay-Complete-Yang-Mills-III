/-
  Aperanton.OscillationContractionOfPositiveKernelSteps
  The contraction norm on weights modulo constants: a step that integrates a weight against a
  family of probability measures never expands the oscillation of a log-ratio, and contracts it
  by a fixed factor when the measures of the family dominate one another by a fixed fraction.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# The oscillation contraction of positive kernel steps

Two positive weights that differ by the factor `exp h` are at the distance `osc h = sup h - inf h`
modulo constants. One step of a ladder integrates a weight against a probability measure `κ v`
that depends on the coarse field `v`, so the log-ratio after the step is
`v ↦ log ∫ exp h ∂(κ v)`.

* `ratio_le_of_minorization`, `mix_exp_le_exp_contract`: the two scalar inequalities.
* `integral_le_of_minorization`: if `ε ∫ g ∂ν ≤ ∫ g ∂μ` for every nonnegative `g`, then
  `∫ f ∂μ ≤ (1 - ε) M + ε ∫ f ∂ν` for `f ≤ M`.
* `log_integral_exp_mem`: `lo ≤ log ∫ exp h ∂μ ≤ hi` for `lo ≤ h ≤ hi`: the step never expands
  the oscillation.
* `log_integral_exp_sub_le`: under the minorization of `μ` by `ν` with the fraction `ε`,
  `log ∫ exp h ∂μ - log ∫ exp h ∂ν ≤ log (ε + (1 - ε) exp (hi - lo))`.
* `log_integral_exp_sub_le_contract`: for `hi - lo ≤ ω₀` the right side is at most
  `(1 - ε exp (-ω₀)) (hi - lo)`.
* `kernel_oscillation_contract`: for a family `κ` of probability measures that dominate one
  another by the fraction `ε`, the log-ratio after the step oscillates by at most
  `(1 - ε exp (-ω₀)) (hi - lo)`.
* `geometric_of_step_contract`: `n` such steps contract by the `n`-th power of the factor.

The distance is Hilbert's projective distance of the two weights; the constant functions are the
direction it does not see.
-/

namespace Aperanton.OscillationContractionOfPositiveKernelSteps

open MeasureTheory

/-- the ratio bound: from `m ≤ a` and `b ≤ (1 - ε) M + ε a`, `b / a ≤ ε + (1 - ε) (M / m)` -/
theorem ratio_le_of_minorization {m M a b ε : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hε1 : ε ≤ 1)
    (ha : m ≤ a) (hb : b ≤ (1 - ε) * M + ε * a) : b / a ≤ ε + (1 - ε) * (M / m) := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  rw [div_le_iff₀ ha0]
  have h1 : M ≤ M / m * a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left ha hM
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hε1)
  nlinarith

/-- the contraction of the exponent: for `0 ≤ ω ≤ ω₀` and `0 ≤ ε`,
`ε + (1 - ε) exp ω ≤ exp ((1 - ε exp (-ω₀)) ω)` -/
theorem mix_exp_le_exp_contract {ε ω ω₀ : ℝ} (hε0 : 0 ≤ ε) (hω0 : 0 ≤ ω) (hω : ω ≤ ω₀) :
    ε + (1 - ε) * Real.exp ω ≤ Real.exp ((1 - ε * Real.exp (-ω₀)) * ω) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε * Real.exp (-ω₀) := ⟨_, rfl⟩
  rw [← hη]
  have h1 : 1 - η * ω ≤ Real.exp (-(η * ω)) := by
    have := Real.add_one_le_exp (-(η * ω))
    linarith
  have h2 : Real.exp ((1 - η) * ω) = Real.exp ω * Real.exp (-(η * ω)) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : ω + 1 ≤ Real.exp ω := Real.add_one_le_exp ω
  have h5 : Real.exp (-ω₀) * Real.exp ω ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h4 : η * ω * Real.exp ω ≤ ε * ω := by
    have e : η * ω * Real.exp ω = ε * ω * (Real.exp (-ω₀) * Real.exp ω) := by rw [hη]; ring
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg hε0 hω0) h5
  have h6 := mul_le_mul_of_nonneg_left h3 hε0
  have hexp : 0 < Real.exp ω := Real.exp_pos ω
  rw [h2]
  have h7 : ε + (1 - ε) * Real.exp ω ≤ Real.exp ω * (1 - η * ω) := by
    have e : Real.exp ω * (1 - η * ω) = Real.exp ω - η * ω * Real.exp ω := by ring
    rw [e]
    nlinarith
  exact le_trans h7 (mul_le_mul_of_nonneg_left h1 hexp.le)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The minorization bound.** If `ε ∫ g ∂ν ≤ ∫ g ∂μ` for every nonnegative integrable `g`, then
for `f ≤ M`: `∫ f ∂μ ≤ (1 - ε) M + ε ∫ f ∂ν`. -/
theorem integral_le_of_minorization {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε M : ℝ}
    (hmin : ∀ g : Ω → ℝ, (∀ x, 0 ≤ g x) → Integrable g μ → Integrable g ν →
      ε * ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ)
    {f : Ω → ℝ} (hf : ∀ x, f x ≤ M) (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ (1 - ε) * M + ε * ∫ x, f x ∂ν := by
  have h := hmin (fun x => M - f x) (fun x => sub_nonneg.mpr (hf x))
    ((integrable_const M).sub hfμ) ((integrable_const M).sub hfν)
  rw [integral_sub (integrable_const M) hfμ, integral_sub (integrable_const M) hfν] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

/-- **The step never expands.** For `lo ≤ h ≤ hi`, `lo ≤ log ∫ exp h ∂μ ≤ hi`. -/
theorem log_integral_exp_mem {μ : Measure Ω} [IsProbabilityMeasure μ] {lo hi : ℝ} {h : Ω → ℝ}
    (hb : ∀ x, lo ≤ h x ∧ h x ≤ hi) (hi' : Integrable (fun x => Real.exp (h x)) μ) :
    lo ≤ Real.log (∫ x, Real.exp (h x) ∂μ) ∧ Real.log (∫ x, Real.exp (h x) ∂μ) ≤ hi := by
  have h1 : Real.exp lo ≤ ∫ x, Real.exp (h x) ∂μ := by
    have := integral_mono (integrable_const (Real.exp lo)) hi'
      (fun x => Real.exp_le_exp.mpr (hb x).1)
    simpa using this
  have h2 : ∫ x, Real.exp (h x) ∂μ ≤ Real.exp hi := by
    have := integral_mono hi' (integrable_const (Real.exp hi))
      (fun x => Real.exp_le_exp.mpr (hb x).2)
    simpa using this
  have hpos : 0 < ∫ x, Real.exp (h x) ∂μ := lt_of_lt_of_le (Real.exp_pos lo) h1
  constructor
  · rw [Real.le_log_iff_exp_le hpos]
    exact h1
  · rw [Real.log_le_iff_le_exp hpos]
    exact h2

/-- **The two-measure bound.** If `μ` dominates `ν` by the fraction `ε` and `lo ≤ h ≤ hi`, then
`log ∫ exp h ∂μ - log ∫ exp h ∂ν ≤ log (ε + (1 - ε) exp (hi - lo))`. -/
theorem log_integral_exp_sub_le {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε lo hi : ℝ} (hε1 : ε ≤ 1)
    (hmin : ∀ g : Ω → ℝ, (∀ x, 0 ≤ g x) → Integrable g μ → Integrable g ν →
      ε * ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ)
    {h : Ω → ℝ} (hb : ∀ x, lo ≤ h x ∧ h x ≤ hi)
    (hiμ : Integrable (fun x => Real.exp (h x)) μ)
    (hiν : Integrable (fun x => Real.exp (h x)) ν) :
    Real.log (∫ x, Real.exp (h x) ∂μ) - Real.log (∫ x, Real.exp (h x) ∂ν) ≤
      Real.log (ε + (1 - ε) * Real.exp (hi - lo)) := by
  have ha : Real.exp lo ≤ ∫ x, Real.exp (h x) ∂ν := by
    have := integral_mono (integrable_const (Real.exp lo)) hiν
      (fun x => Real.exp_le_exp.mpr (hb x).1)
    simpa using this
  have hbμ : Real.exp lo ≤ ∫ x, Real.exp (h x) ∂μ := by
    have := integral_mono (integrable_const (Real.exp lo)) hiμ
      (fun x => Real.exp_le_exp.mpr (hb x).1)
    simpa using this
  have hb' := integral_le_of_minorization hmin (fun x => Real.exp_le_exp.mpr (hb x).2) hiμ hiν
  have ha0 : 0 < ∫ x, Real.exp (h x) ∂ν := lt_of_lt_of_le (Real.exp_pos lo) ha
  have hb0 : 0 < ∫ x, Real.exp (h x) ∂μ := lt_of_lt_of_le (Real.exp_pos lo) hbμ
  have hr := ratio_le_of_minorization (Real.exp_pos lo) (Real.exp_pos hi).le hε1 ha hb'
  rw [← Real.exp_sub] at hr
  rw [← Real.log_div hb0.ne' ha0.ne']
  exact Real.log_le_log (div_pos hb0 ha0) hr

/-- **The contraction.** With `lo ≤ hi` and `hi - lo ≤ ω₀`, the two-measure bound is at most
`(1 - ε exp (-ω₀)) (hi - lo)`. -/
theorem log_integral_exp_sub_le_contract {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε lo hi ω₀ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmin : ∀ g : Ω → ℝ, (∀ x, 0 ≤ g x) → Integrable g μ → Integrable g ν →
      ε * ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ)
    {h : Ω → ℝ} (hb : ∀ x, lo ≤ h x ∧ h x ≤ hi) (hlohi : lo ≤ hi) (hω : hi - lo ≤ ω₀)
    (hiμ : Integrable (fun x => Real.exp (h x)) μ)
    (hiν : Integrable (fun x => Real.exp (h x)) ν) :
    Real.log (∫ x, Real.exp (h x) ∂μ) - Real.log (∫ x, Real.exp (h x) ∂ν) ≤
      (1 - ε * Real.exp (-ω₀)) * (hi - lo) := by
  have h1 := log_integral_exp_sub_le hε1 hmin hb hiμ hiν
  have h2 := mix_exp_le_exp_contract hε0 (sub_nonneg.mpr hlohi) hω
  have hpos : 0 < ε + (1 - ε) * Real.exp (hi - lo) := by
    have := Real.exp_pos (hi - lo)
    have h3 : 1 ≤ Real.exp (hi - lo) := Real.one_le_exp (sub_nonneg.mpr hlohi)
    nlinarith
  have h4 : Real.log (ε + (1 - ε) * Real.exp (hi - lo)) ≤ (1 - ε * Real.exp (-ω₀)) * (hi - lo) := by
    rw [Real.log_le_iff_le_exp hpos]
    exact h2
  linarith

/-- **The oscillation contraction of one step.** A family `κ` of probability measures that
dominate one another by the fraction `ε`, and `lo ≤ h ≤ hi` with `hi - lo ≤ ω₀`: the log-ratio
after the step, `v ↦ log ∫ exp h ∂(κ v)`, differs between two coarse fields by at most
`(1 - ε exp (-ω₀)) (hi - lo)`. -/
theorem kernel_oscillation_contract {ι : Type*} (κ : ι → Measure Ω)
    [∀ v, IsProbabilityMeasure (κ v)] {ε lo hi ω₀ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmin : ∀ v v' : ι, ∀ g : Ω → ℝ, (∀ x, 0 ≤ g x) → Integrable g (κ v) → Integrable g (κ v') →
      ε * ∫ x, g x ∂(κ v') ≤ ∫ x, g x ∂(κ v))
    {h : Ω → ℝ} (hb : ∀ x, lo ≤ h x ∧ h x ≤ hi) (hlohi : lo ≤ hi) (hω : hi - lo ≤ ω₀)
    (hint : ∀ v, Integrable (fun x => Real.exp (h x)) (κ v)) (v v' : ι) :
    |Real.log (∫ x, Real.exp (h x) ∂(κ v)) - Real.log (∫ x, Real.exp (h x) ∂(κ v'))| ≤
      (1 - ε * Real.exp (-ω₀)) * (hi - lo) := by
  rw [abs_le]
  constructor
  · have := log_integral_exp_sub_le_contract hε0 hε1 (hmin v' v) hb hlohi hω (hint v') (hint v)
    linarith
  · exact log_integral_exp_sub_le_contract hε0 hε1 (hmin v v') hb hlohi hω (hint v) (hint v')

/-- **Many steps.** If each step contracts the oscillation by the factor `τ ≥ 0`, then `n` steps
contract it by `τ ^ n`. -/
theorem geometric_of_step_contract {ω : ℕ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : ∀ j, ω (j + 1) ≤ τ * ω j) (n : ℕ) : ω n ≤ τ ^ n * ω 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc ω (k + 1) ≤ τ * ω k := hstep k
      _ ≤ τ * (τ ^ k * ω 0) := mul_le_mul_of_nonneg_left ih hτ
      _ = τ ^ (k + 1) * ω 0 := by ring

end Aperanton.OscillationContractionOfPositiveKernelSteps
