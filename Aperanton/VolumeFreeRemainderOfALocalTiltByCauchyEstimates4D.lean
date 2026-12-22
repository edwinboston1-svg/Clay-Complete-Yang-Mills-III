/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# The remainder of a local tilt does not see the volume

Namespace `Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D`.

## What it binds

A probability measure `μ` on any measurable space, a bounded measurable observable `A`
(`|A| ≤ a`), a bounded measurable exponent `V` (`|V| ≤ b`), and the mean of `A` under the
law `exp V dμ / ∫ exp V dμ` (`tiltedMean μ A V`).

## What it proves

* `hasDerivAt_tiltInt`, `differentiable_tiltInt`: for bounded measurable `g`, the function
  `z ↦ ∫ g exp (z V) dμ` of a complex `z` is entire, with the derivative
  `∫ g V exp (z V) dμ`.
* `norm_tiltDen_sub_one_le`, `half_le_norm_tiltDen`, `norm_tiltNum_le`,
  `norm_tiltRatio_le`: for `‖z‖ b ≤ 1/4` the denominator `∫ exp (z V) dμ` is within `1/2` of
  `1`, the numerator is at most `(3/2) a`, and the ratio is at most `3 a`.
* `norm_iteratedDeriv_tiltRatio_le`: for `0 < R` and `R b ≤ 1/4` the derivative of the order
  `k` of the ratio at `0` is at most `k! · 3 a / R ^ k` (Cauchy's estimate on the circle of
  the radius `R`).
* `tiltedMean_sub_coeffs_le`: THE LOCAL EXPANSION. For `2 ≤ R` and `R b ≤ 1/4`, and every
  `K`: `|tiltedMean μ A V − ∑ k < K, tiltCoeff μ A V k| ≤ 6 a / R ^ K`, where
  `tiltCoeff μ A V k` is the Taylor coefficient of the order `k` of the ratio at `0`.
* `tiltCoeff_zero`, `tiltCoeff_one`: the coefficient of the order `0` is `∫ A dμ`; the one of
  the order `1` is the covariance `∫ A V dμ − ∫ A dμ ∫ V dμ`.
* `shielded_expansion`: THE REMAINDER FREE OF THE VOLUME. If the mean of `A` under a second
  exponent `W` is within `δ` of its mean under `V`, then
  `|tiltedMean μ A W − ∑ k < K, tiltCoeff μ A V k| ≤ δ + 6 a / R ^ K`.
* `shielded_sum_expansion`: for finitely many observables `A i` with weights `c i`, local
  exponents `V i` and one exponent `W`:
  `|∑ i, c i · tiltedMean μ (A i) W − ∑ i, c i · ∑ k < K, tiltCoeff μ (A i) (V i) k|
    ≤ (∑ i, |c i|) · (δ + 6 a / R ^ K)`.
* `schur_quadratic_bound`, `kernel_remainder_le`: THE REMAINDER OF A KERNEL AS A QUADRATIC
  FORM. If a kernel `m` and its expansion `p` differ entrywise by at most `ρ`, and the rows
  and the columns of `ρ` have sums at most `S`, then
  `|∑ c i c j m i j − ∑ c i c j p i j| ≤ S ∑ c i ²`.

## How it is used

`W` is the whole non-quadratic part of an action on a box of any size and `V i` its part
inside a ball of a fixed radius around the support of `A i`. The hypothesis of
`shielded_expansion` is the shield of that ball (the mean of a local observable moves by at
most `δ` when the weight is changed outside the ball). The bound `b` of `V i` is the number
of sites of the ball times the size of one local term, and the right side
`δ + 6 a / R ^ K` holds no factor of the number of sites of the box.

## Its strength

No hypothesis on `μ` beyond a probability measure; `A` and `V` measurable and bounded; `W`
enters through the one inequality of `shielded_expansion`.
-/

namespace Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D

open MeasureTheory Metric Filter Topology
open scoped Nat

set_option autoImplicit false

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The integral of `g` against the complex tilt `exp (z V)`. -/
def tiltInt (g : Ω → ℂ) (V : Ω → ℝ) (z : ℂ) : ℂ :=
  ∫ ω, g ω * Complex.exp (z * (V ω : ℂ)) ∂μ

/-- The ratio of the tilted integral of `A` to the tilted mass, at a complex tilt. -/
def tiltRatio (A V : Ω → ℝ) (z : ℂ) : ℂ :=
  tiltInt μ (fun ω ↦ (A ω : ℂ)) V z / tiltInt μ (fun _ ↦ (1 : ℂ)) V z

/-- The Taylor coefficient of the order `k` of the ratio at the tilt `0`. -/
def tiltCoeff (A V : Ω → ℝ) (k : ℕ) : ℝ :=
  ((k ! : ℂ)⁻¹ * iteratedDeriv k (tiltRatio μ A V) 0).re

/-- The mean of `A` under the law `exp W dμ / ∫ exp W dμ`. -/
def tiltedMean (A W : Ω → ℝ) : ℝ :=
  (∫ ω, A ω * Real.exp (W ω) ∂μ) / ∫ ω, Real.exp (W ω) ∂μ

theorem measurable_tilt {g : Ω → ℂ} {V : Ω → ℝ} (hg : Measurable g) (hV : Measurable V)
    (z : ℂ) : Measurable (fun ω ↦ g ω * Complex.exp (z * (V ω : ℂ))) :=
  hg.mul (Complex.measurable_exp.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp hV)))

omit [MeasurableSpace Ω] in
theorem norm_tilt_le {g : Ω → ℂ} {V : Ω → ℝ} {a b : ℝ} (ha : ∀ ω, ‖g ω‖ ≤ a)
    (hb : ∀ ω, |V ω| ≤ b) (z : ℂ) (ω : Ω) :
    ‖g ω * Complex.exp (z * (V ω : ℂ))‖ ≤ a * Real.exp (‖z‖ * b) := by
  have h0 : 0 ≤ a := (norm_nonneg _).trans (ha ω)
  rw [norm_mul]
  refine mul_le_mul (ha ω) ?_ (norm_nonneg _) h0
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg z)

theorem integrable_tilt {g : Ω → ℂ} {V : Ω → ℝ} (hg : Measurable g) (hV : Measurable V)
    {a b : ℝ} (ha : ∀ ω, ‖g ω‖ ≤ a) (hb : ∀ ω, |V ω| ≤ b) (z : ℂ) :
    Integrable (fun ω ↦ g ω * Complex.exp (z * (V ω : ℂ))) μ :=
  Integrable.of_bound (measurable_tilt hg hV z).aestronglyMeasurable
    (a * Real.exp (‖z‖ * b)) (Eventually.of_forall (norm_tilt_le ha hb z))

/-- The tilted integral is differentiable in the complex tilt. -/
theorem hasDerivAt_tiltInt {g : Ω → ℂ} {V : Ω → ℝ} (hg : Measurable g) (hV : Measurable V)
    {a b : ℝ} (ha : ∀ ω, ‖g ω‖ ≤ a) (hb : ∀ ω, |V ω| ≤ b) (z₀ : ℂ) :
    HasDerivAt (tiltInt μ g V) (tiltInt μ (fun ω ↦ g ω * (V ω : ℂ)) V z₀) z₀ := by
  have hgV : Measurable (fun ω ↦ g ω * (V ω : ℂ)) :=
    hg.mul (Complex.measurable_ofReal.comp hV)
  have hgVb : ∀ ω, ‖g ω * (V ω : ℂ)‖ ≤ a * b := by
    intro ω
    have h0 : 0 ≤ a := (norm_nonneg _).trans (ha ω)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (ha ω) (hb ω) (abs_nonneg _) h0
  have hbound : ∀ᵐ ω ∂μ, ∀ x ∈ ball z₀ 1,
      ‖g ω * (V ω : ℂ) * Complex.exp (x * (V ω : ℂ))‖ ≤
        a * b * Real.exp ((‖z₀‖ + 1) * b) := by
    refine Eventually.of_forall fun ω x hx ↦ ?_
    have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb ω)
    have hab : 0 ≤ a * b := (norm_nonneg _).trans (hgVb ω)
    have hx' : ‖x‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖x - z₀‖ < 1 := by simpa [dist_eq_norm] using hx
      have h2 : ‖x‖ ≤ ‖x - z₀‖ + ‖z₀‖ := by
        simpa using norm_add_le (x - z₀) z₀
      linarith
    refine (norm_tilt_le hgVb hb x ω).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx' hb0)) hab
  have hdiff : ∀ᵐ ω ∂μ, ∀ x ∈ ball z₀ 1,
      HasDerivAt (fun z : ℂ ↦ g ω * Complex.exp (z * (V ω : ℂ)))
        (g ω * (V ω : ℂ) * Complex.exp (x * (V ω : ℂ))) x := by
    refine Eventually.of_forall fun ω x _ ↦ ?_
    have h1 : HasDerivAt (fun z : ℂ ↦ z * (V ω : ℂ)) (V ω : ℂ) x := by
      simpa using (hasDerivAt_id x).mul_const (V ω : ℂ)
    have h2 := (h1.cexp).const_mul (g ω)
    refine h2.congr_deriv ?_
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (z : ℂ) ω ↦ g ω * Complex.exp (z * (V ω : ℂ)))
    (F' := fun (z : ℂ) ω ↦ g ω * (V ω : ℂ) * Complex.exp (z * (V ω : ℂ)))
    (bound := fun _ ↦ a * b * Real.exp ((‖z₀‖ + 1) * b))
    (ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (measurable_tilt hg hV z).aestronglyMeasurable)
    (integrable_tilt μ hg hV ha hb z₀)
    (measurable_tilt hgV hV z₀).aestronglyMeasurable
    hbound (integrable_const _) hdiff).2

theorem differentiable_tiltInt {g : Ω → ℂ} {V : Ω → ℝ} (hg : Measurable g)
    (hV : Measurable V) {a b : ℝ} (ha : ∀ ω, ‖g ω‖ ≤ a) (hb : ∀ ω, |V ω| ≤ b) :
    Differentiable ℂ (tiltInt μ g V) :=
  fun z ↦ (hasDerivAt_tiltInt μ hg hV ha hb z).differentiableAt

omit [MeasurableSpace Ω] in
/-- On the disc `‖z‖ b ≤ 1/4` the complex exponential of the tilt is within `1/2` of `1`. -/
theorem norm_cexp_tilt_sub_one_le {V : Ω → ℝ} {b : ℝ} (hb : ∀ ω, |V ω| ≤ b) {z : ℂ}
    (hz : ‖z‖ * b ≤ 1 / 4) (ω : Ω) : ‖Complex.exp (z * (V ω : ℂ)) - 1‖ ≤ 1 / 2 := by
  have h1 : ‖z * (V ω : ℂ)‖ ≤ 1 / 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg z)).trans hz
  have h2 := Complex.norm_exp_sub_one_le (x := z * (V ω : ℂ)) (h1.trans (by norm_num))
  linarith

theorem norm_tiltDen_sub_one_le {V : Ω → ℝ} (hV : Measurable V) {b : ℝ}
    (hb : ∀ ω, |V ω| ≤ b) {z : ℂ} (hz : ‖z‖ * b ≤ 1 / 4) :
    ‖tiltInt μ (fun _ ↦ (1 : ℂ)) V z - 1‖ ≤ 1 / 2 := by
  have hint : Integrable (fun ω ↦ (1 : ℂ) * Complex.exp (z * (V ω : ℂ))) μ :=
    integrable_tilt μ measurable_const hV (a := 1) (fun _ ↦ by simp) hb z
  have he : tiltInt μ (fun _ ↦ (1 : ℂ)) V z - 1 =
      ∫ ω, ((1 : ℂ) * Complex.exp (z * (V ω : ℂ)) - 1) ∂μ := by
    rw [integral_sub hint (integrable_const _)]
    simp [tiltInt]
  rw [he]
  have hn := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω ↦ (1 : ℂ) * Complex.exp (z * (V ω : ℂ)) - 1) (C := 1 / 2)
    (Eventually.of_forall fun ω ↦ by simpa using norm_cexp_tilt_sub_one_le hb hz ω)
  simpa using hn

theorem half_le_norm_tiltDen {V : Ω → ℝ} (hV : Measurable V) {b : ℝ}
    (hb : ∀ ω, |V ω| ≤ b) {z : ℂ} (hz : ‖z‖ * b ≤ 1 / 4) :
    1 / 2 ≤ ‖tiltInt μ (fun _ ↦ (1 : ℂ)) V z‖ := by
  have h1 := norm_tiltDen_sub_one_le μ hV hb hz
  have h2 : ‖(1 : ℂ)‖ ≤ ‖tiltInt μ (fun _ ↦ (1 : ℂ)) V z‖ +
      ‖tiltInt μ (fun _ ↦ (1 : ℂ)) V z - 1‖ := by
    have := norm_sub_le (tiltInt μ (fun _ ↦ (1 : ℂ)) V z)
      (tiltInt μ (fun _ ↦ (1 : ℂ)) V z - 1)
    simpa using this
  rw [norm_one] at h2
  linarith

theorem norm_tiltNum_le {A V : Ω → ℝ} {a b : ℝ} (ha : ∀ ω, |A ω| ≤ a)
    (hb : ∀ ω, |V ω| ≤ b) {z : ℂ} (hz : ‖z‖ * b ≤ 1 / 4) :
    ‖tiltInt μ (fun ω ↦ (A ω : ℂ)) V z‖ ≤ 3 / 2 * a := by
  have hn := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω ↦ (A ω : ℂ) * Complex.exp (z * (V ω : ℂ))) (C := 3 / 2 * a)
    (Eventually.of_forall fun ω ↦ by
      have h0 : 0 ≤ a := (abs_nonneg _).trans (ha ω)
      have h1 := norm_cexp_tilt_sub_one_le hb hz ω
      have h2 : ‖Complex.exp (z * (V ω : ℂ))‖ ≤ 3 / 2 := by
        have := norm_add_le (Complex.exp (z * (V ω : ℂ)) - 1) (1 : ℂ)
        simp only [sub_add_cancel, norm_one] at this
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |A ω| * ‖Complex.exp (z * (V ω : ℂ))‖ ≤ a * (3 / 2) :=
            mul_le_mul (ha ω) h2 (norm_nonneg _) h0
        _ = 3 / 2 * a := by ring)
  simpa [tiltInt] using hn

theorem norm_tiltRatio_le {A V : Ω → ℝ} (hV : Measurable V) {a b : ℝ}
    (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |V ω| ≤ b) {z : ℂ} (hz : ‖z‖ * b ≤ 1 / 4) :
    ‖tiltRatio μ A V z‖ ≤ 3 * a := by
  have hd := half_le_norm_tiltDen μ hV hb hz
  have hn := norm_tiltNum_le μ ha hb hz
  have hpos : 0 < ‖tiltInt μ (fun _ ↦ (1 : ℂ)) V z‖ := lt_of_lt_of_le (by norm_num) hd
  rw [tiltRatio, norm_div, div_le_iff₀ hpos]
  have h0 : 0 ≤ 3 * a := by
    have := (norm_nonneg _).trans hn
    linarith
  calc ‖tiltInt μ (fun ω ↦ (A ω : ℂ)) V z‖ ≤ 3 / 2 * a := hn
    _ = 3 * a * (1 / 2) := by ring
    _ ≤ 3 * a * ‖tiltInt μ (fun _ ↦ (1 : ℂ)) V z‖ := mul_le_mul_of_nonneg_left hd h0

theorem differentiableOn_tiltRatio {A V : Ω → ℝ} (hA : Measurable A) (hV : Measurable V)
    {a b R : ℝ} (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |V ω| ≤ b) (hRb : R * b ≤ 1 / 4) :
    DifferentiableOn ℂ (tiltRatio μ A V) (closedBall 0 R) := by
  intro z hz
  have hzn : ‖z‖ ≤ R := by simpa using hz
  have hzb : ‖z‖ * b ≤ 1 / 4 := by
    rcases le_or_gt 0 b with hb0 | hb0
    · exact (mul_le_mul_of_nonneg_right hzn hb0).trans hRb
    · have : ‖z‖ * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) hb0.le
      linarith
  have hne : tiltInt μ (fun _ ↦ (1 : ℂ)) V z ≠ 0 := by
    intro h0
    have := half_le_norm_tiltDen μ hV hb hzb
    rw [h0, norm_zero] at this
    linarith
  have hN := (differentiable_tiltInt μ (g := fun ω ↦ (A ω : ℂ))
    (Complex.measurable_ofReal.comp hA) hV (a := a)
    (fun ω ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha ω) hb) z
  have hD := (differentiable_tiltInt μ (g := fun _ ↦ (1 : ℂ)) measurable_const hV (a := 1)
    (fun _ ↦ by simp) hb) z
  exact (hN.div hD hne).differentiableWithinAt

/-- Cauchy's estimate for the Taylor coefficients of the ratio. -/
theorem norm_iteratedDeriv_tiltRatio_le {A V : Ω → ℝ} (hA : Measurable A) (hV : Measurable V)
    {a b R : ℝ} (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |V ω| ≤ b) (hR : 0 < R)
    (hRb : R * b ≤ 1 / 4) (k : ℕ) :
    ‖iteratedDeriv k (tiltRatio μ A V) 0‖ ≤ k ! * (3 * a) / R ^ k := by
  have hd := differentiableOn_tiltRatio μ hA hV ha hb hRb
  have hcl : DiffContOnCl ℂ (tiltRatio μ A V) (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) hR.ne']
    exact hd
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hcl fun z hz ↦ ?_
  have hzn : ‖z‖ = R := by simpa using hz
  exact norm_tiltRatio_le μ hV ha hb (by rw [hzn]; exact hRb)

omit [IsProbabilityMeasure μ] in
/-- At the tilt `1` the ratio is the mean under the law `exp V dμ / ∫ exp V dμ`. -/
theorem tiltRatio_one {A V : Ω → ℝ} :
    tiltRatio μ A V 1 = ((tiltedMean μ A V : ℝ) : ℂ) := by
  have h1 : tiltInt μ (fun ω ↦ (A ω : ℂ)) V 1 =
      ((∫ ω, A ω * Real.exp (V ω) ∂μ : ℝ) : ℂ) := by
    rw [tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Complex.ofReal_exp]
  have h2 : tiltInt μ (fun _ ↦ (1 : ℂ)) V 1 = ((∫ ω, Real.exp (V ω) ∂μ : ℝ) : ℂ) := by
    rw [tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Complex.ofReal_exp]
  rw [tiltRatio, h1, h2, tiltedMean, Complex.ofReal_div]

/-- **The local expansion.** The mean under the tilt is its Taylor polynomial of any degree
    up to `6 a / R ^ K`. -/
theorem tiltedMean_sub_coeffs_le {A V : Ω → ℝ} (hA : Measurable A) (hV : Measurable V)
    {a b R : ℝ} (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |V ω| ≤ b) (hR : 2 ≤ R)
    (hRb : R * b ≤ 1 / 4) (K : ℕ) :
    |tiltedMean μ A V - ∑ k ∈ Finset.range K, tiltCoeff μ A V k| ≤ 6 * a / R ^ K := by
  have hR0 : 0 < R := by linarith
  have hR1 : (1 : ℝ) < R := by linarith
  set f := tiltRatio μ A V with hf
  have hd := differentiableOn_tiltRatio μ hA hV ha hb hRb
  have h1mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR1
  have hs := Complex.hasSum_taylorSeries_on_ball (f := f) (c := 0) (r := R)
    (hd.mono ball_subset_closedBall) h1mem
  have ht : ∀ k : ℕ, (k ! : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ k • iteratedDeriv k f 0 =
      (k ! : ℂ)⁻¹ * iteratedDeriv k f 0 := by
    intro k
    simp
  simp only [ht] at hs
  have h0a : 0 ≤ 3 * a := by
    have := norm_tiltRatio_le μ (A := A) (V := V) (z := 0) hV ha hb (by simp)
    exact (norm_nonneg _).trans this
  have hbd : ∀ k : ℕ, ‖(k ! : ℂ)⁻¹ * iteratedDeriv k f 0‖ ≤ 3 * a / R ^ k := by
    intro k
    have hc := norm_iteratedDeriv_tiltRatio_le μ hA hV ha hb hR0 hRb k
    have hk : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc ((k ! : ℝ))⁻¹ * ‖iteratedDeriv k f 0‖
        ≤ ((k ! : ℝ))⁻¹ * (k ! * (3 * a) / R ^ k) :=
          mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hk.le)
      _ = 3 * a / R ^ k := by
          field_simp
  have htail := (hasSum_nat_add_iff' K).mpr hs
  have hgeo : HasSum (fun k : ℕ ↦ 3 * a / R ^ K * (R⁻¹) ^ k)
      (3 * a / R ^ K * (1 - R⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (inv_nonneg.mpr hR0.le) (inv_lt_one_of_one_lt₀ hR1)).mul_left _
  have hle : ‖f 1 - ∑ i ∈ Finset.range K, (i ! : ℂ)⁻¹ * iteratedDeriv i f 0‖ ≤
      3 * a / R ^ K * (1 - R⁻¹)⁻¹ := by
    refine htail.norm_le_of_bounded hgeo fun k ↦ ?_
    refine (hbd (k + K)).trans_eq ?_
    rw [pow_add, inv_pow]
    field_simp
  have hinv : (1 - R⁻¹)⁻¹ ≤ 2 := by
    have h2 : R⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hR0 (by norm_num)]
      simpa using hR
    have h3 : (1 : ℝ) / 2 ≤ 1 - R⁻¹ := by linarith
    calc (1 - R⁻¹)⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) h3
      _ = 2 := by norm_num
  have hpow : 0 ≤ 3 * a / R ^ K := div_nonneg h0a (pow_pos hR0 K).le
  have hre : tiltedMean μ A V - ∑ k ∈ Finset.range K, tiltCoeff μ A V k =
      (f 1 - ∑ i ∈ Finset.range K, (i ! : ℂ)⁻¹ * iteratedDeriv i f 0).re := by
    rw [Complex.sub_re, Complex.re_sum, hf, tiltRatio_one, Complex.ofReal_re]
    rfl
  rw [hre]
  calc |(f 1 - ∑ i ∈ Finset.range K, (i ! : ℂ)⁻¹ * iteratedDeriv i f 0).re|
      ≤ ‖f 1 - ∑ i ∈ Finset.range K, (i ! : ℂ)⁻¹ * iteratedDeriv i f 0‖ :=
        Complex.abs_re_le_norm _
    _ ≤ 3 * a / R ^ K * (1 - R⁻¹)⁻¹ := hle
    _ ≤ 3 * a / R ^ K * 2 := mul_le_mul_of_nonneg_left hinv hpow
    _ = 6 * a / R ^ K := by ring

/-- The coefficient of the order `0` is the mean of `A`. -/
theorem tiltCoeff_zero {A V : Ω → ℝ} : tiltCoeff μ A V 0 = ∫ ω, A ω ∂μ := by
  have h1 : tiltInt μ (fun ω ↦ (A ω : ℂ)) V 0 = ((∫ ω, A ω ∂μ : ℝ) : ℂ) := by
    rw [tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp
  have h2 : tiltInt μ (fun _ ↦ (1 : ℂ)) V 0 = 1 := by
    simp [tiltInt]
  simp [tiltCoeff, tiltRatio, h1, h2]

/-- The coefficient of the order `1` is the covariance of `A` and `V`. -/
theorem tiltCoeff_one {A V : Ω → ℝ} (hA : Measurable A) (hV : Measurable V) {a b : ℝ}
    (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |V ω| ≤ b) :
    tiltCoeff μ A V 1 = (∫ ω, A ω * V ω ∂μ) - (∫ ω, A ω ∂μ) * ∫ ω, V ω ∂μ := by
  have hAc : Measurable (fun ω ↦ (A ω : ℂ)) := Complex.measurable_ofReal.comp hA
  have hAb : ∀ ω, ‖(A ω : ℂ)‖ ≤ a := fun ω ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact ha ω
  have hN := hasDerivAt_tiltInt μ hAc hV hAb hb 0
  have hD := hasDerivAt_tiltInt μ (g := fun _ ↦ (1 : ℂ)) measurable_const hV (a := 1)
    (fun _ ↦ by simp) hb 0
  have hD0 : tiltInt μ (fun _ ↦ (1 : ℂ)) V 0 = 1 := by simp [tiltInt]
  have hN0 : tiltInt μ (fun ω ↦ (A ω : ℂ)) V 0 = ((∫ ω, A ω ∂μ : ℝ) : ℂ) := by
    rw [tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hN1 : tiltInt μ (fun ω ↦ (A ω : ℂ) * (V ω : ℂ)) V 0 =
      ((∫ ω, A ω * V ω ∂μ : ℝ) : ℂ) := by
    rw [tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hD1 : tiltInt μ (fun ω ↦ (1 : ℂ) * (V ω : ℂ)) V 0 = ((∫ ω, V ω ∂μ : ℝ) : ℂ) := by
    rw [tiltInt, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hne : tiltInt μ (fun _ ↦ (1 : ℂ)) V 0 ≠ 0 := by rw [hD0]; exact one_ne_zero
  have hq : HasDerivAt (tiltRatio μ A V) _ 0 := hN.fun_div hD hne
  have hderiv : deriv (tiltRatio μ A V) 0 =
      (((∫ ω, A ω * V ω ∂μ) - (∫ ω, A ω ∂μ) * ∫ ω, V ω ∂μ : ℝ) : ℂ) := by
    rw [hq.deriv, hN0, hN1, hD0, hD1]
    push_cast
    ring
  simp [tiltCoeff, iteratedDeriv_one, hderiv]

/-- **The remainder free of the volume.** If the mean of `A` under the exponent `W` is within
    `δ` of its mean under `V`, the expansion in `V` holds for `W` up to `δ + 6 a / R ^ K`. -/
theorem shielded_expansion {A V W : Ω → ℝ} (hA : Measurable A) (hV : Measurable V)
    {a b R δ : ℝ} (ha : ∀ ω, |A ω| ≤ a) (hb : ∀ ω, |V ω| ≤ b) (hR : 2 ≤ R)
    (hRb : R * b ≤ 1 / 4) (K : ℕ)
    (hshield : |tiltedMean μ A W - tiltedMean μ A V| ≤ δ) :
    |tiltedMean μ A W - ∑ k ∈ Finset.range K, tiltCoeff μ A V k| ≤ δ + 6 * a / R ^ K := by
  have h := tiltedMean_sub_coeffs_le μ hA hV ha hb hR hRb K
  calc |tiltedMean μ A W - ∑ k ∈ Finset.range K, tiltCoeff μ A V k|
      = |(tiltedMean μ A W - tiltedMean μ A V) +
          (tiltedMean μ A V - ∑ k ∈ Finset.range K, tiltCoeff μ A V k)| := by ring_nf
    _ ≤ |tiltedMean μ A W - tiltedMean μ A V| +
          |tiltedMean μ A V - ∑ k ∈ Finset.range K, tiltCoeff μ A V k| := abs_add_le _ _
    _ ≤ δ + 6 * a / R ^ K := add_le_add hshield h

/-- **The sum over the sites.** For finitely many local observables with weights `c i`, local
    exponents `V i` and one exponent `W`, the sum of the remainders is at most the sum of the
    weights times `δ + 6 a / R ^ K`: no factor of the number of sites of the box beyond the
    weights. -/
theorem shielded_sum_expansion {ι : Type*} (s : Finset ι) {A V : ι → Ω → ℝ} {W : Ω → ℝ}
    (c : ι → ℝ) (hA : ∀ i ∈ s, Measurable (A i)) (hV : ∀ i ∈ s, Measurable (V i))
    {a b R δ : ℝ} (ha : ∀ i ∈ s, ∀ ω, |A i ω| ≤ a) (hb : ∀ i ∈ s, ∀ ω, |V i ω| ≤ b)
    (hR : 2 ≤ R) (hRb : R * b ≤ 1 / 4) (K : ℕ)
    (hshield : ∀ i ∈ s, |tiltedMean μ (A i) W - tiltedMean μ (A i) (V i)| ≤ δ) :
    |∑ i ∈ s, c i * tiltedMean μ (A i) W -
        ∑ i ∈ s, c i * ∑ k ∈ Finset.range K, tiltCoeff μ (A i) (V i) k| ≤
      (∑ i ∈ s, |c i|) * (δ + 6 * a / R ^ K) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (shielded_expansion μ (hA i hi) (hV i hi) (ha i hi) (hb i hi) hR hRb K (hshield i hi))
    (abs_nonneg _)

/-- **Schur's test for a quadratic form.** A kernel whose rows and columns have absolute sums
    at most `S` gives a quadratic form at most `S` times the sum of the squares. -/
theorem schur_quadratic_bound {ι : Type*} (s : Finset ι) (c : ι → ℝ) (r : ι → ι → ℝ) {S : ℝ}
    (hrow : ∀ i ∈ s, ∑ j ∈ s, |r i j| ≤ S) (hcol : ∀ j ∈ s, ∑ i ∈ s, |r i j| ≤ S) :
    |∑ i ∈ s, ∑ j ∈ s, c i * c j * r i j| ≤ S * ∑ i ∈ s, c i ^ 2 := by
  have h1 : ∀ i j, |c i * c j * r i j| ≤ c i ^ 2 / 2 * |r i j| + c j ^ 2 / 2 * |r i j| := by
    intro i j
    rw [abs_mul, abs_mul]
    have h : |c i| * |c j| ≤ c i ^ 2 / 2 + c j ^ 2 / 2 := by
      nlinarith [sq_nonneg (|c i| - |c j|), sq_abs (c i), sq_abs (c j)]
    calc |c i| * |c j| * |r i j| ≤ (c i ^ 2 / 2 + c j ^ 2 / 2) * |r i j| :=
          mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = c i ^ 2 / 2 * |r i j| + c j ^ 2 / 2 * |r i j| := by ring
  have hA : ∑ i ∈ s, ∑ j ∈ s, c i ^ 2 / 2 * |r i j| ≤ ∑ i ∈ s, c i ^ 2 / 2 * S := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (by positivity)
  have hB : ∑ i ∈ s, ∑ j ∈ s, c j ^ 2 / 2 * |r i j| ≤ ∑ j ∈ s, c j ^ 2 / 2 * S := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcol j hj) (by positivity)
  calc |∑ i ∈ s, ∑ j ∈ s, c i * c j * r i j|
      ≤ ∑ i ∈ s, |∑ j ∈ s, c i * c j * r i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, |c i * c j * r i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (c i ^ 2 / 2 * |r i j| + c j ^ 2 / 2 * |r i j|) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h1 i j
    _ = (∑ i ∈ s, ∑ j ∈ s, c i ^ 2 / 2 * |r i j|) +
          ∑ i ∈ s, ∑ j ∈ s, c j ^ 2 / 2 * |r i j| := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (∑ i ∈ s, c i ^ 2 / 2 * S) + ∑ j ∈ s, c j ^ 2 / 2 * S := add_le_add hA hB
    _ = S * ∑ i ∈ s, c i ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The remainder of a kernel as a quadratic form.** If a kernel `m` and its expansion `p`
    differ entrywise by at most `ρ`, and the rows and the columns of `ρ` have sums at most
    `S`, the two quadratic forms differ by at most `S` times the sum of the squares of the
    coefficients: the classical normalisation, with no other factor of the number of
    sites. -/
theorem kernel_remainder_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (m p ρ : ι → ι → ℝ)
    {S : ℝ} (hρ : ∀ i ∈ s, ∀ j ∈ s, |m i j - p i j| ≤ ρ i j)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, ρ i j ≤ S) (hcol : ∀ j ∈ s, ∑ i ∈ s, ρ i j ≤ S) :
    |∑ i ∈ s, ∑ j ∈ s, c i * c j * m i j - ∑ i ∈ s, ∑ j ∈ s, c i * c j * p i j| ≤
      S * ∑ i ∈ s, c i ^ 2 := by
  have he : ∑ i ∈ s, ∑ j ∈ s, c i * c j * m i j - ∑ i ∈ s, ∑ j ∈ s, c i * c j * p i j =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * (m i j - p i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [he]
  refine schur_quadratic_bound s c (fun i j ↦ m i j - p i j)
    (fun i hi ↦ (Finset.sum_le_sum fun j hj ↦ hρ i hi j hj).trans (hrow i hi))
    (fun j hj ↦ (Finset.sum_le_sum fun i hi ↦ hρ i hi j hj).trans (hcol j hj))

end

end Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
