/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenBoxPlaquetteChessboard4D
import Aperanton.StripExpMoment
import Aperanton.CompactSimpleGaugeData4D

/-!
# Reflection-plane Gaussian domination, the three-cube Bianchi bound, `S³` IBP (`GD1`–`GD4`)

Pre-code stake: `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 95 (`3db1c15b9e`, `GD1`–`GD4`, 14 public declarations + `1 + 4` probes), staked before
any file of this module existed in `LEAN/`.

Coupling convention (`§62.51`, `§62.58`): `EvenBoxPlaquetteChessboard4D` uses
`charPlaq SU2Group su2FundRep g = Re Tr g ∈ [-2, 2]` with `β_III`, so `β_std = 2 * β_III`
and the plaquette deficit is identically
`X_p = β_III * (2 - Re Tr U_p) = β_std * (1 - ½ Re Tr U_p)`.

## What this file proves (`GD1`–`GD4`)

- `GD1` (`gaussProbMeasure`, `reflectionPlane_shift_partition_le`,
  `reflectionPlane_gaussian_domination_joint_mgf`,
  `reflectionPlane_vector_gaussian_domination_4D`):
  abstract Fröhlich–Simon–Spencer reflection-plane Gaussian domination on any probability
  space `(X, μ)` via the complex Gaussian characteristic function and Fubini (`Z(h) ≤ Z(0)`)
  and product centred Gaussian integration over shifts `h`.
- `GD2` (`bisectReflSite4D`, `su2QuatEmbed`, `su2_gaussian_domination_layer_mgf_4D`,
  `su2_plaquette_deficit_mean_le_two_4D`, `su2_layer_joint_peierls_tail_4D`,
  `su2_plaquette_moment_bound_4D`, `u1_and_sun_gaussian_domination_layer_mgf_4D`):
  crossing-link gauge fixing on the periodic box along any even side `N μ₀ = 2 * m` (`2 ≤ m`),
  the `SU(2)` layer moment generating function `(1 - θ_p)^{-2}` on gauge-invariant
  mirror-symmetric halves with fundamental crossing couplings `c_p ≥ 0` (`§62.59(2)` scope),
  `E[X_p] ≤ 2` on `ymExpect4D`, a joint layer tail bound with no volume factor, all-order
  moments, and the `Circle` (`r = 1`) and `SUNGroup n` (`r = n²`) forms.
- `GD3` (`su2_cube_bianchi_sqrt_deficit_le`, `su2_exp_plaquette_deficit_le_exp50_4D`,
  `su2_plaquette_largeField_exp50_4D`, `sun_exp_plaquette_deficit_le_exp25nsq_4D`):
  the six-face three-cube Bianchi product identity, the unitary Frobenius triangle inequality
  and removed-plaquette Gaussian domination, giving
  `E[exp (θ * (2 - Re Tr U_p))] ≤ exp 50` (and `exp (25 * n²)` for `SUNGroup n`) for
  all `β > 0` and `0 ≤ θ ≤ β`, with no factor of the coupling.
- `GD4` (`su2_link_staple_ibp_identity_4D`, `su2_plaquette_deficit_two_sided_window_4D`):
  the `SU(2)` right-translation Haar integration-by-parts identity for one link staple
  (`∀ ν, 2 ≤ N ν`) and the two-sided window `⟨ū⟩ / 4 ≤ E[X̄] ≤ 2` and
  `(2 * β_III) / (8 * β_III + 1) ≤ E[X̄] ≤ 2` for all `β_III > 0`.

## Attribution (`W = 0` on classical tools)

Fröhlich–Simon–Spencer Gaussian domination, the unitary Frobenius triangle inequality and
integration by parts on `S³` are classical; what is earned here is their statement and proof on
the kernel's own `ymExpect4D`.

## What this file does not prove (`Reading Log §§62.58(3), 62.59(2), 62.59(6)`)

- Theorem GD requires gauge-invariant mirror-symmetric halves and non-negative fundamental
  Wilson crossing couplings `c_p ≥ 0`: it does not apply to a blocked coarse kernel whose
  crossing interaction is not a fundamental Wilson difference of unit quaternions.
- It bounds fluctuations from above (the ultraviolet side), holds for abelian `U(1)`
  (`Circle`, exponent `1`) and in every dimension, and yields only a product law for a gauge
  field.
- Per `§62.59(6)`, it does not advance `5.1(i)` and does not prove `52.8(2)`.
- **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PlaquetteChessboard4D
open Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.SUNCompactSimpleLieGroup4D

namespace Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

noncomputable section

/-! ## Section 1 (`GD1`). Abstract Reflection-Plane Gaussian Domination Master Theorem -/

section GD1Master

/-- Normalized 1D centered Gaussian probability measure `√(a / π) exp (-a x²) dx` for `a > 0`,
    and the Dirac mass at `0` for `a ≤ 0` (handling zero-coupling factors without case splits). -/
def gaussProbMeasure (a : ℝ) : Measure ℝ :=
  if 0 < a then
    volume.withDensity (fun x : ℝ ↦
      ENNReal.ofReal (Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2)))
  else
    Measure.dirac 0

private lemma measurable_gaussDensity (a : ℝ) :
    Measurable (fun x : ℝ ↦
      ENNReal.ofReal (Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2))) :=
  ((Real.continuous_exp.comp
    (continuous_const.mul (continuous_pow 2))).const_mul _).measurable.ennreal_ofReal

private lemma sqrt_div_pi_mul_sqrt_pi_div {a : ℝ} (ha : 0 < a) :
    Real.sqrt (a / Real.pi) * Real.sqrt (Real.pi / a) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg ha.le Real.pi_pos.le)]
  have h1 : (a / Real.pi) * (Real.pi / a) = 1 := by
    field_simp [ha.ne', Real.pi_pos.ne']
  rw [h1, Real.sqrt_one]

instance instIsProbabilityMeasureGaussProb (a : ℝ) :
    IsProbabilityMeasure (gaussProbMeasure a) := by
  unfold gaussProbMeasure
  split_ifs with ha
  · refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun x : ℝ ↦
        Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq ha).const_mul _
    have hnn : 0 ≤ᵐ[volume] fun x : ℝ ↦
        Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2) :=
      Filter.Eventually.of_forall fun x ↦
        mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
      integral_gaussian a, sqrt_div_pi_mul_sqrt_pi_div ha, ENNReal.ofReal_one]
  · exact Measure.dirac.isProbabilityMeasure

private lemma integral_gaussProbMeasure_of_pos {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a : ℝ} (ha : 0 < a) (f : ℝ → V) :
    ∫ x : ℝ, f x ∂(gaussProbMeasure a) =
      ∫ x : ℝ, (Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2)) • f x := by
  unfold gaussProbMeasure
  simp only [ha, ↓reduceIte]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussDensity a)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change (ENNReal.ofReal (Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2))).toReal • f x =
    (Real.sqrt (a / Real.pi) * Real.exp (-a * x ^ 2)) • f x
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]

private lemma integral_gaussProbMeasure_of_nonpos {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {a : ℝ} (ha : a ≤ 0) (f : ℝ → V) :
    ∫ x : ℝ, f x ∂(gaussProbMeasure a) = f 0 := by
  unfold gaussProbMeasure
  have hnot : ¬ (0 < a) := not_lt.mpr ha
  simp only [hnot, ↓reduceIte]
  exact integral_dirac _ _

/-- Complex Gaussian characteristic function for all `c ≥ 0` (including `c = 0`):
    `∫ e^{i k u} d(gaussProbMeasure (1 / (4 c))) = exp (-c u²)`. -/
private lemma integral_cexp_gaussProb {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))
        ∂(gaussProbMeasure (1 / (4 * c))) =
      ((Real.exp (-c * u ^ 2) : ℝ) : ℂ) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · have h0 : (1 / (4 * (0 : ℝ))) ≤ 0 := by norm_num
    rw [integral_gaussProbMeasure_of_nonpos h0]
    simp
  · set a : ℝ := 1 / (4 * c)
    have ha : 0 < a := by positivity
    rw [integral_gaussProbMeasure_of_pos ha]
    have heq : (fun k : ℝ ↦
        (Real.sqrt (a / Real.pi) * Real.exp (-a * k ^ 2)) •
          Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))) =
        fun k : ℝ ↦
          ((Real.sqrt (a / Real.pi) : ℝ) : ℂ) *
            (Aperanton.StripMoment.gK a 0 (k : ℂ) *
              Complex.exp (-(Complex.I * ((-u : ℝ) : ℂ) * (k : ℂ)))) := by
      funext k
      rw [Complex.real_smul]
      unfold Aperanton.StripMoment.gK
      rw [Complex.ofReal_mul, mul_assoc]
      congr 1
      rw [Complex.ofReal_exp]
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring
    rw [heq, integral_const_mul, Aperanton.StripMoment.integral_gK_phase ha 0 (-u),
      integral_gaussian a, ← mul_assoc, ← Complex.ofReal_mul,
      sqrt_div_pi_mul_sqrt_pi_div ha, Complex.ofReal_one, one_mul]
    congr 1
    have harg : (0 : ℝ) * (-u) - (-u) ^ 2 / (4 * a) = -c * u ^ 2 := by
      simp only [a]
      field_simp [hcpos.ne']
      ring
    rw [harg]

/-- Real shifted Gaussian integral lower bound (exact equality when `c > 0` and `θ > 0`):
    integrating `exp (-c (d - h)²)` against the centered Gaussian in `h` yields at least
    `√(1 - θ) * exp (-c d²) * exp (θ c d²)`. -/
private lemma integral_exp_shift_gaussProb {c θ : ℝ} (hc : 0 ≤ c) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (d : ℝ) :
    Real.sqrt (1 - θ) * Real.exp (-c * d ^ 2) * Real.exp (θ * (c * d ^ 2)) ≤
      ∫ h : ℝ, Real.exp (-c * (d - h) ^ 2)
        ∂(gaussProbMeasure (if c = 0 ∨ θ = 0 then 0 else c * (1 - θ) / θ)) := by
  by_cases hcz : c = 0 ∨ θ = 0
  · simp only [hcz, ↓reduceIte]
    rw [integral_gaussProbMeasure_of_nonpos le_rfl]
    rcases hcz with rfl | rfl
    · have hsq : Real.sqrt (1 - θ) ≤ 1 := by
        have h := Real.sqrt_le_sqrt (show (1 - θ) ≤ 1 by linarith)
        rwa [Real.sqrt_one] at h
      have h1 : Real.sqrt (1 - θ) * Real.exp (-(0 : ℝ) * d ^ 2) *
          Real.exp (θ * ((0 : ℝ) * d ^ 2)) = Real.sqrt (1 - θ) := by
        rw [neg_zero, zero_mul, mul_zero, Real.exp_zero, mul_one, mul_one]
      have h2 : Real.exp (-(0 : ℝ) * (d - 0) ^ 2) = 1 := by
        rw [neg_zero, zero_mul, Real.exp_zero]
      rw [h1, h2]
      exact hsq
    · have h1 : Real.sqrt (1 - 0) * Real.exp (-c * d ^ 2) *
          Real.exp ((0 : ℝ) * (c * d ^ 2)) = Real.exp (-c * d ^ 2) := by
        rw [sub_zero, Real.sqrt_one, one_mul, zero_mul, Real.exp_zero, mul_one]
      rw [h1]
      exact le_of_eq (by rw [sub_zero])
  · have hcne : c ≠ 0 := fun h ↦ hcz (Or.inl h)
    have hθne : θ ≠ 0 := fun h ↦ hcz (Or.inr h)
    have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hcne)
    have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθne)
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    set a : ℝ := c * (1 - θ) / θ
    have ha : 0 < a := by positivity
    simp only [hcz, ↓reduceIte]
    rw [integral_gaussProbMeasure_of_pos ha]
    have hca_pos : 0 < c + a := by linarith
    have hexp : (fun h : ℝ ↦
        (Real.sqrt (a / Real.pi) * Real.exp (-a * h ^ 2)) •
          Real.exp (-c * (d - h) ^ 2)) =
        fun h : ℝ ↦
          (Real.sqrt (a / Real.pi) * Real.exp (-(c * a / (c + a)) * d ^ 2)) *
            Real.exp (-(c + a) * (h - c * d / (c + a)) ^ 2) := by
      funext h
      simp only [smul_eq_mul]
      rw [mul_assoc, mul_assoc]
      congr 1
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [hca_pos.ne']
      ring
    rw [hexp, integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun h : ℝ ↦ Real.exp (-(c + a) * h ^ 2)) (c * d / (c + a)),
      integral_gaussian (c + a)]
    have hsqrt_eq :
        Real.sqrt (a / Real.pi) * Real.sqrt (Real.pi / (c + a)) = Real.sqrt (1 - θ) := by
      rw [← Real.sqrt_mul (div_nonneg ha.le Real.pi_pos.le)]
      congr 1
      simp only [a]
      field_simp [hcpos.ne', hθpos.ne', Real.pi_pos.ne', hca_pos.ne']
      ring
    have hexp_eq :
        Real.exp (-(c * a / (c + a)) * d ^ 2) =
          Real.exp (-c * d ^ 2) * Real.exp (θ * (c * d ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      simp only [a]
      field_simp [hcpos.ne', hθpos.ne', hca_pos.ne']
      ring
    refine le_of_eq ?_
    calc Real.sqrt (1 - θ) * Real.exp (-c * d ^ 2) * Real.exp (θ * (c * d ^ 2))
        = Real.sqrt (1 - θ) * (Real.exp (-c * d ^ 2) * Real.exp (θ * (c * d ^ 2))) := by ring
      _ = Real.sqrt (a / Real.pi) * Real.sqrt (Real.pi / (c + a)) *
            Real.exp (-(c * a / (c + a)) * d ^ 2) := by rw [hsqrt_eq, hexp_eq]
      _ = Real.sqrt (a / Real.pi) * Real.exp (-(c * a / (c + a)) * d ^ 2) *
            Real.sqrt (Real.pi / (c + a)) := by ring

/-- **GD1a (`reflectionPlane_shift_partition_le`, `Reading Log §62.58 (1)` step (iv)):**
    For any probability space `(X, μ)`, finite index set `E`, non-negative couplings `c : E → ℝ`,
    bounded measurable real half-weight `F : X → ℝ`, measurable coordinates `a : E → X → ℝ`,
    and shift `h : E → ℝ`, the shifted mirror-symmetric partition integral satisfies
    `Z(h) ≤ Z(0)`. -/
theorem reflectionPlane_shift_partition_le {X E : Type*} [MeasurableSpace X] [Fintype E]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (F : X → ℝ) (hFm : Measurable F) {M : ℝ} (hFM : ∀ x, |F x| ≤ M)
    (a : E → X → ℝ) (ha : ∀ e, Measurable (a e))
    (h : E → ℝ) :
    ∫ xy : X × X,
        F xy.1 * F xy.2 *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2 - h e) ^ 2)
        ∂(μ.prod μ) ≤
      ∫ xy : X × X,
        F xy.1 * F xy.2 *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2)
        ∂(μ.prod μ) := by
  have hM0 : 0 ≤ M := by
    obtain ⟨x₀⟩ : Nonempty X := MeasureTheory.nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg (F x₀)).trans (hFM x₀)
  let ν : Measure (E → ℝ) := Measure.pi (fun e : E ↦ gaussProbMeasure (1 / (4 * c e)))
  have : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  let Φ : (E → ℝ) → ℂ := fun k ↦
    ∫ x : X, ((F x : ℝ) : ℂ) *
      Complex.exp (Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e x : ℝ) : ℂ)) ∂μ
  have hmeas_sum : ∀ h' : E → ℝ,
      Measurable (fun p : (X × X) × (E → ℝ) ↦
        ∑ e : E, ((p.2 e : ℝ) : ℂ) * ((a e p.1.1 - a e p.1.2 - h' e : ℝ) : ℂ)) := by
    intro h'
    refine Finset.measurable_sum Finset.univ fun e _ ↦ ?_
    have hm1 : Measurable (fun p : (X × X) × (E → ℝ) ↦ ((p.2 e : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply e).comp measurable_snd)
    have hm2 : Measurable (fun p : (X × X) × (E → ℝ) ↦
        ((a e p.1.1 - a e p.1.2 - h' e : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((((ha e).comp (measurable_fst.comp measurable_fst)).sub
          ((ha e).comp (measurable_snd.comp measurable_fst))).sub measurable_const)
    exact hm1.mul hm2
  have hrep : ∀ h' : E → ℝ,
      ∫ xy : X × X,
          F xy.1 * F xy.2 *
            Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2 - h' e) ^ 2)
          ∂(μ.prod μ) =
        ∫ k : E → ℝ,
          Real.cos (∑ e : E, k e * h' e) * Complex.normSq (Φ k) ∂ν := by
    intro h'
    let K : (X × X) × (E → ℝ) → ℂ := fun p ↦
      ((F p.1.1 * F p.1.2 : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ∑ e : E, ((p.2 e : ℝ) : ℂ) * ((a e p.1.1 - a e p.1.2 - h' e : ℝ) : ℂ))
    have hK_meas : AEStronglyMeasurable K ((μ.prod μ).prod ν) := by
      have hmF : Measurable (fun p : (X × X) × (E → ℝ) ↦ ((F p.1.1 * F p.1.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((hFm.comp (measurable_fst.comp measurable_fst)).mul
            (hFm.comp (measurable_snd.comp measurable_fst)))
      have hmE : Measurable (fun p : (X × X) × (E → ℝ) ↦
          Complex.exp (Complex.I *
            ∑ e : E, ((p.2 e : ℝ) : ℂ) * ((a e p.1.1 - a e p.1.2 - h' e : ℝ) : ℂ))) :=
        Complex.continuous_exp.measurable.comp (measurable_const.mul (hmeas_sum h'))
      exact (hmF.mul hmE).aestronglyMeasurable
    have hK_int : Integrable K ((μ.prod μ).prod ν) := by
      refine Integrable.of_bound hK_meas (M * M) (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [K, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have harg : Complex.I *
          ∑ e : E, ((p.2 e : ℝ) : ℂ) * ((a e p.1.1 - a e p.1.2 - h' e : ℝ) : ℂ) =
          ((∑ e : E, p.2 e * (a e p.1.1 - a e p.1.2 - h' e) : ℝ) : ℂ) * Complex.I := by
        push_cast; rw [mul_comm]
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul (hFM p.1.1) (hFM p.1.2) (abs_nonneg _) hM0
    have hinner_k : ∀ xy : X × X,
        ∫ k : E → ℝ, K (xy, k) ∂ν =
          ((F xy.1 * F xy.2 *
            Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2 - h' e) ^ 2) : ℝ) : ℂ) := by
      intro xy
      simp only [K]
      rw [integral_const_mul]
      have hprod_eq : (fun k : E → ℝ ↦
          Complex.exp (Complex.I *
            ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.1 - a e xy.2 - h' e : ℝ) : ℂ))) =
          fun k : E → ℝ ↦ ∏ e : E,
            Complex.exp (Complex.I * ((k e : ℝ) : ℂ) *
              ((a e xy.1 - a e xy.2 - h' e : ℝ) : ℂ)) := by
        funext k
        rw [Finset.mul_sum, Complex.exp_sum]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        rw [mul_assoc]
      rw [hprod_eq]
      have hpi : ∫ k : E → ℝ, ∏ e : E,
            Complex.exp (Complex.I * ((k e : ℝ) : ℂ) *
              ((a e xy.1 - a e xy.2 - h' e : ℝ) : ℂ)) ∂ν =
          ∏ e : E, ∫ u : ℝ, Complex.exp (Complex.I * ((u : ℝ) : ℂ) *
              ((a e xy.1 - a e xy.2 - h' e : ℝ) : ℂ))
            ∂(gaussProbMeasure (1 / (4 * c e))) :=
        MeasureTheory.integral_fintype_prod_eq_prod
          (μ := fun e : E ↦ gaussProbMeasure (1 / (4 * c e)))
          (fun (e : E) (u : ℝ) ↦ Complex.exp (Complex.I * ((u : ℝ) : ℂ) *
            ((a e xy.1 - a e xy.2 - h' e : ℝ) : ℂ)))
      rw [hpi]
      have hfactor : ∏ e : E,
          ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ) *
              ((a e xy.1 - a e xy.2 - h' e : ℝ) : ℂ))
            ∂(gaussProbMeasure (1 / (4 * c e))) =
          ((Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2 - h' e) ^ 2) : ℝ) : ℂ) := by
        calc ∏ e : E,
              ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ) *
                  ((a e xy.1 - a e xy.2 - h' e : ℝ) : ℂ))
                ∂(gaussProbMeasure (1 / (4 * c e)))
            = ∏ e : E, ((Real.exp (-c e * (a e xy.1 - a e xy.2 - h' e) ^ 2) : ℝ) : ℂ) :=
              Finset.prod_congr rfl fun e _ ↦ integral_cexp_gaussProb (hc e) _
          _ = ((∏ e : E, Real.exp (-c e * (a e xy.1 - a e xy.2 - h' e) ^ 2) : ℝ) : ℂ) := by
              rw [Complex.ofReal_prod]
          _ = ((Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2 - h' e) ^ 2) : ℝ) : ℂ) := by
              rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
              congr 2
              refine Finset.sum_congr rfl fun e _ ↦ by ring
      rw [hfactor, ← Complex.ofReal_mul]
    have hinner_xy : ∀ k : E → ℝ,
        ∫ xy : X × X, K (xy, k) ∂(μ.prod μ) =
          Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ))) *
            ((Complex.normSq (Φ k) : ℝ) : ℂ) := by
      intro k
      let g : X → ℂ := fun x ↦
        ((F x : ℝ) : ℂ) *
          Complex.exp (Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e x : ℝ) : ℂ))
      have hsplit : (fun xy : X × X ↦ K (xy, k)) =
          fun xy : X × X ↦
            Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ))) *
              (g xy.1 * (starRingEnd ℂ) (g xy.2)) := by
        funext xy
        simp only [K, g, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
        have hconj_sum : (starRingEnd ℂ) (∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.2 : ℝ) : ℂ)) =
            ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.2 : ℝ) : ℂ) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun e _ ↦ by
            rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
        rw [hconj_sum, Complex.ofReal_mul]
        calc ((F xy.1 : ℝ) : ℂ) * ((F xy.2 : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.1 - a e xy.2 - h' e : ℝ) : ℂ))
            = ((F xy.1 : ℝ) : ℂ) * ((F xy.2 : ℝ) : ℂ) *
              (Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ))) *
                Complex.exp (Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.1 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.2 : ℝ) : ℂ))) := by
              congr 1
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1
              push_cast
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ ↦ by ring
          _ = Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ))) *
              (((F xy.1 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.1 : ℝ) : ℂ)) *
                (((F xy.2 : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.2 : ℝ) : ℂ)))) := by ring
      rw [hsplit, integral_const_mul]
      congr 1
      have hg_int : Integrable (fun xy : X × X ↦ g xy.1 * (starRingEnd ℂ) (g xy.2))
          (μ.prod μ) := by
        have hgm : Measurable g :=
          (Complex.continuous_ofReal.measurable.comp hFm).mul
            (Complex.continuous_exp.measurable.comp (measurable_const.mul
              (Finset.measurable_sum Finset.univ fun e _ ↦
                measurable_const.mul (Complex.continuous_ofReal.measurable.comp (ha e)))))
        refine Integrable.of_bound
          ((hgm.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp
            (hgm.comp measurable_snd))).aestronglyMeasurable (M * M)
          (Filter.Eventually.of_forall fun xy ↦ ?_)
        have hgn : ∀ x : X, ‖g x‖ ≤ M := by
          intro x
          simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have harg : Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e x : ℝ) : ℂ) =
              ((∑ e : E, k e * a e x : ℝ) : ℂ) * Complex.I := by
            push_cast; rw [mul_comm]
          rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hFM x
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hgn xy.1) (hgn xy.2) (norm_nonneg _) hM0
      rw [MeasureTheory.integral_prod _ hg_int]
      simp_rw [integral_const_mul]
      rw [integral_mul_const, integral_conj]
      change Φ k * (starRingEnd ℂ) (Φ k) = ((Complex.normSq (Φ k) : ℝ) : ℂ)
      exact Complex.mul_conj (Φ k)
    have hswap : ∫ xy : X × X, (∫ k : E → ℝ, K (xy, k) ∂ν) ∂(μ.prod μ) =
        ∫ k : E → ℝ, (∫ xy : X × X, K (xy, k) ∂(μ.prod μ)) ∂ν :=
      MeasureTheory.integral_integral_swap hK_int
    have hcomplex :
        ((∫ xy : X × X,
            F xy.1 * F xy.2 *
              Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2 - h' e) ^ 2)
            ∂(μ.prod μ) : ℝ) : ℂ) =
          ∫ k : E → ℝ,
            Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ))) *
              ((Complex.normSq (Φ k) : ℝ) : ℂ) ∂ν := by
      rw [← integral_complex_ofReal]
      calc ∫ xy : X × X,
              ((F xy.1 * F xy.2 *
                Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2 - h' e) ^ 2) : ℝ) : ℂ)
              ∂(μ.prod μ)
          = ∫ xy : X × X, (∫ k : E → ℝ, K (xy, k) ∂ν) ∂(μ.prod μ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ (hinner_k xy).symm)
        _ = ∫ k : E → ℝ, (∫ xy : X × X, K (xy, k) ∂(μ.prod μ)) ∂ν := hswap
        _ = ∫ k : E → ℝ,
              Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ))) *
                ((Complex.normSq (Φ k) : ℝ) : ℂ) ∂ν :=
            integral_congr_ae (Filter.Eventually.of_forall fun k ↦ hinner_xy k)
    have hint_rhs : Integrable (fun k : E → ℝ ↦
        Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ))) *
          ((Complex.normSq (Φ k) : ℝ) : ℂ)) ν := by
      have h1 := hK_int.integral_prod_right
      exact h1.congr (Filter.Eventually.of_forall fun k ↦ hinner_xy k)
    have hre := congrArg Complex.re hcomplex
    rw [Complex.ofReal_re] at hre
    have hcomm : ∫ k : E → ℝ,
          (Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ))) *
            ((Complex.normSq (Φ k) : ℝ) : ℂ)).re ∂ν =
        (∫ k : E → ℝ,
          Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ))) *
            ((Complex.normSq (Φ k) : ℝ) : ℂ) ∂ν).re :=
      Complex.reCLM.integral_comp_comm hint_rhs
    rw [hre, ← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change (Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ))) *
      ((Complex.normSq (Φ k) : ℝ) : ℂ)).re = _
    rw [Complex.re_mul_ofReal]
    have hexp_re :
        (Complex.exp (-(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ)))).re =
          Real.cos (∑ e : E, k e * h' e) := by
      have harg : -(Complex.I * ((∑ e : E, k e * h' e : ℝ) : ℂ)) =
          ((-(∑ e : E, k e * h' e) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [hexp_re]
  rw [hrep h]
  have hzero : ∫ xy : X × X,
        F xy.1 * F xy.2 *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2)
        ∂(μ.prod μ) =
      ∫ k : E → ℝ, Complex.normSq (Φ k) ∂ν := by
    have hz := hrep (fun _ ↦ 0)
    simp only [sub_zero, mul_zero, Finset.sum_const_zero, Real.cos_zero, one_mul] at hz
    exact hz
  rw [hzero]
  have hnorm_Φ : ∀ k : E → ℝ, Complex.normSq (Φ k) ≤ M * M := by
    intro k
    have hΦ_le : ‖Φ k‖ ≤ M := by
      calc ‖Φ k‖
          ≤ ∫ x : X, ‖((F x : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ∑ e : E, ((k e : ℝ) : ℂ) * ((a e x : ℝ) : ℂ))‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : X, M ∂μ := by
            have hbound : ∀ x : X,
                ‖((F x : ℝ) : ℂ) *
                  Complex.exp (Complex.I *
                    ∑ e : E, ((k e : ℝ) : ℂ) * ((a e x : ℝ) : ℂ))‖ ≤ M := fun x ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have harg : Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e x : ℝ) : ℂ) =
                  ((∑ e : E, k e * a e x : ℝ) : ℂ) * Complex.I := by
                push_cast; rw [mul_comm]
              rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hFM x
            refine integral_mono ?_ (integrable_const M) hbound
            have hgm : Measurable (fun x : X ↦ ((F x : ℝ) : ℂ) *
                Complex.exp (Complex.I *
                  ∑ e : E, ((k e : ℝ) : ℂ) * ((a e x : ℝ) : ℂ))) :=
              (Complex.continuous_ofReal.measurable.comp hFm).mul
                (Complex.continuous_exp.measurable.comp (measurable_const.mul
                  (Finset.measurable_sum Finset.univ fun e _ ↦
                    measurable_const.mul (Complex.continuous_ofReal.measurable.comp (ha e)))))
            exact Integrable.of_bound hgm.norm.aestronglyMeasurable M
              (Filter.Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                exact hbound x)
        _ = M := by rw [integral_const, probReal_univ, one_smul]
    rw [Complex.normSq_eq_norm_sq, sq]
    exact mul_le_mul hΦ_le hΦ_le (norm_nonneg _) hM0
  have hΦ_meas : AEStronglyMeasurable (fun k : E → ℝ ↦ Complex.normSq (Φ k)) ν := by
    have hK0_meas : AEStronglyMeasurable
        (fun p : (X × X) × (E → ℝ) ↦
          ((F p.1.1 * F p.1.2 : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ∑ e : E, ((p.2 e : ℝ) : ℂ) * ((a e p.1.1 - a e p.1.2 - 0 : ℝ) : ℂ)))
        ((μ.prod μ).prod ν) := by
      have hmF : Measurable (fun p : (X × X) × (E → ℝ) ↦ ((F p.1.1 * F p.1.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((hFm.comp (measurable_fst.comp measurable_fst)).mul
            (hFm.comp (measurable_snd.comp measurable_fst)))
      have hmE : Measurable (fun p : (X × X) × (E → ℝ) ↦
          Complex.exp (Complex.I *
            ∑ e : E, ((p.2 e : ℝ) : ℂ) * ((a e p.1.1 - a e p.1.2 - 0 : ℝ) : ℂ))) :=
        Complex.continuous_exp.measurable.comp (measurable_const.mul (hmeas_sum (fun _ ↦ 0)))
      exact (hmF.mul hmE).aestronglyMeasurable
    have hK0_int : Integrable
        (fun p : (X × X) × (E → ℝ) ↦
          ((F p.1.1 * F p.1.2 : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ∑ e : E, ((p.2 e : ℝ) : ℂ) * ((a e p.1.1 - a e p.1.2 - 0 : ℝ) : ℂ)))
        ((μ.prod μ).prod ν) := by
      refine Integrable.of_bound hK0_meas (M * M) (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have harg : Complex.I *
          ∑ e : E, ((p.2 e : ℝ) : ℂ) * ((a e p.1.1 - a e p.1.2 - 0 : ℝ) : ℂ) =
          ((∑ e : E, p.2 e * (a e p.1.1 - a e p.1.2 - 0) : ℝ) : ℂ) * Complex.I := by
        push_cast; rw [mul_comm]
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul (hFM p.1.1) (hFM p.1.2) (abs_nonneg _) hM0
    have hre_int := Complex.reCLM.integrable_comp hK0_int.integral_prod_right
    have heq_ns : ∀ k : E → ℝ,
        Complex.re (∫ xy : X × X,
          ((F xy.1 * F xy.2 : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.1 - a e xy.2 - 0 : ℝ) : ℂ)) ∂(μ.prod μ)) =
          Complex.normSq (Φ k) := by
      intro k
      let g : X → ℂ := fun x ↦
        ((F x : ℝ) : ℂ) *
          Complex.exp (Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e x : ℝ) : ℂ))
      have hsplit : (fun xy : X × X ↦
          ((F xy.1 * F xy.2 : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.1 - a e xy.2 - 0 : ℝ) : ℂ))) =
          fun xy : X × X ↦ g xy.1 * (starRingEnd ℂ) (g xy.2) := by
        funext xy
        simp only [g, sub_zero, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
        have hcs : (starRingEnd ℂ) (∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.2 : ℝ) : ℂ)) =
            ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.2 : ℝ) : ℂ) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun e _ ↦ by
            rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
        rw [hcs, Complex.ofReal_mul]
        calc ((F xy.1 : ℝ) : ℂ) * ((F xy.2 : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.1 - a e xy.2 : ℝ) : ℂ))
            = ((F xy.1 : ℝ) : ℂ) * ((F xy.2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.1 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e xy.2 : ℝ) : ℂ))) := by
              congr 1
              rw [← Complex.exp_add]
              congr 1
              push_cast
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ ↦ by ring
          _ = _ := by ring
      rw [hsplit]
      have hg_int : Integrable (fun xy : X × X ↦ g xy.1 * (starRingEnd ℂ) (g xy.2))
          (μ.prod μ) := by
        have hgm : Measurable g :=
          (Complex.continuous_ofReal.measurable.comp hFm).mul
            (Complex.continuous_exp.measurable.comp (measurable_const.mul
              (Finset.measurable_sum Finset.univ fun e _ ↦
                measurable_const.mul (Complex.continuous_ofReal.measurable.comp (ha e)))))
        refine Integrable.of_bound
          ((hgm.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp
            (hgm.comp measurable_snd))).aestronglyMeasurable (M * M)
          (Filter.Eventually.of_forall fun xy ↦ ?_)
        have hgn : ∀ x : X, ‖g x‖ ≤ M := fun x ↦ by
          simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have harg : Complex.I * ∑ e : E, ((k e : ℝ) : ℂ) * ((a e x : ℝ) : ℂ) =
              ((∑ e : E, k e * a e x : ℝ) : ℂ) * Complex.I := by
            push_cast; rw [mul_comm]
          rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hFM x
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hgn xy.1) (hgn xy.2) (norm_nonneg _) hM0
      rw [MeasureTheory.integral_prod _ hg_int]
      simp_rw [integral_const_mul]
      rw [integral_mul_const, integral_conj]
      change Complex.re (Φ k * (starRingEnd ℂ) (Φ k)) = _
      rw [Complex.mul_conj, Complex.ofReal_re]
    exact (hre_int.congr (Filter.Eventually.of_forall heq_ns)).aestronglyMeasurable
  have hint_ns : Integrable (fun k : E → ℝ ↦ Complex.normSq (Φ k)) ν :=
    Integrable.of_bound hΦ_meas (M * M) (Filter.Eventually.of_forall fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]
      exact hnorm_Φ k)
  have hint_cos : Integrable (fun k : E → ℝ ↦
      Real.cos (∑ e : E, k e * h e) * Complex.normSq (Φ k)) ν := by
    have hcm : Measurable (fun k : E → ℝ ↦ Real.cos (∑ e : E, k e * h e)) :=
      Real.continuous_cos.measurable.comp
        (Finset.measurable_sum Finset.univ fun e _ ↦ (measurable_pi_apply e).mul measurable_const)
    exact Integrable.of_bound (hcm.aestronglyMeasurable.mul hΦ_meas) (M * M)
      (Filter.Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
        calc |Real.cos (∑ e : E, k e * h e)| * Complex.normSq (Φ k)
            ≤ 1 * (M * M) :=
              mul_le_mul (Real.abs_cos_le_one _) (hnorm_Φ k) (Complex.normSq_nonneg _) zero_le_one
          _ = M * M := one_mul _)
  refine integral_mono hint_cos hint_ns fun k ↦ ?_
  calc Real.cos (∑ e : E, k e * h e) * Complex.normSq (Φ k)
      ≤ 1 * Complex.normSq (Φ k) :=
        mul_le_mul_of_nonneg_right (Real.cos_le_one _) (Complex.normSq_nonneg _)
    _ = Complex.normSq (Φ k) := one_mul _

/-- **GD1b (`reflectionPlane_gaussian_domination_joint_mgf`, `Reading Log §62.58 (1)` steps
    (v)–(vi)):**
    Integrating `Z(h) ≤ Z(0)` against product centered Gaussians in `h` yields the joint
    exponential moment generating bound
    `E[exp (∑ e, θ e * c e * (a e x - a e y)²)] ≤ (∏ e, √(1 - θ e))⁻¹`
    for every `0 ≤ θ e < 1` and `c e ≥ 0`. -/
theorem reflectionPlane_gaussian_domination_joint_mgf {X E : Type*} [MeasurableSpace X] [Fintype E]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (F : X → ℝ) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {M : ℝ} (hFM : ∀ x, |F x| ≤ M)
    (a : E → X → ℝ) (ha : ∀ e, Measurable (a e))
    (hZ0 : 0 < ∫ xy : X × X,
      F xy.1 * F xy.2 * Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) ∂(μ.prod μ))
    (θ : E → ℝ) (hθ0 : ∀ e, 0 ≤ θ e) (hθ1 : ∀ e, θ e < 1) :
    (∫ xy : X × X,
        F xy.1 * F xy.2 *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
          Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))
        ∂(μ.prod μ)) /
      (∫ xy : X × X,
        F xy.1 * F xy.2 * Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) ∂(μ.prod μ)) ≤
      (∏ e : E, Real.sqrt (1 - θ e))⁻¹ := by
  have hM0 : 0 ≤ M := by
    obtain ⟨x₀⟩ : Nonempty X := MeasureTheory.nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg (F x₀)).trans (hFM x₀)
  let ρ : Measure (E → ℝ) :=
    Measure.pi (fun e : E ↦
      gaussProbMeasure (if c e = 0 ∨ θ e = 0 then 0 else c e * (1 - θ e) / θ e))
  have : IsProbabilityMeasure ρ := Measure.pi.instIsProbabilityMeasure _
  let Z : (E → ℝ) → ℝ := fun h ↦
    ∫ xy : X × X,
      F xy.1 * F xy.2 *
        Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2 - h e) ^ 2) ∂(μ.prod μ)
  let G : (X × X) × (E → ℝ) → ℝ := fun p ↦
    F p.1.1 * F p.1.2 *
      Real.exp (-∑ e : E, c e * (a e p.1.1 - a e p.1.2 - p.2 e) ^ 2)
  have hG_int : Integrable G ((μ.prod μ).prod ρ) := by
    have hGm : Measurable G := by
      have hm1 : Measurable (fun p : (X × X) × (E → ℝ) ↦ F p.1.1 * F p.1.2) :=
        (hFm.comp (measurable_fst.comp measurable_fst)).mul
          (hFm.comp (measurable_snd.comp measurable_fst))
      have hm2 : Measurable (fun p : (X × X) × (E → ℝ) ↦
          Real.exp (-∑ e : E, c e * (a e p.1.1 - a e p.1.2 - p.2 e) ^ 2)) :=
        Real.continuous_exp.measurable.comp
          (Measurable.neg (Finset.measurable_sum Finset.univ fun e _ ↦
            measurable_const.mul
              (((((ha e).comp (measurable_fst.comp measurable_fst)).sub
                ((ha e).comp (measurable_snd.comp measurable_fst))).sub
                ((measurable_pi_apply e).comp measurable_snd)).pow_const 2)))
      exact hm1.mul hm2
    refine Integrable.of_bound hGm.aestronglyMeasurable (M * M)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hsum_nn : 0 ≤ ∑ e : E, c e * (a e p.1.1 - a e p.1.2 - p.2 e) ^ 2 :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg (hc e) (sq_nonneg _)
    have hexp_le : Real.exp (-∑ e : E, c e * (a e p.1.1 - a e p.1.2 - p.2 e) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum_nn)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hF0 _) (hF0 _))
      (Real.exp_pos _).le)]
    calc F p.1.1 * F p.1.2 * Real.exp (-∑ e : E, c e * (a e p.1.1 - a e p.1.2 - p.2 e) ^ 2)
        ≤ F p.1.1 * F p.1.2 * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (hF0 _) (hF0 _))
      _ = F p.1.1 * F p.1.2 := mul_one _
      _ ≤ M * M := by
          have h1 : F p.1.1 ≤ M := (le_abs_self _).trans (hFM p.1.1)
          have h2 : F p.1.2 ≤ M := (le_abs_self _).trans (hFM p.1.2)
          exact mul_le_mul h1 h2 (hF0 _) hM0
  have hZ_int : Integrable Z ρ := hG_int.integral_prod_right
  have hint_Z_le : ∫ h : E → ℝ, Z h ∂ρ ≤ Z 0 := by
    calc ∫ h : E → ℝ, Z h ∂ρ
        ≤ ∫ _ : E → ℝ, Z 0 ∂ρ :=
          integral_mono hZ_int (integrable_const (Z 0)) fun h ↦ by
            have hstep := reflectionPlane_shift_partition_le μ c hc F hFm hFM a ha h
            simpa only [Z, Pi.zero_apply, sub_zero] using hstep
      _ = Z 0 := by rw [integral_const, probReal_univ, one_smul]
  have hswap : ∫ xy : X × X, (∫ h : E → ℝ, G (xy, h) ∂ρ) ∂(μ.prod μ) =
      ∫ h : E → ℝ, Z h ∂ρ :=
    MeasureTheory.integral_integral_swap hG_int
  have hpt_le : ∀ xy : X × X,
      (∏ e : E, Real.sqrt (1 - θ e)) *
        (F xy.1 * F xy.2 *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
          Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))) ≤
      ∫ h : E → ℝ, G (xy, h) ∂ρ := by
    intro xy
    have hinner : ∫ h : E → ℝ, G (xy, h) ∂ρ =
        F xy.1 * F xy.2 *
          ∏ e : E, ∫ u : ℝ, Real.exp (-c e * (a e xy.1 - a e xy.2 - u) ^ 2)
            ∂(gaussProbMeasure (if c e = 0 ∨ θ e = 0 then 0 else c e * (1 - θ e) / θ e)) := by
      simp only [G]
      rw [integral_const_mul]
      congr 1
      have hprod_eq : (fun h : E → ℝ ↦
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2 - h e) ^ 2)) =
          fun h : E → ℝ ↦ ∏ e : E,
            Real.exp (-c e * (a e xy.1 - a e xy.2 - h e) ^ 2) := by
        funext h
        rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun e _ ↦ by ring
      rw [hprod_eq]
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (fun e u ↦ Real.exp (-c e * (a e xy.1 - a e xy.2 - u) ^ 2))
    rw [hinner]
    have hprod_le :
        (∏ e : E, Real.sqrt (1 - θ e)) *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
          Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2)) ≤
        ∏ e : E, ∫ u : ℝ, Real.exp (-c e * (a e xy.1 - a e xy.2 - u) ^ 2)
          ∂(gaussProbMeasure (if c e = 0 ∨ θ e = 0 then 0 else c e * (1 - θ e) / θ e)) := by
      have hcomb :
          (∏ e : E, Real.sqrt (1 - θ e)) *
            Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
            Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2)) =
          ∏ e : E,
            (Real.sqrt (1 - θ e) * Real.exp (-c e * (a e xy.1 - a e xy.2) ^ 2) *
              Real.exp (θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))) := by
        have hneg : ∑ e : E, -c e * (a e xy.1 - a e xy.2) ^ 2 =
            -∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2 := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum,
          hneg]
      rw [hcomb]
      refine Finset.prod_le_prod₀ (fun e _ ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le)
        fun e _ ↦ integral_exp_shift_gaussProb (hc e) (hθ0 e) (hθ1 e) (a e xy.1 - a e xy.2)
    have hmul := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (hF0 xy.1) (hF0 xy.2))
    linarith
  have hprod_sqrt_pos : 0 < ∏ e : E, Real.sqrt (1 - θ e) :=
    Finset.prod_pos fun e _ ↦ Real.sqrt_pos.mpr (sub_pos.mpr (hθ1 e))
  have hlhs_int : Integrable (fun xy : X × X ↦
      F xy.1 * F xy.2 *
        Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
        Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))) (μ.prod μ) := by
    have hm_lhs : Measurable (fun xy : X × X ↦
        F xy.1 * F xy.2 *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
          Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))) :=
      (((hFm.comp measurable_fst).mul (hFm.comp measurable_snd)).mul
        (Real.continuous_exp.measurable.comp
          (Measurable.neg (Finset.measurable_sum Finset.univ fun e _ ↦
            measurable_const.mul
              ((((ha e).comp measurable_fst).sub
                ((ha e).comp measurable_snd)).pow_const 2))))).mul
        (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ fun e _ ↦
            measurable_const.mul (measurable_const.mul
              ((((ha e).comp measurable_fst).sub
                ((ha e).comp measurable_snd)).pow_const 2))))
    refine Integrable.of_bound hm_lhs.aestronglyMeasurable (M * M)
      (Filter.Eventually.of_forall fun xy ↦ ?_)
    have hnn : 0 ≤ F xy.1 * F xy.2 *
        Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
        Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hF0 _) (hF0 _)) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hcomb_exp :
        Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
          Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2)) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have hdiff : -∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2 +
          ∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2) =
          -∑ e : E, (1 - θ e) * (c e * (a e xy.1 - a e xy.2) ^ 2) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ by ring
      rw [hdiff]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (sub_nonneg.mpr (hθ1 e).le) (mul_nonneg (hc e) (sq_nonneg _)))
    calc F xy.1 * F xy.2 *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
          Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))
        = F xy.1 * F xy.2 *
          (Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
            Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))) := by ring
      _ ≤ F xy.1 * F xy.2 * 1 :=
          mul_le_mul_of_nonneg_left hcomb_exp (mul_nonneg (hF0 _) (hF0 _))
      _ = F xy.1 * F xy.2 := mul_one _
      _ ≤ M * M := mul_le_mul ((le_abs_self _).trans (hFM _))
          ((le_abs_self _).trans (hFM _)) (hF0 _) hM0
  have hmain : (∏ e : E, Real.sqrt (1 - θ e)) *
      (∫ xy : X × X,
        F xy.1 * F xy.2 *
          Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
          Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))
        ∂(μ.prod μ)) ≤ Z 0 := by
    calc (∏ e : E, Real.sqrt (1 - θ e)) *
          (∫ xy : X × X,
            F xy.1 * F xy.2 *
              Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
              Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2))
            ∂(μ.prod μ))
        = ∫ xy : X × X,
            (∏ e : E, Real.sqrt (1 - θ e)) *
              (F xy.1 * F xy.2 *
                Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) *
                Real.exp (∑ e : E, θ e * (c e * (a e xy.1 - a e xy.2) ^ 2)))
            ∂(μ.prod μ) := (integral_const_mul _ _).symm
      _ ≤ ∫ xy : X × X, (∫ h : E → ℝ, G (xy, h) ∂ρ) ∂(μ.prod μ) :=
          integral_mono (hlhs_int.const_mul _) hG_int.integral_prod_left hpt_le
      _ = ∫ h : E → ℝ, Z h ∂ρ := hswap
      _ ≤ Z 0 := hint_Z_le
  have hZ0_eq : Z 0 = ∫ xy : X × X,
      F xy.1 * F xy.2 * Real.exp (-∑ e : E, c e * (a e xy.1 - a e xy.2) ^ 2) ∂(μ.prod μ) := by
    simp only [Z, Pi.zero_apply, sub_zero]
  rw [hZ0_eq] at hmain
  rw [div_le_iff₀ hZ0]
  have hdiv := (le_div_iff₀' hprod_sqrt_pos).mpr hmain
  rwa [div_eq_inv_mul] at hdiv

/-- **GD1c (`reflectionPlane_vector_gaussian_domination_4D`):**
    Vector-valued specialization of `reflectionPlane_gaussian_domination_joint_mgf` to
    `2 * r`-component coordinates `a : J → X → (Fin (2 * r) → ℝ)`, eliminating fractional
    powers cleanly: `r = 1` gives `(1 - θ_j)⁻¹` (`U(1)`), `r = 2` gives `((1 - θ_j)²)⁻¹`
    (`SU(2)` quaternions), and `r = n²` gives `((1 - θ_j)^{n²})⁻¹` (`SU(n)`). -/
theorem reflectionPlane_vector_gaussian_domination_4D {X J : Type*} [MeasurableSpace X]
    [Fintype J] (r : ℕ) (μ : Measure X) [IsProbabilityMeasure μ]
    (c : J → ℝ) (hc : ∀ j, 0 ≤ c j)
    (F : X → ℝ) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {M : ℝ} (hFM : ∀ x, |F x| ≤ M)
    (a : J → X → Fin (2 * r) → ℝ) (ha : ∀ j k, Measurable (fun x ↦ a j x k))
    (hZ0 : 0 < ∫ xy : X × X,
      F xy.1 * F xy.2 *
        Real.exp (-∑ j : J, c j * ∑ k : Fin (2 * r), (a j xy.1 k - a j xy.2 k) ^ 2)
      ∂(μ.prod μ))
    (θ : J → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j < 1) :
    (∫ xy : X × X,
        F xy.1 * F xy.2 *
          Real.exp (-∑ j : J, c j * ∑ k : Fin (2 * r), (a j xy.1 k - a j xy.2 k) ^ 2) *
          Real.exp (∑ j : J, θ j * (c j * ∑ k : Fin (2 * r), (a j xy.1 k - a j xy.2 k) ^ 2))
        ∂(μ.prod μ)) /
      (∫ xy : X × X,
        F xy.1 * F xy.2 *
          Real.exp (-∑ j : J, c j * ∑ k : Fin (2 * r), (a j xy.1 k - a j xy.2 k) ^ 2)
        ∂(μ.prod μ)) ≤
      ∏ j : J, ((1 - θ j) ^ r)⁻¹ := by
  have hsum1 : ∀ xy : X × X,
      ∑ e : J × Fin (2 * r), c e.1 * (a e.1 xy.1 e.2 - a e.1 xy.2 e.2) ^ 2 =
        ∑ j : J, c j * ∑ k : Fin (2 * r), (a j xy.1 k - a j xy.2 k) ^ 2 := fun xy ↦ by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum]
  have hsum2 : ∀ xy : X × X,
      ∑ e : J × Fin (2 * r), θ e.1 * (c e.1 * (a e.1 xy.1 e.2 - a e.1 xy.2 e.2) ^ 2) =
        ∑ j : J, θ j * (c j * ∑ k : Fin (2 * r), (a j xy.1 k - a j xy.2 k) ^ 2) := fun xy ↦ by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
  have hbase := reflectionPlane_gaussian_domination_joint_mgf (E := J × Fin (2 * r))
    μ (fun e ↦ c e.1) (fun e ↦ hc e.1) F hFm hF0 hFM
    (fun e x ↦ a e.1 x e.2) (fun e ↦ ha e.1 e.2)
    (by simp_rw [hsum1]; exact hZ0)
    (fun e ↦ θ e.1) (fun e ↦ hθ0 e.1) (fun e ↦ hθ1 e.1)
  simp_rw [hsum1, hsum2] at hbase
  have hprod_eq :
      (∏ e : J × Fin (2 * r), Real.sqrt (1 - θ e.1))⁻¹ =
        ∏ j : J, ((1 - θ j) ^ r)⁻¹ := by
    rw [Fintype.prod_prod_type, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    have hconst : ∏ _y : Fin (2 * r), Real.sqrt (1 - θ j) = (1 - θ j) ^ r := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul,
        Real.sq_sqrt (sub_nonneg.mpr (hθ1 j).le)]
    exact hconst
  rwa [hprod_eq] at hbase

end GD1Master

/-! ## Section 2 (`GD2`). 4D Periodic Crossing-Link Gauge Fixing & Layer Gaussian Domination -/

section GD2Periodic4D

/-- Link-bisecting reflection along axis `μ₀`: sends `t ↦ -t - 1` (`2m - 1 - t` in `{0, …, 2m -
    1}`),
    swapping the two halves `{t < m}` and `{m ≤ t}` and bisecting the links at `m - 1 ↔ m` (`Π`)
    and `2m - 1 ↔ 0` (`Π'`). -/
def bisectReflSite4D {N : Fin 4 → ℕ} (μ₀ : Fin 4) (x : Site4D N) : Site4D N :=
  fun μ ↦ if μ = μ₀ then -(x μ) - 1 else x μ

private lemma bisectReflSite4D_invol {N : Fin 4 → ℕ} (μ₀ : Fin 4) (x : Site4D N) :
    bisectReflSite4D μ₀ (bisectReflSite4D μ₀ x) = x := by
  funext μ
  unfold bisectReflSite4D
  by_cases h : μ = μ₀
  · subst h
    simp only [↓reduceIte]
    ring
  · simp only [h, ↓reduceIte]

private lemma zmod_neg_sub_one_val {n : ℕ} [NeZero n] (t : ZMod n) :
    (-t - 1).val = n - 1 - t.val := by
  have hlt : t.val < n := ZMod.val_lt t
  have hlt' : n - 1 - t.val < n := by omega
  have hcast : ((n - 1 - t.val : ℕ) : ZMod n) = -t - 1 := by
    have hsum : (n - 1 - t.val) + t.val + 1 = n := by omega
    have h1 : (((n - 1 - t.val) + t.val + 1 : ℕ) : ZMod n) = 0 := by
      rw [hsum, ZMod.natCast_self]
    push_cast at h1
    rw [ZMod.natCast_zmod_val] at h1
    linear_combination h1
  rw [← hcast, ZMod.val_natCast_of_lt hlt']

private lemma bisectReflSite4D_apply_eq {N : Fin 4 → ℕ} (μ₀ : Fin 4) (x : Site4D N) :
    bisectReflSite4D μ₀ x μ₀ = -(x μ₀) - 1 := by
  simp [bisectReflSite4D]

private lemma bisectReflSite4D_apply_ne {N : Fin 4 → ℕ} {μ₀ μ : Fin 4} (h : μ ≠ μ₀)
    (x : Site4D N) : bisectReflSite4D μ₀ x μ = x μ := by
  simp [bisectReflSite4D, h]

private lemma bisectReflSite4D_shift_ne {N : Fin 4 → ℕ} {μ₀ ν : Fin 4} (h : ν ≠ μ₀)
    (x : Site4D N) :
    bisectReflSite4D μ₀ (shiftSite4D x ν) = shiftSite4D (bisectReflSite4D μ₀ x) ν := by
  funext μ
  unfold bisectReflSite4D shiftSite4D
  by_cases hμν : μ = ν
  · subst hμν
    simp only [Function.update_self, h, ↓reduceIte]
  · simp only [Function.update_of_ne hμν]

private lemma shift_bisectReflSite4D_shift_eq {N : Fin 4 → ℕ} (μ₀ : Fin 4) (x : Site4D N) :
    shiftSite4D (bisectReflSite4D μ₀ (shiftSite4D x μ₀)) μ₀ = bisectReflSite4D μ₀ x := by
  funext μ
  unfold bisectReflSite4D shiftSite4D
  by_cases hμ : μ = μ₀
  · subst hμ
    simp only [Function.update_self, ↓reduceIte]
    ring
  · simp only [Function.update_of_ne hμ, hμ, ↓reduceIte]

/-- Links crossing hyperplane `Π` (`t = m - 1`) or `Π'` (`t = 2m - 1`) along axis `μ₀`. -/
private def isCrossLink4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ)
    (e : Link4D N) : Prop :=
  e.2 = μ₀ ∧ ((e.1 μ₀).val = m - 1 ∨ (e.1 μ₀).val = 2 * m - 1)

/-- Links strictly inside the positive half `{t < m}` along axis `μ₀`. -/
def isPosLink4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ)
    (e : Link4D N) : Prop :=
  (e.2 ≠ μ₀ ∧ (e.1 μ₀).val < m) ∨ (e.2 = μ₀ ∧ (e.1 μ₀).val + 1 < m)

/-- Links strictly inside the negative half `{m ≤ t}` along axis `μ₀`. -/
private def isNegLink4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ)
    (e : Link4D N) : Prop :=
  (e.2 ≠ μ₀ ∧ m ≤ (e.1 μ₀).val) ∨ (e.2 = μ₀ ∧ m ≤ (e.1 μ₀).val ∧ (e.1 μ₀).val + 1 < 2 * m)

private instance decIsCrossLink4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ) :
    DecidablePred (isCrossLink4D (N := N) μ₀ m) := fun e ↦ by
  unfold isCrossLink4D; infer_instance

instance decIsPosLink4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ) :
    DecidablePred (isPosLink4D (N := N) μ₀ m) := fun e ↦ by
  unfold isPosLink4D; infer_instance

private instance decIsNegLink4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ) :
    DecidablePred (isNegLink4D (N := N) μ₀ m) := fun e ↦ by
  unfold isNegLink4D; infer_instance

/-- Plaquettes crossing hyperplane `Π` (`t = m - 1`) along axis `μ₀`. -/
def isCrossPlaqPi4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ)
    (p : Plaquette4D N) : Prop :=
  (p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀) ∧ (p.1 μ₀).val = m - 1

/-- Plaquettes crossing hyperplane `Π'` (`t = 2m - 1`) along axis `μ₀`. -/
def isCrossPlaqPiPrime4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ)
    (p : Plaquette4D N) : Prop :=
  (p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀) ∧ (p.1 μ₀).val = 2 * m - 1

instance decIsCrossPlaqPi4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ) :
    DecidablePred (isCrossPlaqPi4D (N := N) μ₀ m) := fun p ↦ by
  unfold isCrossPlaqPi4D; infer_instance

instance decIsCrossPlaqPiPrime4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4)
    (m : ℕ) : DecidablePred (isCrossPlaqPiPrime4D (N := N) μ₀ m) := fun p ↦ by
  unfold isCrossPlaqPiPrime4D; infer_instance

/-- Link-bisecting reflection on 4D link configurations: reflects non-`μ₀` links across `Π, Π'`
    and reflects & inverts `μ₀`-links. -/
def bisectReflConf4D {N : Fin 4 → ℕ} {G : Type*} [Group G] (μ₀ : Fin 4)
    (U : Link4D N → G) : Link4D N → G := fun e ↦
  if e.2 = μ₀ then (U (bisectReflSite4D μ₀ (shiftSite4D e.1 μ₀), μ₀))⁻¹
  else U (bisectReflSite4D μ₀ e.1, e.2)

private lemma bisectReflConf4D_invol {N : Fin 4 → ℕ} {G : Type*} [Group G] (μ₀ : Fin 4)
    (U : Link4D N → G) : bisectReflConf4D μ₀ (bisectReflConf4D μ₀ U) = U := by
  funext ⟨x, ν⟩
  unfold bisectReflConf4D
  by_cases h : ν = μ₀
  · subst h
    simp only [↓reduceIte, shift_bisectReflSite4D_shift_eq, bisectReflSite4D_invol, inv_inv]
  · simp only [h, ↓reduceIte, bisectReflSite4D_invol]

/-- Crossing-link gauge fixing transformation of `§62.58 (1)` step (i): equals `1` on all sites
    except slice `t = m` (`g = U(t - 1, μ₀)`) and slice `t = 2m - 1` (`g = U(t, μ₀)⁻¹`).
    The two slices are disjoint precisely when `2 ≤ m` (`2m ≥ 4`). -/
private def crossGauge4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (μ₀ : Fin 4) (m : ℕ) (U : Link4D N → G) (x : Site4D N) : G :=
  if (x μ₀).val = m then
    U (Function.update x μ₀ (x μ₀ - 1), μ₀)
  else if (x μ₀).val = 2 * m - 1 then
    (U (x, μ₀))⁻¹
  else
    1

/-- Replaces every crossing link by `1`, keeping all non-crossing links unchanged. -/
private def setCrossOne4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [One G]
    (μ₀ : Fin 4) (m : ℕ) (U : Link4D N → G) : Link4D N → G := fun e ↦
  if isCrossLink4D μ₀ m e then 1 else U e

private lemma zmod_add_one_val_lt {n : ℕ} [NeZero n] (t : ZMod n) (h : t.val + 1 < n) :
    (t + 1).val = t.val + 1 := by
  have hcast : ((t.val + 1 : ℕ) : ZMod n) = t + 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt h]

private lemma zmod_add_one_val_top {n : ℕ} [NeZero n] (t : ZMod n) (h : t.val + 1 = n) :
    (t + 1).val = 0 := by
  have hcast : ((t.val + 1 : ℕ) : ZMod n) = t + 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← hcast, h, ZMod.natCast_self, ZMod.val_zero]

private lemma zmod_sub_one_val_pos {n : ℕ} [NeZero n] (t : ZMod n) (h : 0 < t.val) :
    (t - 1).val = t.val - 1 := by
  have hlt : t.val < n := ZMod.val_lt t
  have hlt' : t.val - 1 < n := by omega
  have hcast : ((t.val - 1 : ℕ) : ZMod n) = t - 1 := by
    have hsum : (t.val - 1) + 1 = t.val := by omega
    have h1 : (((t.val - 1) + 1 : ℕ) : ZMod n) = t := by
      rw [hsum, ZMod.natCast_zmod_val]
    push_cast at h1
    linear_combination h1
  rw [← hcast, ZMod.val_natCast_of_lt hlt']

/-- Step (i) algebraic check: when `N μ₀ = 2 * m` and `2 ≤ m`, `crossGauge4D` sets every crossing
    link to `1` and depends solely on the crossing links. -/
private lemma crossGauge4D_sets_cross_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m)
    (U : Link4D N → G) {e : Link4D N} (he : isCrossLink4D μ₀ m e) :
    gaugeTransform4D (crossGauge4D μ₀ m U) U e = 1 := by
  rcases e with ⟨x, ν⟩
  obtain ⟨hν, hval0⟩ := he
  have hν' : μ₀ = ν := hν.symm
  subst hν'
  have hval1 : (x μ₀).val = m - 1 ∨ (x μ₀).val = 2 * m - 1 := hval0
  rcases hval1 with hval | hval
  · have hlt_m : (x μ₀).val + 1 < N μ₀ := by omega
    have hsh : ((shiftSite4D x μ₀) μ₀).val = m := by
      simp only [shiftSite4D, Function.update_self]
      rw [zmod_add_one_val_lt _ hlt_m]
      omega
    have hne1 : (x μ₀).val ≠ m := by omega
    have hne2 : (x μ₀).val ≠ 2 * m - 1 := by omega
    have hback : Function.update (shiftSite4D x μ₀) μ₀ (shiftSite4D x μ₀ μ₀ - 1) = x := by
      funext μ
      unfold shiftSite4D
      by_cases hμ : μ = μ₀
      · subst hμ
        simp only [Function.update_self, add_sub_cancel_right]
      · simp only [Function.update_of_ne hμ]
    simp only [gaugeTransform4D, crossGauge4D, hne1, hne2, hsh, ↓reduceIte, one_mul, hback,
      mul_inv_cancel]
  · have htop : (x μ₀).val + 1 = N μ₀ := by omega
    have hsh : ((shiftSite4D x μ₀) μ₀).val = 0 := by
      simp only [shiftSite4D, Function.update_self]
      exact zmod_add_one_val_top _ htop
    have h2m_ne_m : 2 * m - 1 ≠ m := by omega
    have h0_ne_m : (0 : ℕ) ≠ m := by omega
    have h0_ne_top : (0 : ℕ) ≠ 2 * m - 1 := by omega
    simp only [gaugeTransform4D, crossGauge4D, hval, h2m_ne_m, hsh, h0_ne_m, h0_ne_top,
      ↓reduceIte, inv_one, mul_one, inv_mul_cancel]

set_option linter.unusedVariables false in
private lemma crossGauge4D_depends_only_cross {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*}
    [Group G] (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m)
    {U V : Link4D N → G}
    (hcross : ∀ e, isCrossLink4D μ₀ m e → U e = V e) :
    crossGauge4D μ₀ m U = crossGauge4D μ₀ m V := by
  funext x
  unfold crossGauge4D
  by_cases h1 : (x μ₀).val = m
  · simp only [h1, ↓reduceIte]
    refine hcross _ ⟨rfl, Or.inl ?_⟩
    simp only [Function.update_self]
    rw [zmod_sub_one_val_pos (x μ₀) (by omega), h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (x μ₀).val = 2 * m - 1
    · simp only [h2, ↓reduceIte]
      rw [hcross (x, μ₀) ⟨rfl, Or.inr h2⟩]
    · simp only [h2, ↓reduceIte]

private lemma bisectRefl_val {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) {m : ℕ}
    (hN : N μ₀ = 2 * m) (x : Site4D N) :
    (bisectReflSite4D μ₀ x μ₀).val = 2 * m - 1 - (x μ₀).val := by
  rw [bisectReflSite4D_apply_eq, zmod_neg_sub_one_val]
  omega

private lemma bisectRefl_shift_val {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) {m : ℕ}
    (hN : N μ₀ = 2 * m) (x : Site4D N) (hlt : (x μ₀).val + 1 < 2 * m) :
    (bisectReflSite4D μ₀ (shiftSite4D x μ₀) μ₀).val = 2 * m - 2 - (x μ₀).val := by
  have hsv : (shiftSite4D x μ₀ μ₀).val = (x μ₀).val + 1 := by
    simp only [shiftSite4D, Function.update_self]
    exact zmod_add_one_val_lt _ (by omega)
  rw [bisectRefl_val μ₀ hN, hsv]
  omega

/-- Glues two independent positive-half configurations `xy = (U_+, U'_+)` across hyperplanes
    `Π, Π'` with all crossing links set to `1`. -/
private def glueHalfConf4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m)
    (xy : ({e : Link4D N // isPosLink4D μ₀ m e} → G) ×
      ({e : Link4D N // isPosLink4D μ₀ m e} → G)) : Link4D N → G := fun e ↦
  if hp : isPosLink4D μ₀ m e then xy.1 ⟨e, hp⟩
  else if hn : isNegLink4D μ₀ m e then
    if hν : e.2 = μ₀ then
      (xy.2 ⟨(bisectReflSite4D μ₀ (shiftSite4D e.1 μ₀), μ₀), by
        refine Or.inr ⟨rfl, ?_⟩
        rcases hn with ⟨hneq, _⟩ | ⟨_, hmle, hlt⟩
        · exact absurd hν hneq
        · change (bisectReflSite4D μ₀ (shiftSite4D e.1 μ₀) μ₀).val + 1 < m
          have hsv : (shiftSite4D e.1 μ₀ μ₀).val = (e.1 μ₀).val + 1 := by
            simp only [shiftSite4D, Function.update_self]
            exact zmod_add_one_val_lt _ (by omega)
          rw [bisectReflSite4D_apply_eq, zmod_neg_sub_one_val, hsv]
          omega⟩)⁻¹
    else
      xy.2 ⟨(bisectReflSite4D μ₀ e.1, e.2), by
        refine Or.inl ⟨hν, ?_⟩
        rcases hn with ⟨_, hmle⟩ | ⟨heq', _⟩
        · change (bisectReflSite4D μ₀ e.1 μ₀).val < m
          have hvl : (e.1 μ₀).val < N μ₀ := ZMod.val_lt _
          rw [bisectReflSite4D_apply_eq, zmod_neg_sub_one_val]
          omega
        · exact absurd heq' hν⟩
  else 1

/-- A link `(x, σ)` with `σ ≠ μ₀` whose site lies in `{t < m}` is a positive-half link. -/
private lemma isPosLink4D_of_ne_lt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {μ₀ σ : Fin 4} {m : ℕ}
    {x : Site4D N} (hσ : σ ≠ μ₀) (h : (x μ₀).val < m) : isPosLink4D μ₀ m (x, σ) :=
  Or.inl ⟨hσ, h⟩

/-- A link `(x, μ₀)` along the axis whose two ends lie in `{t < m}` is a positive-half link. -/
private lemma isPosLink4D_of_eq_lt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {μ₀ : Fin 4} {m : ℕ}
    {x : Site4D N} (h : (x μ₀).val + 1 < m) : isPosLink4D μ₀ m (x, μ₀) :=
  Or.inr ⟨rfl, h⟩

/-- Value of the glued configuration on a positive-half link. -/
private lemma glueHalfConf4D_of_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m)
    (xy : ({e : Link4D N // isPosLink4D μ₀ m e} → G) ×
      ({e : Link4D N // isPosLink4D μ₀ m e} → G))
    {e : Link4D N} (hp : isPosLink4D μ₀ m e) :
    glueHalfConf4D μ₀ hN xy e = xy.1 ⟨e, hp⟩ := by
  unfold glueHalfConf4D
  exact dite_eq_left hp

/-- Value of the glued configuration on a link crossing `Π` or `Π'`: it is `1`. -/
private lemma glueHalfConf4D_of_cross {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m)
    (xy : ({e : Link4D N // isPosLink4D μ₀ m e} → G) ×
      ({e : Link4D N // isPosLink4D μ₀ m e} → G))
    {x : Site4D N} (hx : (x μ₀).val = m - 1 ∨ (x μ₀).val = 2 * m - 1) (hm : 1 ≤ m) :
    glueHalfConf4D μ₀ hN xy (x, μ₀) = 1 := by
  have hnp : ¬ isPosLink4D μ₀ m (x, μ₀) := by
    intro h
    rcases h with ⟨hne, _⟩ | ⟨_, hlt0⟩
    · exact hne rfl
    · have hlt0' : (x μ₀).val + 1 < m := hlt0
      omega
  have hnn : ¬ isNegLink4D μ₀ m (x, μ₀) := by
    intro h
    rcases h with ⟨hne, _⟩ | ⟨_, hm0, hlt0⟩
    · exact hne rfl
    · have hm0' : m ≤ (x μ₀).val := hm0
      have hlt0' : (x μ₀).val + 1 < 2 * m := hlt0
      omega
  unfold glueHalfConf4D
  rw [dite_eq_right hnp]
  exact dite_eq_right hnn

/-- Value of the glued configuration on a negative-half link `(y, σ)` with `σ ≠ μ₀`: the second
    half configuration at the reflected site. -/
private lemma glueHalfConf4D_of_neg_ne {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m)
    (xy : ({e : Link4D N // isPosLink4D μ₀ m e} → G) ×
      ({e : Link4D N // isPosLink4D μ₀ m e} → G))
    {y x : Site4D N} {σ : Fin 4} (hσ : σ ≠ μ₀) (hle : m ≤ (y μ₀).val)
    (hrefl : bisectReflSite4D μ₀ y = x) (hpx : isPosLink4D μ₀ m (x, σ)) :
    glueHalfConf4D μ₀ hN xy (y, σ) = xy.2 ⟨(x, σ), hpx⟩ := by
  subst hrefl
  have hnp : ¬ isPosLink4D μ₀ m (y, σ) := by
    intro h
    rcases h with ⟨_, hlt⟩ | ⟨heq, _⟩
    · have hlt' : (y μ₀).val < m := hlt
      omega
    · exact hσ heq
  have hn : isNegLink4D μ₀ m (y, σ) := Or.inl ⟨hσ, hle⟩
  have hσ' : ¬ (y, σ).2 = μ₀ := hσ
  unfold glueHalfConf4D
  rw [dite_eq_right hnp, dite_eq_left hn]
  exact dite_eq_right hσ'

/-- Value of the glued configuration on a negative-half link `(y, μ₀)` along the axis: the inverse
    of the second half configuration at the reflected link. -/
private lemma glueHalfConf4D_of_neg_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m)
    (xy : ({e : Link4D N // isPosLink4D μ₀ m e} → G) ×
      ({e : Link4D N // isPosLink4D μ₀ m e} → G))
    {y : Site4D N} (hle : m ≤ (y μ₀).val) (hlt : (y μ₀).val + 1 < 2 * m)
    (hp' : isPosLink4D μ₀ m (bisectReflSite4D μ₀ (shiftSite4D y μ₀), μ₀)) :
    glueHalfConf4D μ₀ hN xy (y, μ₀) =
      (xy.2 ⟨(bisectReflSite4D μ₀ (shiftSite4D y μ₀), μ₀), hp'⟩)⁻¹ := by
  have hnp : ¬ isPosLink4D μ₀ m (y, μ₀) := by
    intro h
    rcases h with ⟨hne, _⟩ | ⟨_, hlt0⟩
    · exact hne rfl
    · have hlt0' : (y μ₀).val + 1 < m := hlt0
      omega
  have hn : isNegLink4D μ₀ m (y, μ₀) := Or.inr ⟨rfl, hle, hlt⟩
  have hν' : (y, μ₀).2 = μ₀ := rfl
  unfold glueHalfConf4D
  rw [dite_eq_right hnp, dite_eq_left hn]
  exact dite_eq_left hν'

/-- Step (i) measure identity: for any gauge-invariant continuous integrand `Φ` on `Link4D N → G`,
    its `linkHaar4D` integral equals its integral after setting all crossing links to `1` and
    averaging independently over the two mirror halves `X × X` (`X = PosLink → G`). -/
private lemma integral_linkHaar4D_eq_halfProd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m)
    (Φ : (Link4D N → G) → ℝ) (hΦ_cont : Continuous Φ)
    (hΦ_gauge : ∀ (g : Site4D N → G) (U : Link4D N → G), Φ (gaugeTransform4D g U) = Φ U) :
    ∫ U : Link4D N → G, Φ U ∂(linkHaar4D G N) =
      ∫ xy : ({e : Link4D N // isPosLink4D μ₀ m e} → G) ×
          ({e : Link4D N // isPosLink4D μ₀ m e} → G),
        Φ (glueHalfConf4D μ₀ hN xy)
        ∂((Measure.pi (fun _ : {e : Link4D N // isPosLink4D μ₀ m e} ↦ probHaar G)).prod
          (Measure.pi (fun _ : {e : Link4D N // isPosLink4D μ₀ m e} ↦ probHaar G))) := by
  let P_c : Link4D N → Prop := isCrossLink4D μ₀ m
  let P_p : Link4D N → Prop := isPosLink4D μ₀ m
  let P_n : Link4D N → Prop := isNegLink4D μ₀ m
  -- Step 1: Split `Link4D N` into `Cross` and `¬ Cross`
  let e1 : (Link4D N → G) ≃ᵐ ({e // P_c e} → G) × ({e // ¬ P_c e} → G) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) P_c
  have hmp1 : MeasurePreserving e1 (linkHaar4D G N)
      ((Measure.pi (fun _ : {e // P_c e} ↦ probHaar G)).prod
        (Measure.pi (fun _ : {e // ¬ P_c e} ↦ probHaar G))) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D N ↦ probHaar G) P_c
  let μ_c : Measure ({e // P_c e} → G) := Measure.pi (fun _ ↦ probHaar G)
  let μ_r : Measure ({e // ¬ P_c e} → G) := Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_c := Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure μ_r := Measure.pi.instIsProbabilityMeasure _
  have hstep1 : ∫ U : Link4D N → G, Φ U ∂(linkHaar4D G N) =
      ∫ ur : {e // ¬ P_c e} → G, Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, ur))) ∂μ_r := by
    have htrans := hmp1.integral_comp' (fun p ↦ Φ (e1.symm p))
    have hL : ∫ U : Link4D N → G, Φ (e1.symm (e1 U)) ∂(linkHaar4D G N) =
        ∫ U : Link4D N → G, Φ U ∂(linkHaar4D G N) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      change Φ (e1.symm (e1 U)) = Φ U
      rw [e1.symm_apply_apply]
    rw [← hL, htrans]
    have hint1 : Integrable (fun p : ({e // P_c e} → G) × ({e // ¬ P_c e} → G) ↦ Φ (e1.symm p))
        (μ_c.prod μ_r) := by
      have hc1 : Continuous (fun p : ({e // P_c e} → G) × ({e // ¬ P_c e} → G) ↦ e1.symm p) := by
        refine continuous_pi fun e ↦ ?_
        by_cases h : P_c e
        · have heq : (fun p : ({e // P_c e} → G) × ({e // ¬ P_c e} → G) ↦ e1.symm p e) =
              fun p ↦ p.1 ⟨e, h⟩ := by
            funext p; simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]
          rw [heq]
          exact (continuous_apply (⟨e, h⟩ : {e // P_c e})).comp continuous_fst
        · have heq : (fun p : ({e // P_c e} → G) × ({e // ¬ P_c e} → G) ↦ e1.symm p e) =
              fun p ↦ p.2 ⟨e, h⟩ := by
            funext p; simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]
          rw [heq]
          exact (continuous_apply (⟨e, h⟩ : {e // ¬ P_c e})).comp continuous_snd
      exact (hΦ_cont.comp hc1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_prod _ hint1]
    have hconst_c : ∀ uc : {e // P_c e} → G,
        ∫ ur : {e // ¬ P_c e} → G, Φ (e1.symm (uc, ur)) ∂μ_r =
          ∫ ur : {e // ¬ P_c e} → G, Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, ur))) ∂μ_r := by
      intro uc
      let g : Site4D N → G := crossGauge4D μ₀ m (e1.symm (uc, fun _ ↦ 1))
      let T : ({e // ¬ P_c e} → G) → ({e // ¬ P_c e} → G) := fun ur e ↦
        g e.1.1 * ur e * (g (shiftSite4D e.1.1 e.1.2))⁻¹
      have hT_mp : MeasurePreserving T μ_r μ_r := by
        refine MeasureTheory.measurePreserving_pi (fun _ : {e // ¬ P_c e} ↦ probHaar G)
          (fun _ : {e // ¬ P_c e} ↦ probHaar G)
          (f := fun (e : {e // ¬ P_c e}) (x : G) ↦
            g e.1.1 * x * (g (shiftSite4D e.1.1 e.1.2))⁻¹) fun e ↦ ?_
        have hL_mp : MeasurePreserving (fun x : G ↦ g e.1.1 * x) (probHaar G) (probHaar G) :=
          ⟨measurable_const_mul (g e.1.1), probHaar_mul_left G (g e.1.1)⟩
        have hR_mp : MeasurePreserving (fun x : G ↦ x * (g (shiftSite4D e.1.1 e.1.2))⁻¹)
            (probHaar G) (probHaar G) :=
          ⟨measurable_mul_const (g (shiftSite4D e.1.1 e.1.2))⁻¹,
            probHaar_mul_right G (g (shiftSite4D e.1.1 e.1.2))⁻¹⟩
        exact hR_mp.comp hL_mp
      have hpt : ∀ ur : {e // ¬ P_c e} → G,
          Φ (e1.symm (uc, ur)) = Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, T ur))) := by
        intro ur
        have hg_eq : crossGauge4D μ₀ m (e1.symm (uc, ur)) = g :=
          crossGauge4D_depends_only_cross μ₀ hN hm fun e he ↦ by
            have he' : P_c e := he
            simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he']
        rw [← hΦ_gauge g (e1.symm (uc, ur))]
        congr 1
        funext e
        by_cases hc : P_c e
        · have h1 := crossGauge4D_sets_cross_one μ₀ hN hm (e1.symm (uc, ur)) hc
          rw [hg_eq] at h1
          have hc' : isCrossLink4D μ₀ m e := hc
          have hset : setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, T ur)) e = 1 := by
            unfold setCrossOne4D
            rw [ite_eq_left hc']
          rw [hset]
          exact h1
        · have hc' : ¬ isCrossLink4D μ₀ m e := hc
          have he1 : e1.symm (uc, ur) e = ur ⟨e, hc⟩ := by
            simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hc]
          have he2 : e1.symm (fun _ ↦ 1, T ur) e = T ur ⟨e, hc⟩ := by
            simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hc]
          have hset : setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, T ur)) e = T ur ⟨e, hc⟩ := by
            unfold setCrossOne4D
            rw [ite_eq_right hc']
            exact he2
          have hT : T ur ⟨e, hc⟩ = g e.1 * ur ⟨e, hc⟩ * (g (shiftSite4D e.1 e.2))⁻¹ := rfl
          change g e.1 * e1.symm (uc, ur) e * (g (shiftSite4D e.1 e.2))⁻¹ =
            setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, T ur)) e
          rw [he1, hset, hT]
      calc ∫ ur : {e // ¬ P_c e} → G, Φ (e1.symm (uc, ur)) ∂μ_r
          = ∫ ur : {e // ¬ P_c e} → G,
              Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, T ur))) ∂μ_r :=
            integral_congr_ae (Filter.Eventually.of_forall hpt)
        _ = ∫ ur : {e // ¬ P_c e} → G,
              Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, ur))) ∂μ_r := by
            have hT_me : MeasurableEmbedding T := by
              let T_inv : ({e // ¬ P_c e} → G) → ({e // ¬ P_c e} → G) := fun ur e ↦
                (g e.1.1)⁻¹ * ur e * g (shiftSite4D e.1.1 e.1.2)
              let hHomeo : ({e // ¬ P_c e} → G) ≃ₜ ({e // ¬ P_c e} → G) :=
                { toFun := T
                  invFun := T_inv
                  left_inv := fun ur ↦ by funext e; simp [T, T_inv, mul_assoc]
                  right_inv := fun ur ↦ by funext e; simp [T, T_inv, mul_assoc]
                  continuous_toFun := continuous_pi fun e ↦
                    ((continuous_const.mul (continuous_apply e)).mul continuous_const)
                  continuous_invFun := continuous_pi fun e ↦
                    ((continuous_const.mul (continuous_apply e)).mul continuous_const) }
              exact hHomeo.toMeasurableEquiv.measurableEmbedding
            exact hT_mp.integral_comp hT_me
              (fun ur ↦ Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, ur))))
    simp_rw [hconst_c]
    rw [integral_const, probReal_univ, one_smul]
  rw [hstep1]
  -- Step 2: Split `{e // ¬ P_c e}` into `PosLink` and `NegLink`, and mirror `NegLink ≃ PosLink`
  have hdisj : ∀ e : Link4D N, ¬ P_c e → (P_p e ↔ ¬ P_n e) := by
    intro ⟨x, ν⟩ hnc
    have hlt : (x μ₀).val < 2 * m := by rw [← hN]; exact ZMod.val_lt _
    simp only [P_c, P_p, P_n, isCrossLink4D, isPosLink4D, isNegLink4D] at hnc ⊢
    by_cases hν : ν = μ₀
    · subst hν; simp only [ne_eq, not_true_eq_false, false_and, false_or, true_and] at hnc ⊢; omega
    · simp only [hν, ne_eq, not_false_eq_true, true_and, false_and, or_false] at hnc ⊢; omega
  let e2 : ({e // ¬ P_c e} → G) ≃ᵐ
      ({r : {e // ¬ P_c e} // P_p r.1} → G) × ({r : {e // ¬ P_c e} // ¬ P_p r.1} → G) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {e // ¬ P_c e} ↦ G) (fun r ↦ P_p r.1)
  have hmp2 : MeasurePreserving e2 μ_r
      ((Measure.pi (fun _ : {r : {e // ¬ P_c e} // P_p r.1} ↦ probHaar G)).prod
        (Measure.pi (fun _ : {r : {e // ¬ P_c e} // ¬ P_p r.1} ↦ probHaar G))) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : {e // ¬ P_c e} ↦ probHaar G) (fun r : {e // ¬ P_c e} ↦ P_p r.1)
  let eqPos : {r : {e // ¬ P_c e} // P_p r.1} ≃ {e : Link4D N // P_p e} :=
    { toFun := fun r ↦ ⟨r.1.1, r.2⟩
      invFun := fun e ↦ ⟨⟨e.1, fun hc ↦ by
        rcases e with ⟨⟨x, ν⟩, hp⟩
        simp only [P_c, isCrossLink4D] at hc
        simp only [P_p, isPosLink4D] at hp
        rcases hc with ⟨rfl, h1 | h2⟩ <;> rcases hp with ⟨hne, _⟩ | ⟨_, hlt⟩ <;> omega⟩, e.2⟩
      left_inv := fun r ↦ rfl
      right_inv := fun e ↦ rfl }
  let eqNeg : {r : {e // ¬ P_c e} // ¬ P_p r.1} ≃ {e : Link4D N // P_p e} :=
    { toFun := fun r ↦
        if hν : r.1.1.2 = μ₀ then
          ⟨(bisectReflSite4D μ₀ (shiftSite4D r.1.1.1 μ₀), μ₀), by
            have hn : P_n r.1.1 := by
              have hd := hdisj r.1.1 r.1.2
              by_contra hnot
              exact r.2 (hd.mpr hnot)
            rcases hn with ⟨hne, _⟩ | ⟨_, hmle, hlt⟩
            · exact absurd hν hne
            · refine Or.inr ⟨rfl, ?_⟩
              change (bisectReflSite4D μ₀ (shiftSite4D r.1.1.1 μ₀) μ₀).val + 1 < m
              rw [bisectRefl_shift_val μ₀ hN r.1.1.1 hlt]
              omega⟩
        else
          ⟨(bisectReflSite4D μ₀ r.1.1.1, r.1.1.2), by
            have hn : P_n r.1.1 := by
              have hd := hdisj r.1.1 r.1.2
              by_contra hnot
              exact r.2 (hd.mpr hnot)
            rcases hn with ⟨_, hmle⟩ | ⟨heq, _⟩
            · refine Or.inl ⟨hν, ?_⟩
              change (bisectReflSite4D μ₀ r.1.1.1 μ₀).val < m
              have hvl : (r.1.1.1 μ₀).val < N μ₀ := ZMod.val_lt _
              rw [bisectRefl_val μ₀ hN]
              omega
            · exact absurd heq hν⟩
      invFun := fun e ↦
        if hν : e.1.2 = μ₀ then
          ⟨⟨(bisectReflSite4D μ₀ (shiftSite4D e.1.1 μ₀), μ₀), by
            rcases e.2 with ⟨hne, _⟩ | ⟨_, hlt⟩
            · exact absurd hν hne
            · rintro ⟨_, h1 | h2⟩
              · have h1' :
                    (bisectReflSite4D μ₀ (shiftSite4D e.1.1 μ₀) μ₀).val = m - 1 := h1
                rw [bisectRefl_shift_val μ₀ hN e.1.1 (by omega)] at h1'
                omega
              · have h2' :
                    (bisectReflSite4D μ₀ (shiftSite4D e.1.1 μ₀) μ₀).val = 2 * m - 1 := h2
                rw [bisectRefl_shift_val μ₀ hN e.1.1 (by omega)] at h2'
                omega⟩, by
            rcases e.2 with ⟨hne, _⟩ | ⟨_, hlt⟩
            · exact absurd hν hne
            · intro hp
              rcases hp with ⟨hne, _⟩ | ⟨_, hlt2⟩
              · exact hne rfl
              · have hlt2' :
                    (bisectReflSite4D μ₀ (shiftSite4D e.1.1 μ₀) μ₀).val + 1 < m := hlt2
                rw [bisectRefl_shift_val μ₀ hN e.1.1 (by omega)] at hlt2'
                omega⟩
        else
          ⟨⟨(bisectReflSite4D μ₀ e.1.1, e.1.2), by
            rintro ⟨heq, _⟩; exact hν heq⟩, by
            rcases e.2 with ⟨_, hlt⟩ | ⟨heq, _⟩
            · intro hp
              rcases hp with ⟨_, hlt2⟩ | ⟨heq2, _⟩
              · have hlt2' : (bisectReflSite4D μ₀ e.1.1 μ₀).val < m := hlt2
                have hvl : (e.1.1 μ₀).val < N μ₀ := ZMod.val_lt _
                rw [bisectRefl_val μ₀ hN] at hlt2'
                omega
              · exact hν heq2
            · exact absurd heq hν⟩
      left_inv := fun r ↦ by
        rcases r with ⟨⟨⟨x, ν⟩, hnc⟩, hnp⟩
        by_cases hν : ν = μ₀
        · subst hν
          simp only [↓reduceDIte, shift_bisectReflSite4D_shift_eq, bisectReflSite4D_invol]
        · simp only [hν, ↓reduceDIte, bisectReflSite4D_invol]
      right_inv := fun e ↦ by
        rcases e with ⟨⟨x, ν⟩, hp⟩
        by_cases hν : ν = μ₀
        · subst hν
          simp only [↓reduceDIte, shift_bisectReflSite4D_shift_eq, bisectReflSite4D_invol]
        · simp only [hν, ↓reduceDIte, bisectReflSite4D_invol] }
  let μ_p : Measure ({e : Link4D N // P_p e} → G) := Measure.pi (fun _ ↦ probHaar G)
  let ePos : ({r : {e // ¬ P_c e} // P_p r.1} → G) ≃ᵐ ({e : Link4D N // P_p e} → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) eqPos
  have hmpPos : MeasurePreserving ePos
      (Measure.pi (fun _ : {r : {e // ¬ P_c e} // P_p r.1} ↦ probHaar G)) μ_p :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) eqPos
  let invNeg : ({e : Link4D N // P_p e} → G) ≃ᵐ ({e : Link4D N // P_p e} → G) :=
    { toEquiv :=
        { toFun := fun a e ↦ if e.1.2 = μ₀ then (a e)⁻¹ else a e
          invFun := fun a e ↦ if e.1.2 = μ₀ then (a e)⁻¹ else a e
          left_inv := fun a ↦ by
            funext e
            by_cases h : e.1.2 = μ₀
            · simp only [h, ↓reduceIte, inv_inv]
            · simp only [h, ↓reduceIte]
          right_inv := fun a ↦ by
            funext e
            by_cases h : e.1.2 = μ₀
            · simp only [h, ↓reduceIte, inv_inv]
            · simp only [h, ↓reduceIte] }
      measurable_toFun := by
        refine measurable_pi_iff.mpr fun e ↦ ?_
        by_cases h : e.1.2 = μ₀
        · simp only [Equiv.coe_fn_mk, h, ↓reduceIte]
          exact continuous_inv.measurable.comp (measurable_pi_apply e)
        · simp only [Equiv.coe_fn_mk, h, ↓reduceIte]
          exact measurable_pi_apply e
      measurable_invFun := by
        refine measurable_pi_iff.mpr fun e ↦ ?_
        by_cases h : e.1.2 = μ₀
        · simp only [Equiv.coe_fn_symm_mk, h, ↓reduceIte]
          exact continuous_inv.measurable.comp (measurable_pi_apply e)
        · simp only [Equiv.coe_fn_symm_mk, h, ↓reduceIte]
          exact measurable_pi_apply e }
  have hmpInv : MeasurePreserving invNeg μ_p μ_p := by
    refine MeasureTheory.measurePreserving_pi
      (fun _ : {e : Link4D N // P_p e} ↦ probHaar G)
      (fun _ : {e : Link4D N // P_p e} ↦ probHaar G)
      (f := fun (e : {e : Link4D N // P_p e}) (g : G) ↦ if e.1.2 = μ₀ then g⁻¹ else g)
      fun e ↦ ?_
    by_cases h : e.1.2 = μ₀
    · simp only [h, ↓reduceIte]
      exact ⟨continuous_inv.measurable, probHaar_inv G⟩
    · simp only [h, ↓reduceIte]
      exact MeasurePreserving.id (probHaar G)
  let eNeg : ({r : {e // ¬ P_c e} // ¬ P_p r.1} → G) ≃ᵐ ({e : Link4D N // P_p e} → G) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ G) eqNeg).trans invNeg
  have hmpNeg : MeasurePreserving eNeg
      (Measure.pi (fun _ : {r : {e // ¬ P_c e} // ¬ P_p r.1} ↦ probHaar G)) μ_p :=
    hmpInv.comp (MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) eqNeg)
  let eAll : ({e // ¬ P_c e} → G) ≃ᵐ ({e : Link4D N // P_p e} → G) ×
    ({e : Link4D N // P_p e} → G) :=
    e2.trans (ePos.prodCongr eNeg)
  have hmpAll : MeasurePreserving eAll μ_r (μ_p.prod μ_p) :=
    (hmpPos.prod hmpNeg).comp hmp2
  have hpull := hmpAll.integral_comp' (fun xy ↦
    Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, eAll.symm xy))))
  have hL2 : ∫ ur : {e // ¬ P_c e} → G,
      Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, eAll.symm (eAll ur)))) ∂μ_r =
      ∫ ur : {e // ¬ P_c e} → G,
      Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, ur))) ∂μ_r := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ur ↦ ?_)
    change Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, eAll.symm (eAll ur)))) =
      Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, ur)))
    rw [eAll.symm_apply_apply]
  rw [← hL2, hpull]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ ?_)
  change Φ (setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, eAll.symm xy))) =
    Φ (glueHalfConf4D μ₀ hN xy)
  congr 1
  funext e
  -- the inverse of the splitting, evaluated on a non-crossing link
  have hsymm : ∀ r : {e // ¬ P_c e},
      eAll.symm xy r =
        if hp : P_p r.1 then xy.1 (eqPos ⟨r, hp⟩)
        else invNeg.symm xy.2 (eqNeg ⟨r, hp⟩) := fun r ↦ rfl
  -- the left side on a non-crossing link
  have hL : ∀ hnc : ¬ P_c e,
      setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, eAll.symm xy)) e = eAll.symm xy ⟨e, hnc⟩ := by
    intro hnc
    have hnc' : ¬ isCrossLink4D μ₀ m e := hnc
    have h1 : e1.symm (fun _ ↦ 1, eAll.symm xy) e = eAll.symm xy ⟨e, hnc⟩ := by
      simp [e1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hnc]
    unfold setCrossOne4D
    rw [ite_eq_right hnc']
    exact h1
  by_cases hp : P_p e
  · have hnc : ¬ P_c e := by
      intro hc
      rcases e with ⟨x, ν⟩
      rcases hc with ⟨rfl, h1 | h2⟩ <;> rcases hp with ⟨hne, _⟩ | ⟨_, hlt⟩ <;> omega
    have hp' : isPosLink4D μ₀ m e := hp
    have hR : glueHalfConf4D μ₀ hN xy e = xy.1 ⟨e, hp'⟩ := by
      unfold glueHalfConf4D
      rw [dite_eq_left hp']
    rw [hL hnc, hR]
    exact (hsymm ⟨e, hnc⟩).trans (dite_eq_left hp)
  · have hp' : ¬ isPosLink4D μ₀ m e := hp
    by_cases hn : P_n e
    · have hnc : ¬ P_c e := by
        intro hc
        rcases e with ⟨x, ν⟩
        rcases hc with ⟨rfl, h1 | h2⟩ <;> rcases hn with ⟨hne, _⟩ | ⟨_, hmle, hlt⟩ <;> omega
      have hn' : isNegLink4D μ₀ m e := hn
      have h3 : eAll.symm xy ⟨e, hnc⟩ = invNeg.symm xy.2 (eqNeg ⟨⟨e, hnc⟩, hp⟩) :=
        (hsymm ⟨e, hnc⟩).trans (dite_eq_right hp)
      by_cases hν : e.2 = μ₀
      · have hq : eqNeg ⟨⟨e, hnc⟩, hp⟩ = _ := dite_eq_left hν
        have hq2 : (eqNeg ⟨⟨e, hnc⟩, hp⟩).1.2 = μ₀ :=
          congrArg (fun q : {e : Link4D N // P_p e} ↦ q.1.2) hq
        have hinv : invNeg.symm xy.2 (eqNeg ⟨⟨e, hnc⟩, hp⟩) =
            (xy.2 (eqNeg ⟨⟨e, hnc⟩, hp⟩))⁻¹ := ite_eq_left hq2
        have hR : glueHalfConf4D μ₀ hN xy e = (xy.2 (eqNeg ⟨⟨e, hnc⟩, hp⟩))⁻¹ := by
          unfold glueHalfConf4D
          rw [dite_eq_right hp', dite_eq_left hn', dite_eq_left hν, hq]
        rw [hL hnc, h3, hinv, hR]
      · have hq : eqNeg ⟨⟨e, hnc⟩, hp⟩ = _ := dite_eq_right hν
        have hq2 : (eqNeg ⟨⟨e, hnc⟩, hp⟩).1.2 = e.2 :=
          congrArg (fun q : {e : Link4D N // P_p e} ↦ q.1.2) hq
        have hq3 : ¬ (eqNeg ⟨⟨e, hnc⟩, hp⟩).1.2 = μ₀ := fun h ↦ hν (hq2 ▸ h)
        have hinv : invNeg.symm xy.2 (eqNeg ⟨⟨e, hnc⟩, hp⟩) =
            xy.2 (eqNeg ⟨⟨e, hnc⟩, hp⟩) := ite_eq_right hq3
        have hR : glueHalfConf4D μ₀ hN xy e = xy.2 (eqNeg ⟨⟨e, hnc⟩, hp⟩) := by
          unfold glueHalfConf4D
          rw [dite_eq_right hp', dite_eq_left hn', dite_eq_right hν, hq]
        rw [hL hnc, h3, hinv, hR]
    · have hc : P_c e := by
        by_contra hnc
        exact hp ((hdisj e hnc).mpr hn)
      have hc' : isCrossLink4D μ₀ m e := hc
      have hn' : ¬ isNegLink4D μ₀ m e := hn
      have hL1 : setCrossOne4D μ₀ m (e1.symm (fun _ ↦ 1, eAll.symm xy)) e = 1 := by
        unfold setCrossOne4D
        rw [ite_eq_left hc']
      have hR : glueHalfConf4D μ₀ hN xy e = 1 := by
        unfold glueHalfConf4D
        rw [dite_eq_right hp', dite_eq_right hn']
      rw [hL1, hR]

/-- General-axis shift on 4D sites `x ↦ x + j * e_{μ₀}` (generalizing `shift0Site` to any axis). -/
private def shiftAxisSite4D {N : Fin 4 → ℕ} (μ₀ : Fin 4) (j : ZMod (N μ₀))
    (x : Site4D N) : Site4D N :=
  Function.update x μ₀ (x μ₀ + j)

private def shiftAxisSiteEquiv4D {N : Fin 4 → ℕ} (μ₀ : Fin 4) (j : ZMod (N μ₀)) :
    Site4D N ≃ Site4D N where
  toFun := shiftAxisSite4D μ₀ j
  invFun := shiftAxisSite4D μ₀ (-j)
  left_inv x := by
    funext μ
    unfold shiftAxisSite4D
    by_cases h : μ = μ₀
    · subst h; simp only [Function.update_self, add_neg_cancel_right]
    · simp only [Function.update_of_ne h]
  right_inv x := by
    funext μ
    unfold shiftAxisSite4D
    by_cases h : μ = μ₀
    · subst h; simp only [Function.update_self, neg_add_cancel_right]
    · simp only [Function.update_of_ne h]

private def shiftAxisLinkEquiv4D {N : Fin 4 → ℕ} (μ₀ : Fin 4) (j : ZMod (N μ₀)) :
    Link4D N ≃ Link4D N :=
  (shiftAxisSiteEquiv4D μ₀ j).prodCongr (Equiv.refl (Fin 4))

private def shiftAxisConf4D {N : Fin 4 → ℕ} {G : Type*} (μ₀ : Fin 4) (j : ZMod (N μ₀))
    (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ U (shiftAxisLinkEquiv4D μ₀ j e)

private lemma shiftSite4D_shiftAxisSite4D {N : Fin 4 → ℕ} (μ₀ : Fin 4) (j : ZMod (N μ₀))
    (x : Site4D N) (ν : Fin 4) :
    shiftAxisSite4D μ₀ j (shiftSite4D x ν) = shiftSite4D (shiftAxisSite4D μ₀ j x) ν := by
  funext μ
  unfold shiftAxisSite4D shiftSite4D
  by_cases h1 : μ = μ₀
  · subst h1
    by_cases h2 : μ = ν
    · subst h2; simp only [Function.update_self]; ring
    · simp only [Function.update_self, Function.update_of_ne h2]
  · by_cases h2 : μ = ν
    · subst h2; simp only [Function.update_of_ne h1, Function.update_self]
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2]

private lemma plaquetteHolonomy4D_shiftAxisConf4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (μ₀ : Fin 4) (j : ZMod (N μ₀)) (U : Link4D N → G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (shiftAxisConf4D μ₀ j U) p =
      plaquetteHolonomy4D U (shiftAxisSite4D μ₀ j p.1, p.2) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  simp only [plaquetteHolonomy4D, shiftAxisConf4D, shiftAxisLinkEquiv4D, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, shiftAxisSiteEquiv4D, Equiv.coe_fn_mk,
    shiftSite4D_shiftAxisSite4D]

private lemma measurePreserving_shiftAxisConf4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (j : ZMod (N μ₀)) :
    MeasurePreserving (shiftAxisConf4D (G := G) μ₀ j) (linkHaar4D G N) (linkHaar4D G N) := by
  have h := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
    (shiftAxisLinkEquiv4D (N := N) μ₀ j).symm
  have hfun : (shiftAxisConf4D (G := G) μ₀ j : (Link4D N → G) → (Link4D N → G)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Link4D N ↦ G)
        (shiftAxisLinkEquiv4D (N := N) μ₀ j).symm) := by
    funext U l
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Link4D N ↦ G)
      (shiftAxisLinkEquiv4D (N := N) μ₀ j).symm U (shiftAxisLinkEquiv4D μ₀ j l)
    rw [Equiv.symm_apply_apply] at h1
    exact h1.symm
  rw [hfun]
  exact h

private lemma wilsonAction4D_shiftAxisConf4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*}
    [Group G] (s : G → ℝ) (β : ℝ) (μ₀ : Fin 4) (j : ZMod (N μ₀)) (U : Link4D N → G) :
    wilsonAction4D s β (shiftAxisConf4D μ₀ j U) = wilsonAction4D s β U := by
  unfold wilsonAction4D
  congr 1
  simp_rw [plaquetteHolonomy4D_shiftAxisConf4D]
  let eqP : Plaquette4D N ≃ Plaquette4D N :=
    (shiftAxisSiteEquiv4D μ₀ j).prodCongr (Equiv.refl _)
  exact Equiv.sum_comp eqP (fun p ↦ s (plaquetteHolonomy4D U p))

private lemma ymExpect4D_shiftAxisConf4D {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (μ₀ : Fin 4) (j : ZMod (N μ₀)) (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ F (shiftAxisConf4D μ₀ j U)) = ymExpect4D G s β N F := by
  unfold ymExpect4D
  congr 1
  let e : (Link4D N → G) ≃ᵐ (Link4D N → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) (shiftAxisLinkEquiv4D μ₀ j).symm
  have hmp : MeasurePreserving e (linkHaar4D G N) (linkHaar4D G N) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
      (shiftAxisLinkEquiv4D μ₀ j).symm
  conv_rhs => rw [← hmp.map_eq, e.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  have he : e U = shiftAxisConf4D μ₀ j U := by
    funext l
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Link4D N ↦ G)
      (shiftAxisLinkEquiv4D (N := N) μ₀ j).symm U (shiftAxisLinkEquiv4D μ₀ j l)
    rw [Equiv.symm_apply_apply] at h1
    exact h1
  change wilsonBoltzmann4D s β U * F (shiftAxisConf4D μ₀ j U) =
    wilsonBoltzmann4D s β (e U) * F (e U)
  rw [he]
  unfold wilsonBoltzmann4D
  rw [wilsonAction4D_shiftAxisConf4D]

/-- **Generic 4D Periodic Layer Gaussian Domination
    (`periodic4D_gaussian_domination_of_embedding`):**
    On ANY compact group `G` with continuous class function `s` (`s(h u h⁻¹) = s u`, `s(u⁻¹) = s u`)
    and continuous isometric embedding `ι : G → Fin (2 * r) → ℝ` satisfying
    `s (B * A⁻¹) = s 1 - ∑ k, (ι A k - ι B k)²`, for ANY gauge-invariant mirror-symmetric half
    weight `F_half ≥ 0` (`§62.59 (2)` scope) and non-negative crossing couplings `c_p ≥ 0`
    (including removed plaquettes `c_p = 0`), the crossing-layer joint MGF across hyperplane `Π`
    is bounded by `∏_{p ∈ C(Π)} ((1 - θ p) ^ r)⁻¹`. -/
private lemma periodic4D_gaussian_domination_of_embedding
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m)
    {s : G → ℝ} (hs : Continuous s)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {r : ℕ} (ι : G → Fin (2 * r) → ℝ) (hι : ∀ k, Continuous (fun g ↦ ι g k))
    (hι_eq : ∀ A B : G, s (B * A⁻¹) = s 1 - ∑ k : Fin (2 * r), (ι A k - ι B k) ^ 2)
    (W_half : ({e : Link4D N // isPosLink4D μ₀ m e} → G) → ℝ)
    (hW_cont : Continuous W_half) (hW_nn : ∀ U, 0 ≤ W_half U)
    (c : Plaquette4D N → ℝ) (hc : ∀ p, 0 ≤ c p)
    (hWeight_gauge : ∀ (g : Site4D N → G) (U : Link4D N → G),
      W_half (fun e ↦ gaugeTransform4D g U e.1) *
        W_half (fun e ↦ bisectReflConf4D μ₀ (gaugeTransform4D g U) e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c p * s (plaquetteHolonomy4D (gaugeTransform4D g U) p)
          else 0) =
      W_half (fun e ↦ U e.1) *
        W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c p * s (plaquetteHolonomy4D U p)
          else 0))
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hZ0 : 0 < ∫ U : Link4D N → G,
      W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c p * s (plaquetteHolonomy4D U p)
          else 0) ∂(linkHaar4D G N))
    (θ : Plaquette4D N → ℝ)
    (hθ0 : ∀ p, isCrossPlaqPi4D μ₀ m p → 0 ≤ θ p)
    (hθ1 : ∀ p, isCrossPlaqPi4D μ₀ m p → θ p < 1) :
    (∫ U : Link4D N → G,
        W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
          Real.exp (∑ p : Plaquette4D N,
            if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
              c p * s (plaquetteHolonomy4D U p)
            else 0) *
          Real.exp (∑ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
            θ p * (c p * (s 1 - s (plaquetteHolonomy4D U p))))
        ∂(linkHaar4D G N)) /
      (∫ U : Link4D N → G,
        W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
          Real.exp (∑ p : Plaquette4D N,
            if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
              c p * s (plaquetteHolonomy4D U p)
            else 0)
        ∂(linkHaar4D G N)) ≤
      ∏ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m), ((1 - θ p) ^ r)⁻¹ := by
  let X := {e : Link4D N // isPosLink4D μ₀ m e} → G
  let μ_p : Measure X := Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_p := Measure.pi.instIsProbabilityMeasure _
  let J := {p : Plaquette4D N // isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p}
  -- Positive-half link representing each crossing plaquette `p ∈ J`
  let posLinkOfCross : J → {e : Link4D N // isPosLink4D μ₀ m e} := fun p ↦
    let σ : Fin 4 := if p.1.2.1.1 = μ₀ then p.1.2.1.2 else p.1.2.1.1
    have hσne : σ ≠ μ₀ := by
      have hlt : p.1.2.1.1 < p.1.2.1.2 := p.1.2.2
      simp only [σ]
      by_cases h1 : p.1.2.1.1 = μ₀
      · simp only [h1, ↓reduceIte]
        exact fun h2 ↦ (ne_of_lt hlt) (h1.trans h2.symm)
      · simp only [h1, ↓reduceIte]; exact h1
    if hp1 : isCrossPlaqPi4D μ₀ m p.1 then
      ⟨(p.1.1, σ), Or.inl ⟨hσne, by rw [hp1.2]; omega⟩⟩
    else
      ⟨(shiftSite4D p.1.1 μ₀, σ), Or.inl ⟨hσne, by
        have hp2 : isCrossPlaqPiPrime4D μ₀ m p.1 := p.2.resolve_left hp1
        simp only [shiftSite4D, Function.update_self]
        rw [zmod_add_one_val_top _ (by rw [hp2.2]; omega)]
        omega⟩⟩
  let glue : X × X → (Link4D N → G) := glueHalfConf4D μ₀ hN
  -- On `glue xy`, `bisectReflConf4D μ₀ (glue xy)` restricted to `PosLink` equals `xy.2`
  have hglue_pos : ∀ xy : X × X,
      (fun e : {e : Link4D N // isPosLink4D μ₀ m e} ↦ glue xy e.1) = xy.1 := by
    intro xy; funext e; simp [glue, glueHalfConf4D, e.2]
  have hglue_neg : ∀ xy : X × X,
      (fun e : {e : Link4D N // isPosLink4D μ₀ m e} ↦
        bisectReflConf4D μ₀ (glue xy) e.1) = xy.2 := by
    intro xy
    funext ⟨⟨x, ν⟩, hp⟩
    by_cases hν : ν = μ₀
    · have hν' : μ₀ = ν := hν.symm
      subst hν'
      have hv : (x μ₀).val + 1 < m := by
        rcases hp with ⟨hne, _⟩ | ⟨_, hlt⟩
        · exact absurd rfl hne
        · exact hlt
      have hy_val : (bisectReflSite4D μ₀ (shiftSite4D x μ₀) μ₀).val =
          2 * m - 2 - (x μ₀).val := bisectRefl_shift_val μ₀ hN x (by omega)
      have hsite : bisectReflSite4D μ₀
          (shiftSite4D (bisectReflSite4D μ₀ (shiftSite4D x μ₀)) μ₀) = x := by
        rw [shift_bisectReflSite4D_shift_eq, bisectReflSite4D_invol]
      have hp' : isPosLink4D μ₀ m
          (bisectReflSite4D μ₀
            (shiftSite4D (bisectReflSite4D μ₀ (shiftSite4D x μ₀)) μ₀), μ₀) := by
        rw [hsite]; exact hp
      have hval : glue xy (bisectReflSite4D μ₀ (shiftSite4D x μ₀), μ₀) =
          (xy.2 ⟨(bisectReflSite4D μ₀
            (shiftSite4D (bisectReflSite4D μ₀ (shiftSite4D x μ₀)) μ₀), μ₀), hp'⟩)⁻¹ :=
        glueHalfConf4D_of_neg_eq μ₀ hN xy (by omega) (by omega) hp'
      have harg : (⟨(bisectReflSite4D μ₀
            (shiftSite4D (bisectReflSite4D μ₀ (shiftSite4D x μ₀)) μ₀), μ₀), hp'⟩ :
            {e : Link4D N // isPosLink4D μ₀ m e}) = ⟨(x, μ₀), hp⟩ :=
        Subtype.ext (congrArg (fun s : Site4D N ↦ ((s, μ₀) : Link4D N)) hsite)
      have hb : bisectReflConf4D μ₀ (glue xy) (x, μ₀) =
          (glue xy (bisectReflSite4D μ₀ (shiftSite4D x μ₀), μ₀))⁻¹ := by
        unfold bisectReflConf4D
        exact ite_eq_left rfl
      change bisectReflConf4D μ₀ (glue xy) (x, μ₀) = xy.2 ⟨(x, μ₀), hp⟩
      rw [hb, hval, inv_inv, harg]
    · have hv : (x μ₀).val < m := by
        rcases hp with ⟨_, hlt⟩ | ⟨heq, _⟩
        · exact hlt
        · exact absurd heq hν
      have hz_val : (bisectReflSite4D μ₀ x μ₀).val = 2 * m - 1 - (x μ₀).val :=
        bisectRefl_val μ₀ hN x
      have hsite : bisectReflSite4D μ₀ (bisectReflSite4D μ₀ x) = x :=
        bisectReflSite4D_invol μ₀ x
      have hval : glue xy (bisectReflSite4D μ₀ x, ν) = xy.2 ⟨(x, ν), hp⟩ :=
        glueHalfConf4D_of_neg_ne μ₀ hN xy hν (by omega) hsite hp
      have hb : bisectReflConf4D μ₀ (glue xy) (x, ν) =
          glue xy (bisectReflSite4D μ₀ x, ν) := by
        unfold bisectReflConf4D
        exact ite_eq_right hν
      change bisectReflConf4D μ₀ (glue xy) (x, ν) = xy.2 ⟨(x, ν), hp⟩
      rw [hb, hval]
  -- Key identity: on `glue xy`, every crossing plaquette `p ∈ J` has
  -- `s (plaquetteHolonomy4D (glue xy) p) = s 1 - ∑ k, (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2
  -- (posLinkOfCross p)) k)²`
  -- The underlying link of `posLinkOfCross p`, on `Π` and on `Π'`
  have hposPi : ∀ (p : J), isCrossPlaqPi4D μ₀ m p.1 →
      (posLinkOfCross p).1 =
        (p.1.1, if p.1.2.1.1 = μ₀ then p.1.2.1.2 else p.1.2.1.1) :=
    fun p hp1 ↦ congrArg Subtype.val (dite_eq_left hp1)
  have hposPi' : ∀ (p : J), ¬ isCrossPlaqPi4D μ₀ m p.1 →
      (posLinkOfCross p).1 =
        (shiftSite4D p.1.1 μ₀, if p.1.2.1.1 = μ₀ then p.1.2.1.2 else p.1.2.1.1) :=
    fun p hp1 ↦ congrArg Subtype.val (dite_eq_right hp1)
  have hglue_cross : ∀ (xy : X × X) (p : J),
      s (plaquetteHolonomy4D (glue xy) p.1) =
        s 1 - ∑ k : Fin (2 * r),
          (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2 := by
    intro xy ⟨⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩, hpJ⟩
    change s (plaquetteHolonomy4D (glue xy) (x, ⟨(μ, ν), hlt⟩)) =
      s 1 - ∑ k : Fin (2 * r),
        (ι (xy.1 (posLinkOfCross ⟨(x, ⟨(μ, ν), hlt⟩), hpJ⟩)) k -
          ι (xy.2 (posLinkOfCross ⟨(x, ⟨(μ, ν), hlt⟩), hpJ⟩)) k) ^ 2
    have hne : μ ≠ ν := ne_of_lt hlt
    have hm1 : 1 ≤ m := by omega
    have hhol : plaquetteHolonomy4D (glue xy) (x, ⟨(μ, ν), hlt⟩) =
        glue xy (x, μ) * glue xy (shiftSite4D x μ, ν) * (glue xy (shiftSite4D x ν, μ))⁻¹ *
          (glue xy (x, ν))⁻¹ := rfl
    have hsh_ne : ∀ {a b : Fin 4}, a ≠ b → shiftSite4D x b a = x a := fun {a b} hab ↦
      Function.update_of_ne hab _ _
    by_cases hp1 : isCrossPlaqPi4D μ₀ m (x, ⟨(μ, ν), hlt⟩)
    · have hdir : μ = μ₀ ∨ ν = μ₀ := hp1.1
      have hxm : (x μ₀).val = m - 1 := hp1.2
      have hsh_val : (shiftSite4D x μ₀ μ₀).val = m := by
        simp only [shiftSite4D, Function.update_self]
        rw [zmod_add_one_val_lt _ (by omega)]; omega
      have hrefl_sh : bisectReflSite4D μ₀ (shiftSite4D x μ₀) = x := by
        funext α
        unfold bisectReflSite4D shiftSite4D
        by_cases hα : α = μ₀
        · subst hα
          simp only [↓reduceIte, Function.update_self]
          apply ZMod.val_injective
          rw [zmod_neg_sub_one_val, zmod_add_one_val_lt _ (by omega)]
          omega
        · simp only [hα, ↓reduceIte, Function.update_of_ne hα]
      rcases hdir with hμ | hν
      · have hμ' : μ₀ = μ := hμ.symm
        subst hμ'
        have hσ : ν ≠ μ₀ := hne.symm
        have hℓ : isPosLink4D μ₀ m (x, ν) := isPosLink4D_of_ne_lt hσ (by omega)
        have hposeq : posLinkOfCross ⟨(x, ⟨(μ₀, ν), hlt⟩), hpJ⟩ = ⟨(x, ν), hℓ⟩ :=
          Subtype.ext ((hposPi ⟨(x, ⟨(μ₀, ν), hlt⟩), hpJ⟩ hp1).trans (by
            change (x, if μ₀ = μ₀ then ν else μ₀) = (x, ν)
            rw [ite_eq_left rfl]))
        have hsh3 : (shiftSite4D x ν μ₀).val = m - 1 := by
          rw [hsh_ne hne]; exact hxm
        have h1 : glue xy (x, μ₀) = 1 := glueHalfConf4D_of_cross μ₀ hN xy (Or.inl hxm) hm1
        have h2 : glue xy (shiftSite4D x μ₀, ν) = xy.2 ⟨(x, ν), hℓ⟩ :=
          glueHalfConf4D_of_neg_ne μ₀ hN xy hσ (by omega) hrefl_sh hℓ
        have h3 : glue xy (shiftSite4D x ν, μ₀) = 1 :=
          glueHalfConf4D_of_cross μ₀ hN xy (Or.inl hsh3) hm1
        have h4 : glue xy (x, ν) = xy.1 ⟨(x, ν), hℓ⟩ := glueHalfConf4D_of_pos μ₀ hN xy hℓ
        have hH : plaquetteHolonomy4D (glue xy) (x, ⟨(μ₀, ν), hlt⟩) =
            xy.2 ⟨(x, ν), hℓ⟩ * (xy.1 ⟨(x, ν), hℓ⟩)⁻¹ := by
          rw [hhol, h1, h2, h3, h4]
          group
        rw [hposeq, hH]
        exact hι_eq _ _
      · have hν' : μ₀ = ν := hν.symm
        subst hν'
        have hσ : μ ≠ μ₀ := hne
        have hℓ : isPosLink4D μ₀ m (x, μ) := isPosLink4D_of_ne_lt hσ (by omega)
        have hposeq : posLinkOfCross ⟨(x, ⟨(μ, μ₀), hlt⟩), hpJ⟩ = ⟨(x, μ), hℓ⟩ :=
          Subtype.ext ((hposPi ⟨(x, ⟨(μ, μ₀), hlt⟩), hpJ⟩ hp1).trans (by
            change (x, if μ = μ₀ then μ₀ else μ) = (x, μ)
            rw [ite_eq_right hσ]))
        have hsh2 : (shiftSite4D x μ μ₀).val = m - 1 := by
          rw [hsh_ne hσ.symm]; exact hxm
        have h1 : glue xy (x, μ) = xy.1 ⟨(x, μ), hℓ⟩ := glueHalfConf4D_of_pos μ₀ hN xy hℓ
        have h2 : glue xy (shiftSite4D x μ, μ₀) = 1 :=
          glueHalfConf4D_of_cross μ₀ hN xy (Or.inl hsh2) hm1
        have h3 : glue xy (shiftSite4D x μ₀, μ) = xy.2 ⟨(x, μ), hℓ⟩ :=
          glueHalfConf4D_of_neg_ne μ₀ hN xy hσ (by omega) hrefl_sh hℓ
        have h4 : glue xy (x, μ₀) = 1 := glueHalfConf4D_of_cross μ₀ hN xy (Or.inl hxm) hm1
        have hH : plaquetteHolonomy4D (glue xy) (x, ⟨(μ, μ₀), hlt⟩) =
            (xy.2 ⟨(x, μ), hℓ⟩ * (xy.1 ⟨(x, μ), hℓ⟩)⁻¹)⁻¹ := by
          rw [hhol, h1, h2, h3, h4]
          group
        rw [hposeq, hH, hs_inv]
        exact hι_eq _ _
    · have hp2 : isCrossPlaqPiPrime4D μ₀ m (x, ⟨(μ, ν), hlt⟩) := hpJ.resolve_left hp1
      have hdir : μ = μ₀ ∨ ν = μ₀ := hp2.1
      have hxtop : (x μ₀).val = 2 * m - 1 := hp2.2
      have hsh_val : (shiftSite4D x μ₀ μ₀).val = 0 := by
        simp only [shiftSite4D, Function.update_self]
        exact zmod_add_one_val_top _ (by omega)
      have hrefl_x : bisectReflSite4D μ₀ x = shiftSite4D x μ₀ := by
        funext α
        unfold bisectReflSite4D shiftSite4D
        by_cases hα : α = μ₀
        · subst hα
          simp only [↓reduceIte, Function.update_self]
          apply ZMod.val_injective
          rw [zmod_neg_sub_one_val, zmod_add_one_val_top _ (by omega)]
          omega
        · simp only [hα, ↓reduceIte, Function.update_of_ne hα]
      rcases hdir with hμ | hν
      · have hμ' : μ₀ = μ := hμ.symm
        subst hμ'
        have hσ : ν ≠ μ₀ := hne.symm
        have hℓ : isPosLink4D μ₀ m (shiftSite4D x μ₀, ν) :=
          isPosLink4D_of_ne_lt hσ (by omega)
        have hposeq : posLinkOfCross ⟨(x, ⟨(μ₀, ν), hlt⟩), hpJ⟩ =
            ⟨(shiftSite4D x μ₀, ν), hℓ⟩ :=
          Subtype.ext ((hposPi' ⟨(x, ⟨(μ₀, ν), hlt⟩), hpJ⟩ hp1).trans (by
            change (shiftSite4D x μ₀, if μ₀ = μ₀ then ν else μ₀) = (shiftSite4D x μ₀, ν)
            rw [ite_eq_left rfl]))
        have hsh3 : (shiftSite4D x ν μ₀).val = 2 * m - 1 := by
          rw [hsh_ne hne]; exact hxtop
        have h1 : glue xy (x, μ₀) = 1 := glueHalfConf4D_of_cross μ₀ hN xy (Or.inr hxtop) hm1
        have h2 : glue xy (shiftSite4D x μ₀, ν) = xy.1 ⟨(shiftSite4D x μ₀, ν), hℓ⟩ :=
          glueHalfConf4D_of_pos μ₀ hN xy hℓ
        have h3 : glue xy (shiftSite4D x ν, μ₀) = 1 :=
          glueHalfConf4D_of_cross μ₀ hN xy (Or.inr hsh3) hm1
        have h4 : glue xy (x, ν) = xy.2 ⟨(shiftSite4D x μ₀, ν), hℓ⟩ :=
          glueHalfConf4D_of_neg_ne μ₀ hN xy hσ (by omega) hrefl_x hℓ
        have hH : plaquetteHolonomy4D (glue xy) (x, ⟨(μ₀, ν), hlt⟩) =
            (xy.2 ⟨(shiftSite4D x μ₀, ν), hℓ⟩ *
              (xy.1 ⟨(shiftSite4D x μ₀, ν), hℓ⟩)⁻¹)⁻¹ := by
          rw [hhol, h1, h2, h3, h4]
          group
        rw [hposeq, hH, hs_inv]
        exact hι_eq _ _
      · have hν' : μ₀ = ν := hν.symm
        subst hν'
        have hσ : μ ≠ μ₀ := hne
        have hℓ : isPosLink4D μ₀ m (shiftSite4D x μ₀, μ) :=
          isPosLink4D_of_ne_lt hσ (by omega)
        have hposeq : posLinkOfCross ⟨(x, ⟨(μ, μ₀), hlt⟩), hpJ⟩ =
            ⟨(shiftSite4D x μ₀, μ), hℓ⟩ :=
          Subtype.ext ((hposPi' ⟨(x, ⟨(μ, μ₀), hlt⟩), hpJ⟩ hp1).trans (by
            change (shiftSite4D x μ₀, if μ = μ₀ then μ₀ else μ) = (shiftSite4D x μ₀, μ)
            rw [ite_eq_right hσ]))
        have hsh2 : (shiftSite4D x μ μ₀).val = 2 * m - 1 := by
          rw [hsh_ne hσ.symm]; exact hxtop
        have h1 : glue xy (x, μ) = xy.2 ⟨(shiftSite4D x μ₀, μ), hℓ⟩ :=
          glueHalfConf4D_of_neg_ne μ₀ hN xy hσ (by omega) hrefl_x hℓ
        have h2 : glue xy (shiftSite4D x μ, μ₀) = 1 :=
          glueHalfConf4D_of_cross μ₀ hN xy (Or.inr hsh2) hm1
        have h3 : glue xy (shiftSite4D x μ₀, μ) = xy.1 ⟨(shiftSite4D x μ₀, μ), hℓ⟩ :=
          glueHalfConf4D_of_pos μ₀ hN xy hℓ
        have h4 : glue xy (x, μ₀) = 1 := glueHalfConf4D_of_cross μ₀ hN xy (Or.inr hxtop) hm1
        have hH : plaquetteHolonomy4D (glue xy) (x, ⟨(μ, μ₀), hlt⟩) =
            xy.2 ⟨(shiftSite4D x μ₀, μ), hℓ⟩ *
              (xy.1 ⟨(shiftSite4D x μ₀, μ), hℓ⟩)⁻¹ := by
          rw [hhol, h1, h2, h3, h4]
          group
        rw [hposeq, hH]
        exact hι_eq _ _
  -- Apply `integral_linkHaar4D_eq_halfProd` to both numerator and denominator
  let Φ_den : (Link4D N → G) → ℝ := fun U ↦
    W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
      Real.exp (∑ p : Plaquette4D N,
        if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
          c p * s (plaquetteHolonomy4D U p)
        else 0)
  let Φ_num : (Link4D N → G) → ℝ := fun U ↦
    Φ_den U *
      Real.exp (∑ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
        θ p * (c p * (s 1 - s (plaquetteHolonomy4D U p))))
  have hcont_bisect : Continuous (bisectReflConf4D (N := N) (G := G) μ₀) := by
    refine continuous_pi fun e ↦ ?_
    unfold bisectReflConf4D
    split_ifs
    · exact continuous_inv.comp (continuous_apply _)
    · exact continuous_apply _
  have hΦ_den_cont : Continuous Φ_den := by
    have h1 : Continuous (fun U : Link4D N → G ↦ W_half (fun e ↦ U e.1)) :=
      hW_cont.comp (continuous_pi fun e ↦ continuous_apply e.1)
    have h2 : Continuous (fun U : Link4D N → G ↦ W_half (fun e ↦ bisectReflConf4D μ₀ U e.1)) :=
      hW_cont.comp (continuous_pi fun e ↦ (continuous_apply e.1).comp hcont_bisect)
    have h3 : Continuous (fun U : Link4D N → G ↦ Real.exp (∑ p : Plaquette4D N,
        if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
          c p * s (plaquetteHolonomy4D U p)
        else 0)) :=
      Real.continuous_exp.comp (continuous_finsetSum _ fun p _ ↦ by
        split_ifs
        · exact continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p))
        · exact continuous_const)
    exact (h1.mul h2).mul h3
  have hΦ_num_cont : Continuous Φ_num :=
    hΦ_den_cont.mul (Real.continuous_exp.comp (continuous_finsetSum _ fun p _ ↦
      continuous_const.mul (continuous_const.mul
        (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))))))
  have hΦ_num_gauge : ∀ (g : Site4D N → G) (U : Link4D N → G),
      Φ_num (gaugeTransform4D g U) = Φ_num U := by
    intro g U
    simp only [Φ_num, Φ_den]
    rw [hWeight_gauge g U]
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have hden_eq := integral_linkHaar4D_eq_halfProd μ₀ hN hm Φ_den hΦ_den_cont hWeight_gauge
  have hnum_eq := integral_linkHaar4D_eq_halfProd μ₀ hN hm Φ_num hΦ_num_cont hΦ_num_gauge
  set C₀ : ℝ := Real.exp (∑ p : J, c p.1 * s 1)
  have hC₀_pos : 0 < C₀ := Real.exp_pos _
  let θJ : J → ℝ := fun p ↦ if isCrossPlaqPi4D μ₀ m p.1 then θ p.1 else 0
  have hden_re : ∀ xy : X × X,
      Φ_den (glue xy) =
        C₀ * (W_half xy.1 * W_half xy.2 *
          Real.exp (-∑ p : J, c p.1 * ∑ k : Fin (2 * r),
            (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2)) := by
    intro xy
    simp only [Φ_den, hglue_pos, hglue_neg, C₀]
    have hsum_J : (∑ p : Plaquette4D N,
        if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
          c p * s (plaquetteHolonomy4D (glue xy) p)
        else 0) =
        (∑ p : J, c p.1 * s 1) +
        (-∑ p : J, c p.1 * ∑ k : Fin (2 * r),
          (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2) := by
      have hfilter : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦
            isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p),
            c p * s (plaquetteHolonomy4D (glue xy) p)) =
          ∑ p : J, c p.1 * s (plaquetteHolonomy4D (glue xy) p.1) :=
        Finset.sum_subtype (Finset.univ.filter _)
          (fun p ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun p ↦ c p * s (plaquetteHolonomy4D (glue xy) p))
      rw [← Finset.sum_filter]
      refine hfilter.trans ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hglue_cross xy p]
      ring
    rw [hsum_J, Real.exp_add]
    ring
  have hnum_re : ∀ xy : X × X,
      Φ_num (glue xy) =
        C₀ * (W_half xy.1 * W_half xy.2 *
          Real.exp (-∑ p : J, c p.1 * ∑ k : Fin (2 * r),
            (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2) *
          Real.exp (∑ p : J, θJ p * (c p.1 * ∑ k : Fin (2 * r),
            (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2))) := by
    intro xy
    simp only [Φ_num, hden_re]
    have hsum_θ : (∑ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
        θ p * (c p * (s 1 - s (plaquetteHolonomy4D (glue xy) p)))) =
        ∑ p : J, θJ p * (c p.1 * ∑ k : Fin (2 * r),
          (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2) := by
      have hsub : Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m) =
          (Finset.univ.filter (fun p : Plaquette4D N ↦
            isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p)).filter
            (isCrossPlaqPi4D (N := N) μ₀ m) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨Or.inl h, h⟩, fun h ↦ h.2⟩
      have hfilterθ : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦
            isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p),
            if isCrossPlaqPi4D μ₀ m p then
              θ p * (c p * (s 1 - s (plaquetteHolonomy4D (glue xy) p))) else 0) =
          ∑ p : J, if isCrossPlaqPi4D μ₀ m p.1 then
              θ p.1 * (c p.1 * (s 1 - s (plaquetteHolonomy4D (glue xy) p.1))) else 0 :=
        Finset.sum_subtype (Finset.univ.filter _)
          (fun p ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun p ↦ if isCrossPlaqPi4D μ₀ m p then
              θ p * (c p * (s 1 - s (plaquetteHolonomy4D (glue xy) p))) else 0)
      rw [hsub, Finset.sum_filter]
      refine hfilterθ.trans ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [θJ]
      split_ifs
      · rw [hglue_cross xy p]; ring
      · simp
    rw [hsum_θ]
    ring
  have hden_pull : ∫ U : Link4D N → G, Φ_den U ∂(linkHaar4D G N) =
      C₀ * ∫ xy : X × X,
        W_half xy.1 * W_half xy.2 *
          Real.exp (-∑ p : J, c p.1 * ∑ k : Fin (2 * r),
            (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2)
        ∂(μ_p.prod μ_p) := by
    rw [hden_eq, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hden_re)
  have hnum_pull : ∫ U : Link4D N → G, Φ_num U ∂(linkHaar4D G N) =
      C₀ * ∫ xy : X × X,
        W_half xy.1 * W_half xy.2 *
          Real.exp (-∑ p : J, c p.1 * ∑ k : Fin (2 * r),
            (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2) *
          Real.exp (∑ p : J, θJ p * (c p.1 * ∑ k : Fin (2 * r),
            (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2))
        ∂(μ_p.prod μ_p) := by
    rw [hnum_eq, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hnum_re)
  change (∫ U, Φ_num U ∂(linkHaar4D G N)) / (∫ U, Φ_den U ∂(linkHaar4D G N)) ≤ _
  rw [hnum_pull, hden_pull, mul_div_mul_left _ _ hC₀_pos.ne']
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hW_cont.continuousOn
  have hWM : ∀ x : X, |W_half x| ≤ W_half x_max := fun x ↦ by
    rw [abs_of_nonneg (hW_nn x)]
    exact hx_max (Set.mem_univ x)
  have hZ0_pos : 0 < ∫ xy : X × X,
      W_half xy.1 * W_half xy.2 *
        Real.exp (-∑ p : J, c p.1 * ∑ k : Fin (2 * r),
          (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2)
      ∂(μ_p.prod μ_p) := by
    have hZ0' : 0 < C₀ * ∫ xy : X × X,
        W_half xy.1 * W_half xy.2 *
          Real.exp (-∑ p : J, c p.1 * ∑ k : Fin (2 * r),
            (ι (xy.1 (posLinkOfCross p)) k - ι (xy.2 (posLinkOfCross p)) k) ^ 2)
        ∂(μ_p.prod μ_p) := by
      rw [← hden_pull]; exact hZ0
    exact pos_of_mul_pos_right hZ0' hC₀_pos.le
  have hθJ0 : ∀ p : J, 0 ≤ θJ p := fun p ↦ by
    simp only [θJ]; split_ifs with h; exacts [hθ0 p.1 h, le_rfl]
  have hθJ1 : ∀ p : J, θJ p < 1 := fun p ↦ by
    simp only [θJ]; split_ifs with h; exacts [hθ1 p.1 h, zero_lt_one]
  have hgd := reflectionPlane_vector_gaussian_domination_4D r μ_p
    (fun p : J ↦ c p.1) (fun p ↦ hc p.1)
    W_half hW_cont.measurable hW_nn hWM
    (fun p x k ↦ ι (x (posLinkOfCross p)) k)
    (fun p k ↦ ((hι k).comp (continuous_apply (posLinkOfCross p))).measurable)
    hZ0_pos θJ hθJ0 hθJ1
  have hprod_rhs : ∏ p : J, ((1 - θJ p) ^ r)⁻¹ =
      ∏ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m), ((1 - θ p) ^ r)⁻¹ := by
    have hsub : Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m) =
        (Finset.univ.filter (fun p : Plaquette4D N ↦
          isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p)).filter
          (isCrossPlaqPi4D (N := N) μ₀ m) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨Or.inl h, h⟩, fun h ↦ h.2⟩
    have hfilterP : (∏ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦
          isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p),
          if isCrossPlaqPi4D μ₀ m p then ((1 - θ p) ^ r)⁻¹ else 1) =
        ∏ p : J, if isCrossPlaqPi4D μ₀ m p.1 then ((1 - θ p.1) ^ r)⁻¹ else 1 :=
      Finset.prod_subtype (Finset.univ.filter _)
        (fun p ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun p ↦ if isCrossPlaqPi4D μ₀ m p then ((1 - θ p) ^ r)⁻¹ else 1)
    rw [hsub, Finset.prod_filter]
    refine Eq.trans ?_ hfilterP.symm
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [θJ]
    split_ifs <;> simp
  rwa [hprod_rhs] at hgd

/-- Exact 4-real-dimensional unit-quaternion embedding `SU2Group → Fin 4 → ℝ`
    (`q(U) = (Re U₀₀, Im U₀₀, Re U₁₀, Im U₁₀)`), yielding the sharp exponent `(1 - θ)^{-2}`
    (half the naive `ℂ^{2×2} ≅ ℝ^8` exponent `(1 - θ)^{-4}`). -/
def su2QuatEmbed (u : SU2Group) : Fin 4 → ℝ :=
  ![(u.1.1 0 0).re, (u.1.1 0 0).im, (u.1.1 1 0).re, (u.1.1 1 0).im]

private lemma su2_entries_of_mem (u : SU2Group) :
    u.1.1 1 1 = (starRingEnd ℂ) (u.1.1 0 0) ∧
      u.1.1 0 1 = -((starRingEnd ℂ) (u.1.1 1 0)) ∧
      Complex.normSq (u.1.1 0 0) + Complex.normSq (u.1.1 1 0) = 1 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := u.1.1
  set a : ℂ := M 0 0
  set c : ℂ := M 0 1
  set b : ℂ := M 1 0
  set d : ℂ := M 1 1
  have hu : star M * M = 1 := (Unitary.mem_iff.mp u.1.2).1
  have h00 := congrFun (congrFun hu 0) 0
  have h01 := congrFun (congrFun hu 0) 1
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.one_apply_eq] at h00 h01
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  simp only [Matrix.one_apply_ne h01_ne] at h01
  change (starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b = 1 at h00
  change (starRingEnd ℂ) a * c + (starRingEnd ℂ) b * d = 0 at h01
  have hdet : a * d - c * b = 1 := by
    have hd0 : M.det = 1 := u.2
    rwa [Matrix.det_fin_two] at hd0
  have hd_eq : d = (starRingEnd ℂ) a := by
    linear_combination -d * h00 + (starRingEnd ℂ) a * hdet + b * h01
  have hc_eq : c = -(starRingEnd ℂ) b := by
    linear_combination -c * h00 + a * h01 - (starRingEnd ℂ) b * hdet
  have hnorm : Complex.normSq a + Complex.normSq b = 1 := by
    have hre := congrArg Complex.re h00
    have hmul : ∀ z : ℂ, ((starRingEnd ℂ) z * z).re = Complex.normSq z := fun z ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [Complex.add_re, hmul, hmul, Complex.one_re] at hre
    exact hre
  exact ⟨hd_eq, hc_eq, hnorm⟩

private lemma su2QuatEmbed_norm_sq (u : SU2Group) :
    ∑ k : Fin 4, (su2QuatEmbed u k) ^ 2 = 1 := by
  have hnorm := (su2_entries_of_mem u).2.2
  rw [Fin.sum_univ_four]
  simp only [su2QuatEmbed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [Complex.normSq_apply, Complex.normSq_apply] at hnorm
  linarith

private lemma su2QuatEmbed_dist_sq_eq (A B : SU2Group) :
    charPlaq SU2Group su2FundRep (B * A⁻¹) =
      charPlaq SU2Group su2FundRep 1 - ∑ k : Fin 4, (su2QuatEmbed A k - su2QuatEmbed B k) ^ 2 := by
  have ⟨hA11, hA01, hAnorm⟩ := su2_entries_of_mem A
  have ⟨hB11, hB01, hBnorm⟩ := su2_entries_of_mem B
  have htr1 : charPlaq SU2Group su2FundRep 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  have htrBA : charPlaq SU2Group su2FundRep (B * A⁻¹) =
      2 * ((A.1.1 0 0).re * (B.1.1 0 0).re + (A.1.1 0 0).im * (B.1.1 0 0).im +
        (A.1.1 1 0).re * (B.1.1 1 0).re + (A.1.1 1 0).im * (B.1.1 1 0).im) := by
    unfold charPlaq ContUnitaryRep.char
    rw [su2FundRep.ρ_mul, ρ_inv_eq_conjTranspose SU2Group su2FundRep A]
    change (Matrix.trace (B.1.1 * A.1.1ᴴ)).re = _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.star_def, hA11, hA01, hB11, hB01, Complex.add_re,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [htr1, htrBA, Fin.sum_univ_four]
  simp only [su2QuatEmbed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [Complex.normSq_apply, Complex.normSq_apply] at hAnorm hBnorm
  linarith

private lemma continuous_su2QuatEmbed (k : Fin 4) :
    Continuous (fun u : SU2Group ↦ su2QuatEmbed u k) := by
  have hmat : Continuous (fun u : SU2Group ↦ (u.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  fin_cases k
  · exact Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hmat))
  · exact Complex.continuous_im.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hmat))
  · exact Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 1).comp hmat))
  · exact Complex.continuous_im.comp ((continuous_apply 0).comp ((continuous_apply 1).comp hmat))

/-- **GD2a (`su2_gaussian_domination_layer_mgf_4D`, `THEOREM GD`, `Reading Log §§62.58(1),
    62.59(2)`):**
    On any 4D periodic torus `N : Fin 4 → ℕ` with even side `N μ₀ = 2 * m` (`2 ≤ m`), for any
    non-negative continuous half-weight `W_half` whose mirror product with fundamental crossing
    couplings `c p ≥ 0` is gauge-invariant (`§62.59 (2)` scope — covering standard Wilson,
    plaquette-dependent couplings, and removed plaquettes `c p = 0`), and any `0 ≤ θ p < 1` on
    `C(Π)`, the joint moment generating function satisfies
    `E[exp (∑_{p ∈ C(Π)} θ p * c p * (2 - Re Tr U_p))] ≤ ∏_{p ∈ C(Π)} ((1 - θ p) ^ 2)⁻¹`. -/
theorem su2_gaussian_domination_layer_mgf_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m)
    (W_half : ({e : Link4D N // isPosLink4D μ₀ m e} → SU2Group) → ℝ)
    (hW_cont : Continuous W_half) (hW_nn : ∀ U, 0 ≤ W_half U)
    (c : Plaquette4D N → ℝ) (hc : ∀ p, 0 ≤ c p)
    (hWeight_gauge : ∀ (g : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      W_half (fun e ↦ gaugeTransform4D g U e.1) *
        W_half (fun e ↦ bisectReflConf4D μ₀ (gaugeTransform4D g U) e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c p * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (gaugeTransform4D g U) p)
          else 0) =
      W_half (fun e ↦ U e.1) *
        W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c p * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
          else 0))
    (hZ0 : 0 < ∫ U : Link4D N → SU2Group,
      W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c p * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
          else 0) ∂(linkHaar4D SU2Group N))
    (θ : Plaquette4D N → ℝ)
    (hθ0 : ∀ p, isCrossPlaqPi4D μ₀ m p → 0 ≤ θ p)
    (hθ1 : ∀ p, isCrossPlaqPi4D μ₀ m p → θ p < 1) :
    (∫ U : Link4D N → SU2Group,
        W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
          Real.exp (∑ p : Plaquette4D N,
            if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
              c p * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
            else 0) *
          Real.exp (∑ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
            θ p * (c p * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))
        ∂(linkHaar4D SU2Group N)) /
      (∫ U : Link4D N → SU2Group,
        W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
          Real.exp (∑ p : Plaquette4D N,
            if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
              c p * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)
            else 0)
        ∂(linkHaar4D SU2Group N)) ≤
      ∏ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m), ((1 - θ p) ^ 2)⁻¹ := by
  have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  have hbase := periodic4D_gaussian_domination_of_embedding μ₀ hN hm
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep)
    (r := 2) su2QuatEmbed continuous_su2QuatEmbed su2QuatEmbed_dist_sq_eq
    W_half hW_cont hW_nn c hc hWeight_gauge (charPlaq_conj SU2Group su2FundRep)
    hZ0 θ hθ0 hθ1
  simpa only [h1] using hbase

/-- Helper: splitting standard 4D Wilson Boltzmann weight (with optional modified crossing
    couplings `c_cross : Plaquette4D N → ℝ`) into mirror-symmetric positive/negative half
    weights plus crossing plaquettes along axis `μ₀`. -/
private def isPosPlaq4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ)
    (p : Plaquette4D N) : Prop :=
  ¬ isCrossPlaqPi4D μ₀ m p ∧ ¬ isCrossPlaqPiPrime4D μ₀ m p ∧ (p.1 μ₀).val < m

private instance decIsPosPlaq4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) (m : ℕ) :
    DecidablePred (isPosPlaq4D (N := N) μ₀ m) := fun p ↦ by
  unfold isPosPlaq4D; infer_instance

private lemma posPlaq_links_in_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) {m : ℕ}
    (hN : N μ₀ = 2 * m) {p : Plaquette4D N} (hp : isPosPlaq4D μ₀ m p) :
    isPosLink4D μ₀ m (p.1, p.2.1.1) ∧
    isPosLink4D μ₀ m (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∧
    isPosLink4D μ₀ m (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∧
    isPosLink4D μ₀ m (p.1, p.2.1.2) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have hnc1 : ¬ isCrossPlaqPi4D μ₀ m (x, ⟨(μ, ν), hlt⟩) := hp.1
  have hxm : (x μ₀).val < m := hp.2.2
  change isPosLink4D μ₀ m (x, μ) ∧ isPosLink4D μ₀ m (shiftSite4D x μ, ν) ∧
    isPosLink4D μ₀ m (shiftSite4D x ν, μ) ∧ isPosLink4D μ₀ m (x, ν)
  have hsh_ne : ∀ {a b : Fin 4}, a ≠ b → (shiftSite4D x b a).val = (x a).val :=
    fun {a b} hab ↦ congrArg ZMod.val (Function.update_of_ne hab _ _)
  by_cases hμ : μ = μ₀
  · have hμ' : μ₀ = μ := hμ.symm
    subst hμ'
    have hν : ν ≠ μ₀ := hne.symm
    have hlt1 : (x μ₀).val + 1 < m := by
      have hne_m : (x μ₀).val ≠ m - 1 := fun h ↦ hnc1 ⟨Or.inl rfl, h⟩
      omega
    have hsh_self : (shiftSite4D x μ₀ μ₀).val = (x μ₀).val + 1 := by
      simp only [shiftSite4D, Function.update_self]
      exact zmod_add_one_val_lt _ (by omega)
    have hsh_ν : (shiftSite4D x ν μ₀).val = (x μ₀).val := hsh_ne hne
    exact ⟨isPosLink4D_of_eq_lt hlt1, isPosLink4D_of_ne_lt hν (by omega),
      isPosLink4D_of_eq_lt (by omega), isPosLink4D_of_ne_lt hν hxm⟩
  · by_cases hν : ν = μ₀
    · have hν' : μ₀ = ν := hν.symm
      subst hν'
      have hlt1 : (x μ₀).val + 1 < m := by
        have hne_m : (x μ₀).val ≠ m - 1 := fun h ↦ hnc1 ⟨Or.inr rfl, h⟩
        omega
      have hsh_self : (shiftSite4D x μ₀ μ₀).val = (x μ₀).val + 1 := by
        simp only [shiftSite4D, Function.update_self]
        exact zmod_add_one_val_lt _ (by omega)
      have hsh_μ : (shiftSite4D x μ μ₀).val = (x μ₀).val := hsh_ne (Ne.symm hμ)
      exact ⟨isPosLink4D_of_ne_lt hμ hxm, isPosLink4D_of_eq_lt (by omega),
        isPosLink4D_of_ne_lt hμ (by omega), isPosLink4D_of_eq_lt hlt1⟩
    · have hsh_μ : (shiftSite4D x μ μ₀).val = (x μ₀).val := hsh_ne (Ne.symm hμ)
      have hsh_ν : (shiftSite4D x ν μ₀).val = (x μ₀).val := hsh_ne (Ne.symm hν)
      exact ⟨isPosLink4D_of_ne_lt hμ hxm, isPosLink4D_of_ne_lt hν (by omega),
        isPosLink4D_of_ne_lt hμ (by omega), isPosLink4D_of_ne_lt hν hxm⟩

/-- Extension of a positive-half link configuration by `1` outside `PosLink`. -/
private def extPosLink4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [One G]
    (μ₀ : Fin 4) (m : ℕ) (Upos : {e : Link4D N // isPosLink4D μ₀ m e} → G) : Link4D N → G :=
  fun e ↦ if h : isPosLink4D μ₀ m e then Upos ⟨e, h⟩ else 1

private lemma wilson_half_product_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m)
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (c_cross : Plaquette4D N → ℝ) (U : Link4D N → G) :
    let W_half : ({e : Link4D N // isPosLink4D μ₀ m e} → G) → ℝ := fun Upos ↦
      Real.exp (β * ∑ p ∈ Finset.univ.filter (isPosPlaq4D (N := N) μ₀ m),
        s (plaquetteHolonomy4D (extPosLink4D μ₀ m Upos) p))
    W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
      Real.exp (∑ p : Plaquette4D N,
        if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
          c_cross p * s (plaquetteHolonomy4D U p)
        else 0) =
    Real.exp (∑ p : Plaquette4D N,
      (if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then c_cross p else β) *
        s (plaquetteHolonomy4D U p)) := by
  intro W_half
  have hpos_hol : ∀ (V : Link4D N → G) (p : Plaquette4D N), isPosPlaq4D μ₀ m p →
      plaquetteHolonomy4D (extPosLink4D μ₀ m (fun e ↦ V e.1)) p = plaquetteHolonomy4D V p := by
    intro V p hp
    have ⟨h1, h2, h3, h4⟩ := posPlaq_links_in_pos μ₀ hN hp
    simp only [plaquetteHolonomy4D, extPosLink4D, h1, h2, h3, h4, ↓reduceDIte]
  -- Mirror bijection between positive-half plaquettes and negative-half plaquettes
  let isNegPlaq : Plaquette4D N → Prop := fun p ↦
    ¬ isCrossPlaqPi4D μ₀ m p ∧ ¬ isCrossPlaqPiPrime4D μ₀ m p ∧ m ≤ (p.1 μ₀).val
  let mirrorPlaq : Plaquette4D N → Plaquette4D N := fun p ↦
    if p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀ then
      (bisectReflSite4D μ₀ (shiftSite4D p.1 μ₀), p.2)
    else
      (bisectReflSite4D μ₀ p.1, p.2)
  have hmirror_s : ∀ p : Plaquette4D N,
      s (plaquetteHolonomy4D (bisectReflConf4D μ₀ U) p) =
        s (plaquetteHolonomy4D U (mirrorPlaq p)) := by
    intro ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    have hne : μ ≠ ν := ne_of_lt hlt
    have hV_ax : ∀ y : Site4D N, bisectReflConf4D μ₀ U (y, μ₀) =
        (U (bisectReflSite4D μ₀ (shiftSite4D y μ₀), μ₀))⁻¹ := fun y ↦ by
      unfold bisectReflConf4D
      exact ite_eq_left rfl
    have hV_ne : ∀ (y : Site4D N) {σ : Fin 4}, σ ≠ μ₀ → bisectReflConf4D μ₀ U (y, σ) =
        U (bisectReflSite4D μ₀ y, σ) := fun y {σ} hσ ↦ by
      unfold bisectReflConf4D
      exact ite_eq_right hσ
    have hhol : ∀ (V : Link4D N → G) (y : Site4D N),
        plaquetteHolonomy4D V (y, ⟨(μ, ν), hlt⟩) =
          V (y, μ) * V (shiftSite4D y μ, ν) * (V (shiftSite4D y ν, μ))⁻¹ * (V (y, ν))⁻¹ :=
      fun _ _ ↦ rfl
    have hcyc1 : ∀ a b c d : G, s (a⁻¹ * b * c * d⁻¹) = s (a * d * c⁻¹ * b⁻¹) :=
      fun a b c d ↦ by
        have h : a⁻¹ * b * c * d⁻¹ = a⁻¹ * (a * d * c⁻¹ * b⁻¹)⁻¹ * a⁻¹⁻¹ := by group
        rw [h, hs_conj, hs_inv]
    have hcyc2 : ∀ a b c d : G, s (a * b⁻¹ * c⁻¹ * d) = s (c * b * a⁻¹ * d⁻¹) :=
      fun a b c d ↦ by
        have h : a * b⁻¹ * c⁻¹ * d = d⁻¹ * (c * b * a⁻¹ * d⁻¹)⁻¹ * d⁻¹⁻¹ := by group
        rw [h, hs_conj, hs_inv]
    have e1 : shiftSite4D (bisectReflSite4D μ₀ (shiftSite4D x μ₀)) μ₀ =
        bisectReflSite4D μ₀ x := shift_bisectReflSite4D_shift_eq μ₀ x
    change s (plaquetteHolonomy4D (bisectReflConf4D μ₀ U) (x, ⟨(μ, ν), hlt⟩)) =
      s (plaquetteHolonomy4D U (mirrorPlaq (x, ⟨(μ, ν), hlt⟩)))
    by_cases hμ : μ = μ₀
    · have hμ' : μ₀ = μ := hμ.symm
      subst hμ'
      have hν : ν ≠ μ₀ := hne.symm
      have hmir : mirrorPlaq (x, ⟨(μ₀, ν), hlt⟩) =
          (bisectReflSite4D μ₀ (shiftSite4D x μ₀), ⟨(μ₀, ν), hlt⟩) := ite_eq_left (Or.inl rfl)
      have e2 : shiftSite4D (bisectReflSite4D μ₀ (shiftSite4D x μ₀)) ν =
          bisectReflSite4D μ₀ (shiftSite4D (shiftSite4D x ν) μ₀) := by
        rw [← bisectReflSite4D_shift_ne hν, shiftSite4D_comm x hne]
      rw [hmir, hhol, hhol, hV_ax, hV_ax, hV_ne _ hν, hV_ne _ hν, inv_inv, e1, e2]
      exact hcyc1 _ _ _ _
    · by_cases hν : ν = μ₀
      · have hν' : μ₀ = ν := hν.symm
        subst hν'
        have hmir : mirrorPlaq (x, ⟨(μ, μ₀), hlt⟩) =
            (bisectReflSite4D μ₀ (shiftSite4D x μ₀), ⟨(μ, μ₀), hlt⟩) := ite_eq_left (Or.inr rfl)
        have e2 : shiftSite4D (bisectReflSite4D μ₀ (shiftSite4D x μ₀)) μ =
            bisectReflSite4D μ₀ (shiftSite4D (shiftSite4D x μ) μ₀) := by
          rw [← bisectReflSite4D_shift_ne hμ, shiftSite4D_comm x (Ne.symm hμ)]
        rw [hmir, hhol, hhol, hV_ax, hV_ax, hV_ne _ hμ, hV_ne _ hμ, inv_inv, e1, e2]
        exact hcyc2 _ _ _ _
      · have hmir : mirrorPlaq (x, ⟨(μ, ν), hlt⟩) =
            (bisectReflSite4D μ₀ x, ⟨(μ, ν), hlt⟩) := ite_eq_right (fun h ↦ h.elim hμ hν)
        rw [hmir, hhol, hhol, hV_ne _ hμ, hV_ne _ hμ, hV_ne _ hν, hV_ne _ hν,
          bisectReflSite4D_shift_ne hμ x, bisectReflSite4D_shift_ne hν x]
  have hmirror_invol : ∀ p : Plaquette4D N, mirrorPlaq (mirrorPlaq p) = p := by
    intro ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    unfold mirrorPlaq
    split_ifs
    · simp only [shift_bisectReflSite4D_shift_eq, bisectReflSite4D_invol]
    · simp only [bisectReflSite4D_invol]
  have hmirror_neg : ∀ p : Plaquette4D N, isPosPlaq4D μ₀ m p ↔ isNegPlaq (mirrorPlaq p) := by
    intro ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    have hxt : (x μ₀).val < 2 * m := by rw [← hN]; exact ZMod.val_lt _
    unfold isPosPlaq4D isNegPlaq mirrorPlaq isCrossPlaqPi4D isCrossPlaqPiPrime4D
    by_cases hor : μ = μ₀ ∨ ν = μ₀
    · simp only [hor, ↓reduceIte, true_and]
      constructor
      · intro ⟨h1, h2, h3⟩
        have hval : (bisectReflSite4D μ₀ (shiftSite4D x μ₀) μ₀).val = 2 * m - 2 - (x μ₀).val := by
          simp only [bisectReflSite4D_apply_eq, shiftSite4D, Function.update_self]
          rw [zmod_neg_sub_one_val, zmod_add_one_val_lt _ (by omega)]
          omega
        rw [hval]; omega
      · intro ⟨h1, h2, h3⟩
        by_cases htop : (x μ₀).val = 2 * m - 1
        · have hval : (bisectReflSite4D μ₀ (shiftSite4D x μ₀) μ₀).val = 2 * m - 1 := by
            simp only [bisectReflSite4D_apply_eq, shiftSite4D, Function.update_self]
            rw [zmod_neg_sub_one_val, zmod_add_one_val_top _ (by omega)]; omega
          rw [hval] at h2; exact absurd rfl h2
        · have hval : (bisectReflSite4D μ₀ (shiftSite4D x μ₀) μ₀).val = 2 * m - 2 - (x μ₀).val := by
            simp only [bisectReflSite4D_apply_eq, shiftSite4D, Function.update_self]
            rw [zmod_neg_sub_one_val, zmod_add_one_val_lt _ (by omega)]; omega
          rw [hval] at h1 h2 h3; omega
    · simp only [hor, ↓reduceIte, false_and, not_false_eq_true, true_and]
      rw [bisectReflSite4D_apply_eq, zmod_neg_sub_one_val]
      omega
  have hW1 : ∑ p ∈ Finset.univ.filter (isPosPlaq4D (N := N) μ₀ m),
      s (plaquetteHolonomy4D (extPosLink4D μ₀ m (fun e ↦ U e.1)) p) =
      ∑ p ∈ Finset.univ.filter (isPosPlaq4D (N := N) μ₀ m), s (plaquetteHolonomy4D U p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [hpos_hol U p (Finset.mem_filter.mp hp).2]
  have hW2 : ∑ p ∈ Finset.univ.filter (isPosPlaq4D (N := N) μ₀ m),
      s (plaquetteHolonomy4D (extPosLink4D μ₀ m (fun e ↦ bisectReflConf4D μ₀ U e.1)) p) =
      ∑ p ∈ Finset.univ.filter isNegPlaq, s (plaquetteHolonomy4D U p) := by
    calc ∑ p ∈ Finset.univ.filter (isPosPlaq4D (N := N) μ₀ m),
          s (plaquetteHolonomy4D (extPosLink4D μ₀ m (fun e ↦ bisectReflConf4D μ₀ U e.1)) p)
        = ∑ p ∈ Finset.univ.filter (isPosPlaq4D (N := N) μ₀ m),
            s (plaquetteHolonomy4D U (mirrorPlaq p)) :=
          Finset.sum_congr rfl fun p hp ↦ by
            rw [hpos_hol _ p (Finset.mem_filter.mp hp).2, hmirror_s p]
      _ = ∑ q ∈ Finset.univ.filter isNegPlaq, s (plaquetteHolonomy4D U q) := by
          refine Finset.sum_bij (fun p _ ↦ mirrorPlaq p) ?_ ?_ ?_ ?_
          · intro p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmirror_neg p).mp
              (Finset.mem_filter.mp hp).2⟩
          · intro p₁ _ p₂ _ h
            have h' := congrArg mirrorPlaq h
            rwa [hmirror_invol, hmirror_invol] at h'
          · intro q hq
            refine ⟨mirrorPlaq q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmirror_invol q⟩
            rw [hmirror_neg, hmirror_invol]
            exact (Finset.mem_filter.mp hq).2
          · intro p _; rfl
  -- Every plaquette is in exactly one of: the positive half, the negative half, the crossing set
  have hsplit : ∀ p : Plaquette4D N,
      (if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then c_cross p else β) *
          s (plaquetteHolonomy4D U p) =
        (if isPosPlaq4D μ₀ m p then β * s (plaquetteHolonomy4D U p) else 0) +
          (if isNegPlaq p then β * s (plaquetteHolonomy4D U p) else 0) +
          (if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c_cross p * s (plaquetteHolonomy4D U p) else 0) := by
    intro p
    by_cases hc : isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p
    · have hnp : ¬ isPosPlaq4D μ₀ m p := fun h ↦ hc.elim h.1 h.2.1
      have hnn : ¬ isNegPlaq p := fun h ↦ hc.elim h.1 h.2.1
      rw [ite_eq_left hc, ite_eq_right hnp, ite_eq_right hnn, ite_eq_left hc, zero_add, zero_add]
    · have h1 : ¬ isCrossPlaqPi4D μ₀ m p := fun h ↦ hc (Or.inl h)
      have h2 : ¬ isCrossPlaqPiPrime4D μ₀ m p := fun h ↦ hc (Or.inr h)
      by_cases hlt : (p.1 μ₀).val < m
      · have hp : isPosPlaq4D μ₀ m p := ⟨h1, h2, hlt⟩
        have hnn : ¬ isNegPlaq p := fun h ↦ absurd h.2.2 (not_le.mpr hlt)
        rw [ite_eq_right hc, ite_eq_left hp, ite_eq_right hnn, ite_eq_right hc, add_zero, add_zero]
      · have hnp : ¬ isPosPlaq4D μ₀ m p := fun h ↦ hlt h.2.2
        have hn : isNegPlaq p := ⟨h1, h2, not_lt.mp hlt⟩
        rw [ite_eq_right hc, ite_eq_right hnp, ite_eq_left hn, ite_eq_right hc, zero_add, add_zero]
  have hsumsplit : (∑ p : Plaquette4D N,
        (if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then c_cross p else β) *
          s (plaquetteHolonomy4D U p)) =
      β * ∑ p ∈ Finset.univ.filter (isPosPlaq4D (N := N) μ₀ m), s (plaquetteHolonomy4D U p) +
        β * ∑ p ∈ Finset.univ.filter isNegPlaq, s (plaquetteHolonomy4D U p) +
        ∑ p : Plaquette4D N,
          (if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c_cross p * s (plaquetteHolonomy4D U p) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ hsplit p
  have hexp : ∀ a b c : ℝ, Real.exp a * Real.exp b * Real.exp c = Real.exp (a + b + c) :=
    fun a b c ↦ by rw [Real.exp_add, Real.exp_add]
  have hWa : W_half (fun e ↦ U e.1) = Real.exp (β *
      ∑ p ∈ Finset.univ.filter (isPosPlaq4D (N := N) μ₀ m), s (plaquetteHolonomy4D U p)) := by
    change Real.exp _ = Real.exp _
    rw [hW1]
  have hWb : W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) = Real.exp (β *
      ∑ p ∈ Finset.univ.filter isNegPlaq, s (plaquetteHolonomy4D U p)) := by
    change Real.exp _ = Real.exp _
    rw [hW2]
  rw [hWa, hWb, hexp]
  exact congrArg Real.exp hsumsplit.symm

/-- Standard 4D periodic Wilson specialization of `periodic4D_gaussian_domination_of_embedding`
    with arbitrary crossing couplings `c_cross p ≥ 0` (covering both uniform `β` and single-removed
    plaquette `c_cross p₀ = 0`). -/
private lemma wilson_modified_layer_mgf_of_embedding
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {r : ℕ} (ι : G → Fin (2 * r) → ℝ) (hι : ∀ k, Continuous (fun g ↦ ι g k))
    (hι_eq : ∀ A B : G, s (B * A⁻¹) = s 1 - ∑ k : Fin (2 * r), (ι A k - ι B k) ^ 2)
    (β : ℝ) (c_cross : Plaquette4D N → ℝ) (hc : ∀ p, 0 ≤ c_cross p)
    (θ : Plaquette4D N → ℝ)
    (hθ0 : ∀ p, isCrossPlaqPi4D μ₀ m p → 0 ≤ θ p)
    (hθ1 : ∀ p, isCrossPlaqPi4D μ₀ m p → θ p < 1) :
    let w : (Link4D N → G) → ℝ := fun U ↦
      Real.exp (∑ p : Plaquette4D N,
        (if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then c_cross p else β) *
          s (plaquetteHolonomy4D U p))
    (∫ U : Link4D N → G, w U *
        Real.exp (∑ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
          θ p * (c_cross p * (s 1 - s (plaquetteHolonomy4D U p)))) ∂(linkHaar4D G N)) /
      (∫ U : Link4D N → G, w U ∂(linkHaar4D G N)) ≤
      ∏ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m), ((1 - θ p) ^ r)⁻¹ := by
  intro w
  let W_half : ({e : Link4D N // isPosLink4D μ₀ m e} → G) → ℝ := fun Upos ↦
    Real.exp (β * ∑ p ∈ Finset.univ.filter (isPosPlaq4D (N := N) μ₀ m),
      s (plaquetteHolonomy4D (extPosLink4D μ₀ m Upos) p))
  have hW_cont : Continuous W_half := by
    have hext : Continuous (extPosLink4D (N := N) (G := G) μ₀ m) := by
      refine continuous_pi fun e ↦ ?_
      unfold extPosLink4D
      split_ifs with h
      · exact continuous_apply (⟨e, h⟩ : {e : Link4D N // isPosLink4D μ₀ m e})
      · exact continuous_const
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G p).comp hext)))
  have hW_nn : ∀ U, 0 ≤ W_half U := fun U ↦ (Real.exp_pos _).le
  have hEq : ∀ U : Link4D N → G,
      W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c_cross p * s (plaquetteHolonomy4D U p)
          else 0) = w U :=
    fun U ↦ wilson_half_product_eq μ₀ hN hs_conj hs_inv β c_cross U
  have hWeight_gauge : ∀ (g : Site4D N → G) (U : Link4D N → G),
      W_half (fun e ↦ gaugeTransform4D g U e.1) *
        W_half (fun e ↦ bisectReflConf4D μ₀ (gaugeTransform4D g U) e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c_cross p * s (plaquetteHolonomy4D (gaugeTransform4D g U) p)
          else 0) =
      W_half (fun e ↦ U e.1) * W_half (fun e ↦ bisectReflConf4D μ₀ U e.1) *
        Real.exp (∑ p : Plaquette4D N,
          if isCrossPlaqPi4D μ₀ m p ∨ isCrossPlaqPiPrime4D μ₀ m p then
            c_cross p * s (plaquetteHolonomy4D U p)
          else 0) := by
    intro g U
    rw [hEq, hEq]
    simp only [w]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun p _ ↦
      continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p)))
  have hZ0 : 0 < ∫ U : Link4D N → G, w U ∂(linkHaar4D G N) := by
    obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw_cont.continuousOn
    have hpos0 : 0 < w U₀ := Real.exp_pos _
    have hle := integral_mono (integrable_const (w U₀))
      (integrable_continuous_linkHaar4D G hw_cont) (fun U ↦ hU₀ (Set.mem_univ U))
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le hpos0 hle
  have hgd := periodic4D_gaussian_domination_of_embedding μ₀ hN hm hs hs_inv
    ι hι hι_eq W_half hW_cont hW_nn c_cross hc hWeight_gauge hs_conj
    (by simp_rw [hEq]; exact hZ0) θ hθ0 hθ1
  simpa only [hEq] using hgd

/-- Purely algebraic extraction of `E[X] ≤ r` from `∀ θ ∈ (0, 1), E[exp (θ X)] ≤ ((1 - θ) ^ r)⁻¹`
    (zero limits or differentiation needed). -/
private lemma mean_le_of_mgf_inv_pow {r : ℕ} {μ_E : ℝ}
    (hmgf : ∀ θ : ℝ, 0 < θ → θ < 1 → 1 + θ * μ_E ≤ ((1 - θ) ^ r)⁻¹) :
    μ_E ≤ (r : ℝ) := by
  by_contra hgt
  have hδ : 0 < μ_E - (r : ℝ) := sub_pos.mpr (lt_of_not_ge hgt)
  -- For `0 < θ ≤ 1 / (2 * (r + 1))`, `(1 - θ)^r ≥ 1 - r θ` and `(1 - r θ) * (1 + θ μ_E) > 1`
  let θ : ℝ := min (1 / (2 * ((r : ℝ) + 1))) ((μ_E - (r : ℝ)) / (2 * ((r : ℝ) + 1) * (μ_E + 1)))
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hμ1_pos : 0 < μ_E + 1 := by linarith
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ_le1 : θ ≤ 1 / (2 * ((r : ℝ) + 1)) := min_le_left _ _
  have hθ_lt1 : θ < 1 := by
    have h1 : 1 / (2 * ((r : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hθ_le2 : θ ≤ (μ_E - (r : ℝ)) / (2 * ((r : ℝ) + 1) * (μ_E + 1)) := min_le_right _ _
  have hbern_all : ∀ n : ℕ, 1 - (n : ℝ) * θ ≤ (1 - θ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1m : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_lt1.le
      have hmul_k := mul_le_mul_of_nonneg_right ih h1m
      rw [← pow_succ] at hmul_k
      have hsq : 0 ≤ (k : ℝ) * θ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg θ)
      push_cast
      nlinarith
  have hbern : 1 - (r : ℝ) * θ ≤ (1 - θ) ^ r := hbern_all r
  have hrθ_lt1 : (r : ℝ) * θ < 1 := by
    have h1 : (r : ℝ) * θ ≤ (r : ℝ) * (1 / (2 * ((r : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hθ_le1 (Nat.cast_nonneg r)
    have h2 : (r : ℝ) * (1 / (2 * ((r : ℝ) + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    exact lt_of_le_of_lt h1 h2
  have hpow_pos : 0 < (1 - θ) ^ r := pow_pos (sub_pos.mpr hθ_lt1) r
  have hbound := hmgf θ hθ_pos hθ_lt1
  have hmul : (1 + θ * μ_E) * (1 - θ) ^ r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hbound hpow_pos.le
    rwa [inv_mul_cancel₀ hpow_pos.ne'] at h
  have hmul2 : (1 + θ * μ_E) * (1 - (r : ℝ) * θ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbern (by nlinarith)).trans hmul
  have hexp : (1 + θ * μ_E) * (1 - (r : ℝ) * θ) =
      1 + θ * ((μ_E - (r : ℝ)) - (r : ℝ) * μ_E * θ) := by ring
  rw [hexp] at hmul2
  have hrμ_le : (r : ℝ) * μ_E ≤ ((r : ℝ) + 1) * (μ_E + 1) := by nlinarith
  have hprod_lt : (r : ℝ) * μ_E * θ < μ_E - (r : ℝ) := by
    calc (r : ℝ) * μ_E * θ
        ≤ ((r : ℝ) + 1) * (μ_E + 1) * ((μ_E - (r : ℝ)) / (2 * ((r : ℝ) + 1) * (μ_E + 1))) := by
          have hstep1 := mul_le_mul_of_nonneg_right hrμ_le hθ_pos.le
          have hstep2 := mul_le_mul_of_nonneg_left hθ_le2 (by positivity : (0 : ℝ) ≤ ((r : ℝ) +
            1) * (μ_E + 1))
          exact hstep1.trans hstep2
      _ = (μ_E - (r : ℝ)) / 2 := by
          field_simp [hr1_pos.ne', hμ1_pos.ne']
      _ < μ_E - (r : ℝ) := half_lt_self hδ
  nlinarith

/-- Single-plaquette MGF bound on standard 4D periodic Wilson `ymExpect4D` for any plaquette `p`
    having an even side `≥ 4` along one of its two axes `μ₀`. -/
private lemma wilson_single_plaq_mgf_of_embedding
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {p : Plaquette4D N}
    (μ₀ : Fin 4) (hp_axis : p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀)
    {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {r : ℕ} (ι : G → Fin (2 * r) → ℝ) (hι : ∀ k, Continuous (fun g ↦ ι g k))
    (hι_eq : ∀ A B : G, s (B * A⁻¹) = s 1 - ∑ k : Fin (2 * r), (ι A k - ι B k) ^ 2)
    {β θ : ℝ} (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ymExpect4D G s β N
        (fun U ↦ Real.exp (θ * (β * (s 1 - s (plaquetteHolonomy4D U p))))) ≤
      ((1 - θ) ^ r)⁻¹ := by
  -- Shift `p` along `μ₀` so its `μ₀`-coordinate lands at `m - 1`
  let j : ZMod (N μ₀) := p.1 μ₀ - ((m - 1 : ℕ) : ZMod (N μ₀))
  let p' : Plaquette4D N := (shiftAxisSite4D μ₀ (-j) p.1, p.2)
  have hp'_val : (p'.1 μ₀).val = m - 1 := by
    simp only [p', shiftAxisSite4D, Function.update_self, j]
    have heq : p.1 μ₀ + -(p.1 μ₀ - ((m - 1 : ℕ) : ZMod (N μ₀))) =
        ((m - 1 : ℕ) : ZMod (N μ₀)) := by ring
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
  have hp'_cross : isCrossPlaqPi4D μ₀ m p' := ⟨hp_axis, hp'_val⟩
  have hshift_p : shiftAxisSite4D μ₀ j p'.1 = p.1 := by
    funext μ
    simp only [p', shiftAxisSite4D]
    by_cases h : μ = μ₀
    · subst h; simp only [Function.update_self, neg_add_cancel_right]
    · simp only [Function.update_of_ne h]
  have hymeq : ymExpect4D G s β N
        (fun U ↦ Real.exp (θ * (β * (s 1 - s (plaquetteHolonomy4D U p))))) =
      ymExpect4D G s β N
        (fun U ↦ Real.exp (θ * (β * (s 1 - s (plaquetteHolonomy4D U p'))))) := by
    have hfun : (fun U : Link4D N → G ↦
          Real.exp (θ * (β * (s 1 - s (plaquetteHolonomy4D U p))))) =
        fun U ↦ Real.exp
          (θ * (β * (s 1 - s (plaquetteHolonomy4D (shiftAxisConf4D μ₀ j U) p')))) := by
      funext U
      have hhol' : plaquetteHolonomy4D (shiftAxisConf4D μ₀ j U) p' =
          plaquetteHolonomy4D U p :=
        (plaquetteHolonomy4D_shiftAxisConf4D μ₀ j U p').trans
          (congrArg (fun y : Site4D N ↦ plaquetteHolonomy4D U (y, p.2)) hshift_p)
      change Real.exp (θ * (β * (s 1 - s (plaquetteHolonomy4D U p)))) =
        Real.exp (θ * (β * (s 1 - s (plaquetteHolonomy4D (shiftAxisConf4D μ₀ j U) p'))))
      rw [hhol']
    rw [hfun]
    exact ymExpect4D_shiftAxisConf4D s β N μ₀ j
      (fun U ↦ Real.exp (θ * (β * (s 1 - s (plaquetteHolonomy4D U p')))))
  rw [hymeq]
  let θ_fn : Plaquette4D N → ℝ := fun q ↦ if q = p' then θ else 0
  have hgd := wilson_modified_layer_mgf_of_embedding μ₀ hN hm hs hs_conj hs_inv ι hι hι_eq
    β (fun _ ↦ β) (fun _ ↦ hβ) θ_fn
    (fun q _ ↦ by simp only [θ_fn]; split_ifs; exacts [hθ0, le_rfl])
    (fun q _ ↦ by simp only [θ_fn]; split_ifs; exacts [hθ1, zero_lt_one])
  have hw_pt : ∀ U : Link4D N → G,
      Real.exp (∑ q : Plaquette4D N,
        (if isCrossPlaqPi4D μ₀ m q ∨ isCrossPlaqPiPrime4D μ₀ m q then β else β) *
          s (plaquetteHolonomy4D U q)) = wilsonBoltzmann4D s β U := by
    intro U
    simp only [ite_self, ← Finset.mul_sum]
    rfl
  have hsum_eq : ∀ U : Link4D N → G,
      ∑ q ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
        θ_fn q * (β * (s 1 - s (plaquetteHolonomy4D U q))) =
      θ * (β * (s 1 - s (plaquetteHolonomy4D U p'))) := by
    intro U
    rw [Finset.sum_eq_single p']
    · simp [θ_fn]
    · intro q _ hq; simp [θ_fn, hq]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p', hp'_cross⟩) hnot
  have hprod_eq :
      ∏ q ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m), ((1 - θ_fn q) ^ r)⁻¹ =
      ((1 - θ) ^ r)⁻¹ := by
    rw [Finset.prod_eq_single p']
    · simp [θ_fn]
    · intro q _ hq; simp [θ_fn, hq]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p', hp'_cross⟩) hnot
  have hnum : (∫ U : Link4D N → G, wilsonBoltzmann4D s β U *
        Real.exp (θ * (β * (s 1 - s (plaquetteHolonomy4D U p')))) ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G,
        Real.exp (∑ q : Plaquette4D N,
          (if isCrossPlaqPi4D μ₀ m q ∨ isCrossPlaqPiPrime4D μ₀ m q then β else β) *
            s (plaquetteHolonomy4D U q)) *
        Real.exp (∑ q ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
          θ_fn q * (β * (s 1 - s (plaquetteHolonomy4D U q)))) ∂(linkHaar4D G N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦
      (congrArg₂ (· * ·) (hw_pt U) (congrArg Real.exp (hsum_eq U))).symm)
  have hden : wilsonPartition4D G s β N =
      ∫ U : Link4D N → G,
        Real.exp (∑ q : Plaquette4D N,
          (if isCrossPlaqPi4D μ₀ m q ∨ isCrossPlaqPiPrime4D μ₀ m q then β else β) *
            s (plaquetteHolonomy4D U q)) ∂(linkHaar4D G N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (hw_pt U).symm)
  change (∫ U : Link4D N → G, wilsonBoltzmann4D s β U *
        Real.exp (θ * (β * (s 1 - s (plaquetteHolonomy4D U p')))) ∂(linkHaar4D G N)) /
      wilsonPartition4D G s β N ≤ ((1 - θ) ^ r)⁻¹
  rw [hnum, hden, ← hprod_eq]
  exact hgd

/-- **GD2b (`su2_plaquette_deficit_mean_le_two_4D`, Corollary (a) — Certified Periodic `FSS_lo`,
    `Reading Log §§62.58(1)(a), 62.59(1)`):**
    For EVERY `β > 0` (`β_std = 2 * β`), EVERY 4D periodic torus `N`, and EVERY plaquette `p`
    whose axis `μ₀` has even side `N μ₀ = 2 * m` (`2 ≤ m`):
      `ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (fun U ↦ β * (2 - Re Tr U_p)) ≤ 2`,
    equivalently `1 - ⟨½ Re Tr U_p⟩ ≤ 2 / β_std = 1 / β_III`. -/
theorem su2_plaquette_deficit_mean_le_two_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {p : Plaquette4D N} (μ₀ : Fin 4) (hp_axis : p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀)
    {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m) {β : ℝ} (hβ : 0 < β) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) ≤ 2 := by
  have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hX_cont : Continuous (fun U : Link4D N → SU2Group ↦
      β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) :=
    continuous_const.mul (continuous_const.sub (hs.comp
      (continuous_plaquetteHolonomy4D SU2Group p)))
  have h := mean_le_of_mgf_inv_pow (r := 2)
    (μ_E := ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))
    fun θ hθ0 hθ1 ↦ by
      have hmgf := wilson_single_plaq_mgf_of_embedding μ₀ hp_axis hN hm
        hs (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep)
        (r := 2) su2QuatEmbed continuous_su2QuatEmbed su2QuatEmbed_dist_sq_eq
        hβ.le hθ0.le hθ1
      rw [h1] at hmgf
      have hlin : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ 1 + θ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))) ≤
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ Real.exp
              (θ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))) := by
        refine ymExpect4D_mono SU2Group hs β N
          (continuous_const.add (continuous_const.mul hX_cont))
          (Real.continuous_exp.comp (continuous_const.mul hX_cont)) fun U ↦ ?_
        linarith [Real.add_one_le_exp
          (θ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))]
      have hlin_eq : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ 1 + θ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))) =
          1 + θ * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) := by
        have hadd := ymExpect4D_add SU2Group hs β N
          (F := fun _ : Link4D N → SU2Group ↦ (1 : ℝ))
          (F' := fun U ↦
            θ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))
          continuous_const (continuous_const.mul hX_cont)
        rw [hadd, ymExpect4D_one SU2Group hs β N, ymExpect4D_const_mul]
      rw [← hlin_eq]
      exact hlin.trans hmgf
  simpa only [Nat.cast_ofNat] using h

/-- **GD2c (`su2_layer_joint_peierls_tail_4D`, Corollaries (b)–(c) — Volume-Free Joint Layer
    Peierls Bound, `Reading Log §62.58 (1)(b)–(c)`):**
    For EVERY `β > 0`, EVERY even side `N μ₀ = 2 * m` (`2 ≤ m`), EVERY subset `S ⊆ C(Π)`, and
    EVERY threshold `x ≥ 2`:
      `wilsonProb4D SU2Group charPlaq β N {U | ∀ p ∈ S, x ≤ X_p} ≤ ((x / 2)² * exp (2 -
        x)) ^ S.card`.
    No volume factor and no fitted constant. -/
theorem su2_layer_joint_peierls_tail_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ₀ : Fin 4) {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m) {β : ℝ} (hβ : 0 < β)
    (S : Finset (Plaquette4D N))
    (hS : ∀ p ∈ S, isCrossPlaqPi4D μ₀ m p) {x : ℝ} (hx : 2 ≤ x) :
    wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β N
        {U | ∀ p ∈ S, x ≤ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))} ≤
      ((x / 2) ^ 2 * Real.exp (2 - x)) ^ S.card := by
  have hx_pos : 0 < x := by linarith
  have hs := continuous_charPlaq SU2Group su2FundRep
  have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  set θ₀ : ℝ := 1 - 2 / x
  have hθ₀_nn : 0 ≤ θ₀ := by
    simp only [θ₀]
    have hle : 2 / x ≤ 1 := (div_le_one hx_pos).mpr hx
    linarith
  have hθ₀_lt1 : θ₀ < 1 := by
    simp only [θ₀]
    have hpos : 0 < 2 / x := by positivity
    linarith
  have h1mθ : 1 - θ₀ = 2 / x := by simp only [θ₀]; ring
  let θ_fn : Plaquette4D N → ℝ := fun p ↦ if p ∈ S then θ₀ else 0
  have hmgf := wilson_modified_layer_mgf_of_embedding μ₀ hN hm hs
    (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep)
    (r := 2) su2QuatEmbed continuous_su2QuatEmbed su2QuatEmbed_dist_sq_eq
    β (fun _ ↦ β) (fun _ ↦ hβ.le) θ_fn
    (fun p _ ↦ by simp only [θ_fn]; split_ifs; exacts [hθ₀_nn, le_rfl])
    (fun p _ ↦ by simp only [θ_fn]; split_ifs; exacts [hθ₀_lt1, zero_lt_one])
  have hw_eq : (fun U : Link4D N → SU2Group ↦
      Real.exp (∑ q : Plaquette4D N,
        (if isCrossPlaqPi4D μ₀ m q ∨ isCrossPlaqPiPrime4D μ₀ m q then β else β) *
          charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q))) =
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β := by
    funext U; simp only [ite_self, ← Finset.mul_sum]; rfl
  have hS_sub : S ⊆ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m) := by
    intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hS p hp⟩
  have hsum_eq : ∀ U : Link4D N → SU2Group,
      ∑ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
        θ_fn p * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) =
      ∑ p ∈ S, θ₀ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) := by
    intro U
    rw [← Finset.sum_subset hS_sub]
    · exact Finset.sum_congr rfl fun p hp ↦ by simp [θ_fn, hp]
    · intro p _ hnot; simp [θ_fn, hnot]
  have hprod_eq :
      ∏ p ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m), ((1 - θ_fn p) ^ 2)⁻¹ =
      ((x / 2) ^ 2) ^ S.card := by
    rw [← Finset.prod_subset hS_sub]
    · calc ∏ p ∈ S, ((1 - θ_fn p) ^ 2)⁻¹
          = ∏ _p ∈ S, (x / 2) ^ 2 := Finset.prod_congr rfl fun p hp ↦ by
              simp only [θ_fn, hp, ↓reduceIte, h1mθ]
              field_simp [hx_pos.ne']
        _ = ((x / 2) ^ 2) ^ S.card := Finset.prod_const _
    · intro p _ hnot; simp [θ_fn, hnot]
  have hw_pt : ∀ U : Link4D N → SU2Group,
      Real.exp (∑ q : Plaquette4D N,
        (if isCrossPlaqPi4D μ₀ m q ∨ isCrossPlaqPiPrime4D μ₀ m q then β else β) *
          charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q)) =
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U := fun U ↦ congrFun hw_eq U
  have hsum_eq1 : ∀ U : Link4D N → SU2Group,
      ∑ q ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
        θ_fn q * (β * (charPlaq SU2Group su2FundRep 1 -
          charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q))) =
      ∑ p ∈ S, θ₀ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) :=
    fun U ↦ by rw [h1]; exact hsum_eq U
  have hmgf' : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ Real.exp (∑ p ∈ S,
          θ₀ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))) ≤
      ((x / 2) ^ 2) ^ S.card := by
    have hnum : (∫ U : Link4D N → SU2Group,
          wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          Real.exp (∑ p ∈ S,
            θ₀ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))
          ∂(linkHaar4D SU2Group N)) =
        ∫ U : Link4D N → SU2Group,
          Real.exp (∑ q : Plaquette4D N,
            (if isCrossPlaqPi4D μ₀ m q ∨ isCrossPlaqPiPrime4D μ₀ m q then β else β) *
              charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q)) *
          Real.exp (∑ q ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) μ₀ m),
            θ_fn q * (β * (charPlaq SU2Group su2FundRep 1 -
              charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q))))
          ∂(linkHaar4D SU2Group N) :=
      integral_congr_ae (Filter.Eventually.of_forall fun U ↦
        (congrArg₂ (· * ·) (hw_pt U) (congrArg Real.exp (hsum_eq1 U))).symm)
    have hden : wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N =
        ∫ U : Link4D N → SU2Group,
          Real.exp (∑ q : Plaquette4D N,
            (if isCrossPlaqPi4D μ₀ m q ∨ isCrossPlaqPiPrime4D μ₀ m q then β else β) *
              charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q))
          ∂(linkHaar4D SU2Group N) :=
      integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (hw_pt U).symm)
    change (∫ U : Link4D N → SU2Group,
          wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          Real.exp (∑ p ∈ S,
            θ₀ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))
          ∂(linkHaar4D SU2Group N)) /
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤
      ((x / 2) ^ 2) ^ S.card
    rw [hnum, hden, ← hprod_eq]
    exact hmgf
  have hE_meas : MeasurableSet
      {U : Link4D N → SU2Group | ∀ p ∈ S,
        x ≤ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))} := by
    have heq : {U : Link4D N → SU2Group | ∀ p ∈ S,
          x ≤ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))} =
        ⋂ p ∈ S, {U : Link4D N → SU2Group |
          x ≤ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))} := by
      ext U; simp
    rw [heq]
    refine MeasurableSet.biInter S.countable_toSet fun p _ ↦ ?_
    exact (isClosed_le continuous_const (continuous_const.mul (continuous_const.sub
      (hs.comp (continuous_plaquetteHolonomy4D SU2Group p))))).measurableSet
  have hF_cont : Continuous (fun U : Link4D N → SU2Group ↦
      Real.exp (-(S.card : ℝ) * (θ₀ * x)) *
        Real.exp (∑ p ∈ S, θ₀ * (β * (2 - charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D U p))))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_finsetSum S fun p _ ↦
      continuous_const.mul (continuous_const.mul (continuous_const.sub
        (hs.comp (continuous_plaquetteHolonomy4D SU2Group p))))))
  have hch := wilsonProb4D_le_ymExpect4D SU2Group hs β N hE_meas hF_cont
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    fun U hU ↦ by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hsum_ge : (S.card : ℝ) * (θ₀ * x) ≤
          ∑ p ∈ S, θ₀ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) := by
        calc (S.card : ℝ) * (θ₀ * x)
            = ∑ _p ∈ S, (θ₀ * x) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ S, θ₀ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) :=
              Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hU p hp) hθ₀_nn
      linarith
  have hconst_pull := ymExpect4D_const_mul SU2Group (charPlaq SU2Group su2FundRep) β N
    (Real.exp (-(S.card : ℝ) * (θ₀ * x)))
    (fun U ↦ Real.exp (∑ p ∈ S, θ₀ * (β * (2 - charPlaq SU2Group su2FundRep
      (plaquetteHolonomy4D U p)))))
  have hexp_pow : Real.exp (-(S.card : ℝ) * (θ₀ * x)) = (Real.exp (2 - x)) ^ S.card := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hθx : θ₀ * x = x - 2 := by
      simp only [θ₀]
      field_simp [hx_pos.ne']
    rw [hθx]
    ring
  calc wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β N
        {U | ∀ p ∈ S, x ≤ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))}
      ≤ Real.exp (-(S.card : ℝ) * (θ₀ * x)) *
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ Real.exp (∑ p ∈ S,
              θ₀ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))) := by
        rwa [hconst_pull] at hch
    _ ≤ Real.exp (-(S.card : ℝ) * (θ₀ * x)) * ((x / 2) ^ 2) ^ S.card :=
        mul_le_mul_of_nonneg_left hmgf' (Real.exp_pos _).le
    _ = ((x / 2) ^ 2 * Real.exp (2 - x)) ^ S.card := by
        rw [hexp_pow, mul_comm, ← mul_pow]

/-- **GD2d (`su2_plaquette_moment_bound_4D`, Corollary (d) — All-Order Moments,
    `Reading Log §62.58 (1)(d)`):**
    For EVERY `k : ℕ`, EVERY `β > 0`, and EVERY plaquette `p` with an even side `N μ₀ = 2 * m`
    (`2 ≤ m`):
      `E[X_p ^ k] ≤ ((k + 2) / exp 1) ^ k * ((k + 2) ^ 2 / 4)`.
    Matches `8.66` at `k = 2` and `38.9` at `k = 3`. -/
theorem su2_plaquette_moment_bound_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {p : Plaquette4D N} (μ₀ : Fin 4) (hp_axis : p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀)
    {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m) {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) ^ k) ≤
      (((k : ℝ) + 2) / Real.exp 1) ^ k * (((k : ℝ) + 2) ^ 2 / 4) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  rcases k with _ | k'
  · simp only [pow_zero, Nat.cast_zero, zero_add, ymExpect4D_one SU2Group hs β N]
    norm_num
  · set k : ℕ := k' + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k')
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
    set θ : ℝ := (k : ℝ) / ((k : ℝ) + 2)
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt1 : θ < 1 := (div_lt_one hk2_pos).mpr (by linarith)
    have h1mθ : 1 - θ = 2 / ((k : ℝ) + 2) := by
      simp only [θ]; field_simp [hk2_pos.ne']; ring
    have hmgf := wilson_single_plaq_mgf_of_embedding μ₀ hp_axis hN hm
      hs (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep)
      (r := 2) su2QuatEmbed continuous_su2QuatEmbed su2QuatEmbed_dist_sq_eq
      hβ.le hθ_pos.le hθ_lt1
    rw [h1] at hmgf
    have hpt : ∀ x : ℝ, 0 ≤ x →
        x ^ k ≤ (((k : ℝ) + 2) / Real.exp 1) ^ k * Real.exp (θ * x) := by
      intro x hx
      have hy_nn : 0 ≤ x / ((k : ℝ) + 2) := div_nonneg hx hk2_pos.le
      have h1e : x / ((k : ℝ) + 2) ≤ Real.exp (x / ((k : ℝ) + 2) - 1) := by
        linarith [Real.add_one_le_exp (x / ((k : ℝ) + 2) - 1)]
      have hpow : (x / ((k : ℝ) + 2)) ^ k ≤ Real.exp (x / ((k : ℝ) + 2) - 1) ^ k :=
        pow_le_pow_left₀ hy_nn h1e k
      have harg : (k : ℝ) * (x / ((k : ℝ) + 2) - 1) = θ * x - (k : ℝ) * 1 := by
        change (k : ℝ) * (x / ((k : ℝ) + 2) - 1) =
          (k : ℝ) / ((k : ℝ) + 2) * x - (k : ℝ) * 1
        ring
      have hexp_eq : Real.exp (x / ((k : ℝ) + 2) - 1) ^ k =
          Real.exp (θ * x) / Real.exp 1 ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub, harg]
      have hx_eq : x = ((k : ℝ) + 2) * (x / ((k : ℝ) + 2)) :=
        (mul_div_cancel₀ x hk2_pos.ne').symm
      calc x ^ k = (((k : ℝ) + 2) * (x / ((k : ℝ) + 2))) ^ k := by rw [← hx_eq]
        _ = ((k : ℝ) + 2) ^ k * (x / ((k : ℝ) + 2)) ^ k := mul_pow _ _ _
        _ ≤ ((k : ℝ) + 2) ^ k * (Real.exp (θ * x) / Real.exp 1 ^ k) := by
            rw [← hexp_eq]
            exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hk2_pos.le k)
        _ = (((k : ℝ) + 2) / Real.exp 1) ^ k * Real.exp (θ * x) := by
            rw [div_pow]
            ring
    have hX_cont : Continuous (fun U : Link4D N → SU2Group ↦
        β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) :=
      continuous_const.mul (continuous_const.sub (hs.comp
        (continuous_plaquetteHolonomy4D SU2Group p)))
    have hX_nn : ∀ U : Link4D N → SU2Group,
        0 ≤ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) := fun U ↦ by
      have hle : charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 2 := by
        have h2 := su2QuatEmbed_dist_sq_eq 1 (plaquetteHolonomy4D U p)
        rw [inv_one, mul_one, h1] at h2
        have hnn : 0 ≤ ∑ i : Fin 4, (su2QuatEmbed 1 i -
            su2QuatEmbed (plaquetteHolonomy4D U p) i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        linarith
      exact mul_nonneg hβ.le (sub_nonneg.mpr hle)
    have hmono := ymExpect4D_mono SU2Group hs β N
      (F := fun U ↦ (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) ^ k)
      (F' := fun U ↦ (((k : ℝ) + 2) / Real.exp 1) ^ k *
        Real.exp (θ * (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))))
      (hX_cont.pow k)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hX_cont)))
      fun U ↦ hpt _ (hX_nn U)
    rw [ymExpect4D_const_mul] at hmono
    have hrhs_eq : ((1 - θ) ^ 2)⁻¹ = ((k : ℝ) + 2) ^ 2 / 4 := by
      rw [h1mθ]
      field_simp [hk2_pos.ne']
      ring
    rw [hrhs_eq] at hmgf
    exact hmono.trans (mul_le_mul_of_nonneg_left hmgf (by positivity))

/-- Normalized `U(1)` (`Circle`) single-plaquette real action `z ↦ Re z`. -/
def circlePlaq4D (z : Circle) : ℝ := (z : ℂ).re

/-- Isometric `ℝ²` embedding for `Circle` (`r = 1`), giving `1 - Re(B A⁻¹) = ∑ (ι A - ι B)²`. -/
private def circleEmbed (z : Circle) : Fin 2 → ℝ :=
  ![(z : ℂ).re / Real.sqrt 2, (z : ℂ).im / Real.sqrt 2]

/-- The index bijection `((i, j), b) ↦ k` between matrix entries with a real/imaginary tag and
    `Fin (2 * (n * n))`, composed from `finProdFinEquiv`. -/
private def sunIdxEquiv (n : ℕ) : (Fin n × Fin n) × Fin 2 ≃ Fin (2 * (n * n)) :=
  ((Equiv.prodCongr (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)) (Equiv.refl (Fin 2))).trans
    (finProdFinEquiv : Fin (n * n) × Fin 2 ≃ Fin (n * n * 2))).trans
      (finCongr (Nat.mul_comm (n * n) 2))

/-- Isometric `ℝ^{2 n²}` embedding for `SUNGroup n` (`r = n * n`), giving
    `n - Re Tr(B A⁻¹) = ∑ (ι A - ι B)²`. -/
private def sunMatrixEmbed (n : ℕ) (U : SUNGroup n) : Fin (2 * (n * n)) → ℝ :=
  fun k ↦
    if ((sunIdxEquiv n).symm k).2 = 0
    then (U.1.1 ((sunIdxEquiv n).symm k).1.1 ((sunIdxEquiv n).symm k).1.2).re / Real.sqrt 2
    else (U.1.1 ((sunIdxEquiv n).symm k).1.1 ((sunIdxEquiv n).symm k).1.2).im / Real.sqrt 2

private lemma circleEmbed_dist_sq_eq (A B : Circle) :
    circlePlaq4D (B * A⁻¹) =
      circlePlaq4D 1 - ∑ k : Fin 2, (circleEmbed A k - circleEmbed B k) ^ 2 := by
  have hA : (A : ℂ).re ^ 2 + (A : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (A : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    linarith
  have hB : (B : ℂ).re ^ 2 + (B : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (B : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    linarith
  have hinv : ((A⁻¹ : Circle) : ℂ) = (starRingEnd ℂ) (A : ℂ) := Circle.coe_inv_eq_conj A
  have hmul : circlePlaq4D (B * A⁻¹) = (B : ℂ).re * (A : ℂ).re + (B : ℂ).im * (A : ℂ).im := by
    unfold circlePlaq4D
    rw [Circle.coe_mul, hinv, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : circlePlaq4D 1 = 1 := by simp [circlePlaq4D]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hmul, h1, Fin.sum_univ_two]
  simp only [circleEmbed, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsub : ((A : ℂ).re / Real.sqrt 2 - (B : ℂ).re / Real.sqrt 2) ^ 2 +
      ((A : ℂ).im / Real.sqrt 2 - (B : ℂ).im / Real.sqrt 2) ^ 2 =
      (((A : ℂ).re - (B : ℂ).re) ^ 2 + ((A : ℂ).im - (B : ℂ).im) ^ 2) / 2 := by
    rw [← sub_div, ← sub_div, div_pow, div_pow, hsq2, ← add_div]
  rw [hsub]
  linarith

private lemma sunMatrixEmbed_dist_sq_eq (n : ℕ) (A B : SUNGroup n) :
    charPlaq (SUNGroup n) (sunFundRep n) (B * A⁻¹) =
      charPlaq (SUNGroup n) (sunFundRep n) 1 -
        ∑ k : Fin (2 * (n * n)), (sunMatrixEmbed n A k - sunMatrixEmbed n B k) ^ 2 := by
  have htr1 : charPlaq (SUNGroup n) (sunFundRep n) 1 = (n : ℝ) := by
    unfold charPlaq ContUnitaryRep.char sunFundRep
    simp [Matrix.trace, Matrix.diag]
  have htrBA : charPlaq (SUNGroup n) (sunFundRep n) (B * A⁻¹) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((B.1.1 i j).re * (A.1.1 i j).re + (B.1.1 i j).im * (A.1.1 i j).im) := by
    unfold charPlaq ContUnitaryRep.char
    rw [(sunFundRep n).ρ_mul, ρ_inv_eq_conjTranspose (SUNGroup n) (sunFundRep n) A]
    change (Matrix.trace (B.1.1 * A.1.1ᴴ)).re = _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm_unit : ∀ U : SUNGroup n,
      ∑ i : Fin n, ∑ j : Fin n, ((U.1.1 i j).re ^ 2 + (U.1.1 i j).im ^ 2) = (n : ℝ) := by
    intro U
    have hU : U.1.1 * U.1.1ᴴ = 1 := (sunFundRep n).ρ_unitary U
    have htr : (Matrix.trace (U.1.1 * U.1.1ᴴ)).re = (n : ℝ) := by
      rw [hU]; simp [Matrix.trace, Matrix.diag]
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum_pair :
      ∑ k : Fin (2 * (n * n)), (sunMatrixEmbed n A k - sunMatrixEmbed n B k) ^ 2 =
      ∑ p : Fin n × Fin n,
        (((A.1.1 p.1 p.2).re - (B.1.1 p.1 p.2).re) ^ 2 +
          ((A.1.1 p.1 p.2).im - (B.1.1 p.1 p.2).im) ^ 2) / 2 := by
    have hval : ∀ (U : SUNGroup n) (x : (Fin n × Fin n) × Fin 2),
        sunMatrixEmbed n U (sunIdxEquiv n x) =
          if x.2 = 0 then (U.1.1 x.1.1 x.1.2).re / Real.sqrt 2
          else (U.1.1 x.1.1 x.1.2).im / Real.sqrt 2 := by
      intro U x
      change (if ((sunIdxEquiv n).symm (sunIdxEquiv n x)).2 = 0 then _ else _) = _
      rw [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp (sunIdxEquiv n), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    have hc0 : ((p, (0 : Fin 2)) : (Fin n × Fin n) × Fin 2).2 = 0 := rfl
    have hc1 : ¬ (((p, (1 : Fin 2)) : (Fin n × Fin n) × Fin 2).2 = 0) := h10
    rw [Fin.sum_univ_two, hval A (p, 0), hval B (p, 0), hval A (p, 1), hval B (p, 1),
      ite_eq_left hc0, ite_eq_left hc0, ite_eq_right hc1, ite_eq_right hc1]
    change ((A.1.1 p.1 p.2).re / Real.sqrt 2 - (B.1.1 p.1 p.2).re / Real.sqrt 2) ^ 2 +
        ((A.1.1 p.1 p.2).im / Real.sqrt 2 - (B.1.1 p.1 p.2).im / Real.sqrt 2) ^ 2 =
      (((A.1.1 p.1 p.2).re - (B.1.1 p.1 p.2).re) ^ 2 +
        ((A.1.1 p.1 p.2).im - (B.1.1 p.1 p.2).im) ^ 2) / 2
    rw [← sub_div, ← sub_div, div_pow, div_pow, hsq2, ← add_div]
  rw [htr1, htrBA, hsum_pair, Fintype.sum_prod_type]
  have hAn := hnorm_unit A
  have hBn := hnorm_unit B
  have hexp : ∑ i : Fin n, ∑ j : Fin n,
      (((A.1.1 i j).re - (B.1.1 i j).re) ^ 2 + ((A.1.1 i j).im - (B.1.1 i j).im) ^ 2) / 2 =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ((A.1.1 i j).re ^ 2 + (A.1.1 i j).im ^ 2)) +
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ((B.1.1 i j).re ^ 2 + (B.1.1 i j).im ^ 2)) -
      ∑ i : Fin n, ∑ j : Fin n,
        ((B.1.1 i j).re * (A.1.1 i j).re + (B.1.1 i j).im * (A.1.1 i j).im) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, hAn, hBn]
  ring

/-- **GD2e (`u1_and_sun_gaussian_domination_layer_mgf_4D`, Multi-Group Generality & Candor Foil,
    `Reading Log §62.58 (3)`):**
    Proves BOTH:
    (1) **Abelian `U(1)` (`Circle`) candor foil (`r = 1`):** `E[exp (θ β (1 - Re U_p))] ≤ (1 - θ)⁻¹`
        and `E[β (1 - Re U_p)] ≤ 1` — confirming `§62.58 (3)` that Theorem GD holds for abelian
        `U(1)` (exponent `1` in place of `SU(2)`'s `2`) and therefore bounds fluctuations from
        above rather than proving non-Abelian confinement;
    (2) **General `SUNGroup n` (`r = n²`, all `n ≥ 1`):**
        `E[exp (θ β (n - Re Tr U_p))] ≤ ((1 - θ) ^ (n * n))⁻¹` and `E[β (n - Re Tr U_p)] ≤ n²`. -/
theorem u1_and_sun_gaussian_domination_layer_mgf_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {p : Plaquette4D N} (μ₀ : Fin 4) (hp_axis : p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀)
    {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m) {β θ : ℝ} (hβ : 0 < β)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (n : ℕ) :
    (ymExpect4D Circle circlePlaq4D β N
        (fun U ↦ Real.exp (θ * (β * (1 - circlePlaq4D (plaquetteHolonomy4D U p))))) ≤
        (1 - θ)⁻¹ ∧
      ymExpect4D Circle circlePlaq4D β N
        (fun U ↦ β * (1 - circlePlaq4D (plaquetteHolonomy4D U p))) ≤ 1) ∧
    (ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
        (fun U ↦ Real.exp
          (θ * (β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p))))) ≤
        ((1 - θ) ^ (n * n))⁻¹ ∧
      ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
        (fun U ↦ β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p))) ≤
        ((n * n : ℕ) : ℝ)) := by
  have hc_cont : Continuous circlePlaq4D := Complex.continuous_re.comp continuous_subtype_val
  have hc_conj : ∀ h u : Circle, circlePlaq4D (h * u * h⁻¹) = circlePlaq4D u := fun h u ↦ by
    simp [circlePlaq4D, mul_assoc]
  have hc_inv : ∀ u : Circle, circlePlaq4D u⁻¹ = circlePlaq4D u := fun u ↦ by
    change ((u⁻¹ : Circle) : ℂ).re = (u : ℂ).re
    rw [Circle.coe_inv_eq_conj]
    exact Complex.conj_re (u : ℂ)
  have hc_emb : ∀ k : Fin 2, Continuous (fun z : Circle ↦ circleEmbed z k) := fun k ↦ by
    fin_cases k
    · exact (Complex.continuous_re.comp continuous_subtype_val).div_const _
    · exact (Complex.continuous_im.comp continuous_subtype_val).div_const _
  have hc1 : circlePlaq4D 1 = 1 := by simp [circlePlaq4D]
  have hsun_cont := continuous_charPlaq (SUNGroup n) (sunFundRep n)
  have hsun_conj := charPlaq_conj (SUNGroup n) (sunFundRep n)
  have hsun_inv := charPlaq_inv (SUNGroup n) (sunFundRep n)
  have hsun_emb : ∀ k : Fin (2 * (n * n)), Continuous (fun U : SUNGroup n ↦
    sunMatrixEmbed n U k) := by
    intro k
    have hmat : Continuous (fun U : SUNGroup n ↦ (U.1.1 : Matrix (Fin n) (Fin n) ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hentry : ∀ i j : Fin n, Continuous (fun U : SUNGroup n ↦ U.1.1 i j) := fun i j ↦
      (continuous_apply j).comp ((continuous_apply i).comp hmat)
    have hfun : (fun U : SUNGroup n ↦ sunMatrixEmbed n U k) =
        if ((sunIdxEquiv n).symm k).2 = 0
        then (fun U : SUNGroup n ↦
          (U.1.1 ((sunIdxEquiv n).symm k).1.1 ((sunIdxEquiv n).symm k).1.2).re / Real.sqrt 2)
        else (fun U : SUNGroup n ↦
          (U.1.1 ((sunIdxEquiv n).symm k).1.1 ((sunIdxEquiv n).symm k).1.2).im / Real.sqrt 2) := by
      funext U
      change (if ((sunIdxEquiv n).symm k).2 = 0 then _ else _) = _
      split_ifs <;> rfl
    rw [hfun]
    split_ifs
    · exact (Complex.continuous_re.comp (hentry ((sunIdxEquiv n).symm k).1.1
        ((sunIdxEquiv n).symm k).1.2)).div_const (Real.sqrt 2)
    · exact (Complex.continuous_im.comp (hentry ((sunIdxEquiv n).symm k).1.1
        ((sunIdxEquiv n).symm k).1.2)).div_const (Real.sqrt 2)
  have hsun1 : charPlaq (SUNGroup n) (sunFundRep n) 1 = (n : ℝ) := by
    unfold charPlaq ContUnitaryRep.char sunFundRep; simp [Matrix.trace, Matrix.diag]
  constructor
  · constructor
    · have h := wilson_single_plaq_mgf_of_embedding μ₀ hp_axis hN hm
        hc_cont hc_conj hc_inv (r := 1) circleEmbed hc_emb circleEmbed_dist_sq_eq
        hβ.le hθ0 hθ1
      simpa only [hc1, pow_one] using h
    · have hX_cont : Continuous (fun U : Link4D N → Circle ↦
          β * (1 - circlePlaq4D (plaquetteHolonomy4D U p))) :=
        continuous_const.mul (continuous_const.sub (hc_cont.comp
          (continuous_plaquetteHolonomy4D Circle p)))
      have hm1 := mean_le_of_mgf_inv_pow (r := 1)
        (μ_E := ymExpect4D Circle circlePlaq4D β N
          (fun U ↦ β * (1 - circlePlaq4D (plaquetteHolonomy4D U p))))
        fun t ht0 ht1 ↦ by
          have hmgf := wilson_single_plaq_mgf_of_embedding μ₀ hp_axis hN hm
            hc_cont hc_conj hc_inv (r := 1) circleEmbed hc_emb circleEmbed_dist_sq_eq
            hβ.le ht0.le ht1
          rw [hc1] at hmgf
          have hlin : ymExpect4D Circle circlePlaq4D β N
                (fun U ↦ 1 + t * (β * (1 - circlePlaq4D (plaquetteHolonomy4D U p)))) ≤
              ymExpect4D Circle circlePlaq4D β N
                (fun U ↦ Real.exp
                  (t * (β * (1 - circlePlaq4D (plaquetteHolonomy4D U p))))) := by
            refine ymExpect4D_mono Circle hc_cont β N
              (continuous_const.add (continuous_const.mul hX_cont))
              (Real.continuous_exp.comp (continuous_const.mul hX_cont)) fun U ↦ ?_
            linarith [Real.add_one_le_exp
              (t * (β * (1 - circlePlaq4D (plaquetteHolonomy4D U p))))]
          have hadd := ymExpect4D_add Circle hc_cont β N
            (F := fun _ : Link4D N → Circle ↦ (1 : ℝ))
            (F' := fun U ↦ t * (β * (1 - circlePlaq4D (plaquetteHolonomy4D U p))))
            continuous_const (continuous_const.mul hX_cont)
          rw [hadd, ymExpect4D_one Circle hc_cont β N, ymExpect4D_const_mul] at hlin
          exact hlin.trans hmgf
      simpa only [Nat.cast_one] using hm1
  · constructor
    · have h := wilson_single_plaq_mgf_of_embedding μ₀ hp_axis hN hm
        hsun_cont hsun_conj hsun_inv (r := n * n) (sunMatrixEmbed n) hsun_emb
        (sunMatrixEmbed_dist_sq_eq n) hβ.le hθ0 hθ1
      simpa only [hsun1] using h
    · have hX_cont : Continuous (fun U : Link4D N → SUNGroup n ↦
          β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p))) :=
        continuous_const.mul (continuous_const.sub
          (hsun_cont.comp (continuous_plaquetteHolonomy4D (SUNGroup n) p)))
      exact mean_le_of_mgf_inv_pow (r := n * n)
        (μ_E := ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
          (fun U ↦ β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p))))
        fun t ht0 ht1 ↦ by
          have hmgf := wilson_single_plaq_mgf_of_embedding μ₀ hp_axis hN hm
            hsun_cont hsun_conj hsun_inv (r := n * n) (sunMatrixEmbed n) hsun_emb
            (sunMatrixEmbed_dist_sq_eq n) hβ.le ht0.le ht1
          rw [hsun1] at hmgf
          have hlin : ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
                (fun U ↦ 1 + t * (β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
                  (plaquetteHolonomy4D U p)))) ≤
              ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
                (fun U ↦ Real.exp (t * (β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
                  (plaquetteHolonomy4D U p))))) := by
            refine ymExpect4D_mono (SUNGroup n) hsun_cont β N
              (continuous_const.add (continuous_const.mul hX_cont))
              (Real.continuous_exp.comp (continuous_const.mul hX_cont)) fun U ↦ ?_
            linarith [Real.add_one_le_exp
              (t * (β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
                (plaquetteHolonomy4D U p))))]
          have hadd := ymExpect4D_add (SUNGroup n) hsun_cont β N
            (F := fun _ : Link4D N → SUNGroup n ↦ (1 : ℝ))
            (F' := fun U ↦ t * (β * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
              (plaquetteHolonomy4D U p))))
            continuous_const (continuous_const.mul hX_cont)
          rw [hadd, ymExpect4D_one (SUNGroup n) hsun_cont β N, ymExpect4D_const_mul] at hlin
          exact hlin.trans hmgf

end GD2Periodic4D

/-! ## Section 3 (`GD3`). 3-Cube Non-Abelian Bianchi Identity & Coupling-Free `e^{50}` Upgrade
  Over `EB5` -/

section GD3BianchiExp50

/-- Canonical ordered plaquette at basepoint `y` spanned by distinct axes `a ≠ b`. -/
def mkOrderedPlaq4D {N : Fin 4 → ℕ} (y : Site4D N) (a b : Fin 4) (hab : a ≠ b) : Plaquette4D N :=
  if h : a < b then (y, ⟨(a, b), h⟩) else (y, ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩)

/-- The five remaining faces of the elementary 3-cube on plaquette `p = (x, (μ, ν))` in third
    direction `ρ ∉ {μ, ν}`: right `(x + e_μ, {ν, ρ})`, back `(x + e_ν, {μ, ρ})`,
    top `(x + e_ρ, {μ, ν})`, front `(x, {μ, ρ})`, and left `(x, {ν, ρ})`. -/
def cubeOtherFaces4D {N : Fin 4 → ℕ} (p : Plaquette4D N) (ρ : Fin 4)
    (hρμ : ρ ≠ p.2.1.1) (hρν : ρ ≠ p.2.1.2) : Fin 5 → Plaquette4D N :=
  ![mkOrderedPlaq4D (shiftSite4D p.1 p.2.1.1) p.2.1.2 ρ hρν.symm,
    mkOrderedPlaq4D (shiftSite4D p.1 p.2.1.2) p.2.1.1 ρ hρμ.symm,
    (shiftSite4D p.1 ρ, p.2),
    mkOrderedPlaq4D p.1 p.2.1.1 ρ hρμ.symm,
    mkOrderedPlaq4D p.1 p.2.1.2 ρ hρν.symm]

/-- Oriented elementary loop `U(y,a) U(y+e_a,b) U(y+e_b,a)⁻¹ U(y,b)⁻¹` for arbitrary `a, b`. -/
private def orientedLoop4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) (a b : Fin 4) : G :=
  U (y, a) * U (shiftSite4D y a, b) * (U (shiftSite4D y b, a))⁻¹ * (U (y, b))⁻¹

private lemma plaquetteHolonomy4D_mkOrderedPlaq4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) (a b : Fin 4) (hab : a ≠ b) :
    plaquetteHolonomy4D U (mkOrderedPlaq4D y a b hab) = orientedLoop4D U y a b ∨
      plaquetteHolonomy4D U (mkOrderedPlaq4D y a b hab) = (orientedLoop4D U y a b)⁻¹ := by
  unfold mkOrderedPlaq4D
  split_ifs with h
  · left; rfl
  · right
    unfold plaquetteHolonomy4D orientedLoop4D
    group

/-- The character of an ordered plaquette is the character of the oriented loop: reversing the
    orientation inverts the holonomy, and the character is invariant under inversion. -/
private lemma charPlaq_plaquetteHolonomy4D_mkOrderedPlaq4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (U : Link4D N → G) (y : Site4D N) (a b : Fin 4) (hab : a ≠ b) :
    charPlaq G R (plaquetteHolonomy4D U (mkOrderedPlaq4D y a b hab)) =
      charPlaq G R (orientedLoop4D U y a b) := by
  rcases plaquetteHolonomy4D_mkOrderedPlaq4D U y a b hab with h | h
  · rw [h]
  · rw [h, charPlaq_inv G R]

/-- Exact 6-face 3-cube non-Abelian Bianchi product identity:
    `F₁ = F₂ * F₅ * F₄ * F₆⁻¹ * F₃⁻¹`, proved in one `group` line after commuting shifts. -/
private lemma cube_bianchi_product_4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) {μ ν ρ : Fin 4}
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ) :
    orientedLoop4D U x μ ν =
      (U (x, μ) * orientedLoop4D U (shiftSite4D x μ) ν ρ * (U (x, μ))⁻¹) *
      orientedLoop4D U x μ ρ *
      (U (x, ρ) * orientedLoop4D U (shiftSite4D x ρ) μ ν * (U (x, ρ))⁻¹) *
      (orientedLoop4D U x ν ρ)⁻¹ *
      (U (x, ν) * orientedLoop4D U (shiftSite4D x ν) μ ρ * (U (x, ν))⁻¹)⁻¹ := by
  unfold orientedLoop4D
  rw [shiftSite4D_comm x hνρ.symm, shiftSite4D_comm x hμρ.symm, shiftSite4D_comm x hμν.symm]
  group

/-- Unitary matrix Frobenius squared distance to the identity: `∑_{i,j} normSq ((A - 1) i j)`. -/
private def matFrobSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j)

private lemma matFrobSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ matFrobSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private lemma matFrobSq_eq_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matFrobSq M = (Matrix.trace (Mᴴ * M)).re := by
  unfold matFrobSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

private lemma matFrobSq_unitary_mul_left {n : ℕ} (A : Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    matFrobSq (A.1 * M) = matFrobSq M := by
  rw [matFrobSq_eq_trace, matFrobSq_eq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc A.1ᴴ A.1 M]
  have hA : A.1ᴴ * A.1 = 1 := (Unitary.mem_iff.mp A.2).1
  rw [hA, Matrix.one_mul]

private lemma matFrobSq_unitary_mul_right {n : ℕ} (A : Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    matFrobSq (M * A.1) = matFrobSq M := by
  have hA : A.1 * A.1ᴴ = 1 := (Unitary.mem_iff.mp A.2).2
  have h1 : M * A.1 * (A.1ᴴ * Mᴴ) = M * Mᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A.1 A.1ᴴ Mᴴ, hA, Matrix.one_mul]
  rw [matFrobSq_eq_trace, matFrobSq_eq_trace, Matrix.conjTranspose_mul,
    Matrix.trace_mul_comm (A.1ᴴ * Mᴴ) (M * A.1), h1, Matrix.trace_mul_comm M Mᴴ]

private lemma sqrt_matFrobSq_add_le {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) :
    Real.sqrt (matFrobSq (P + Q)) ≤ Real.sqrt (matFrobSq P) + Real.sqrt (matFrobSq Q) := by
  have hP0 := matFrobSq_nonneg P
  have hQ0 := matFrobSq_nonneg Q
  have ha0 : 0 ≤ Real.sqrt (matFrobSq P) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt (matFrobSq Q) := Real.sqrt_nonneg _
  have ha2 : Real.sqrt (matFrobSq P) ^ 2 = matFrobSq P := Real.sq_sqrt hP0
  have hb2 : Real.sqrt (matFrobSq Q) ^ 2 = matFrobSq Q := Real.sq_sqrt hQ0
  have hnormP : ∑ p : Fin n × Fin n, ‖P p.1 p.2‖ ^ 2 = matFrobSq P := by
    unfold matFrobSq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Complex.normSq_eq_norm_sq _).symm
  have hnormQ : ∑ p : Fin n × Fin n, ‖Q p.1 p.2‖ ^ 2 = matFrobSq Q := by
    unfold matFrobSq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Complex.normSq_eq_norm_sq _).symm
  have hnormPQ : matFrobSq (P + Q) = ∑ p : Fin n × Fin n, ‖P p.1 p.2 + Q p.1 p.2‖ ^ 2 := by
    unfold matFrobSq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.add_apply]
    exact Complex.normSq_eq_norm_sq _
  have hS0 : 0 ≤ ∑ p : Fin n × Fin n, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖ :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs : (∑ p : Fin n × Fin n, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖) ^ 2 ≤
      (Real.sqrt (matFrobSq P) * Real.sqrt (matFrobSq Q)) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin n × Fin n ↦ ‖P p.1 p.2‖)
      (fun p : Fin n × Fin n ↦ ‖Q p.1 p.2‖)
    have h2 : (Real.sqrt (matFrobSq P) * Real.sqrt (matFrobSq Q)) ^ 2 =
        matFrobSq P * matFrobSq Q := by
      calc (Real.sqrt (matFrobSq P) * Real.sqrt (matFrobSq Q)) ^ 2
          = Real.sqrt (matFrobSq P) ^ 2 * Real.sqrt (matFrobSq Q) ^ 2 := by ring
        _ = matFrobSq P * matFrobSq Q := by rw [ha2, hb2]
    calc (∑ p : Fin n × Fin n, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖) ^ 2
        ≤ (∑ p : Fin n × Fin n, ‖P p.1 p.2‖ ^ 2) * (∑ p : Fin n × Fin n, ‖Q p.1 p.2‖ ^ 2) := h1
      _ = matFrobSq P * matFrobSq Q := by rw [hnormP, hnormQ]
      _ = (Real.sqrt (matFrobSq P) * Real.sqrt (matFrobSq Q)) ^ 2 := h2.symm
  have hcross : ∑ p : Fin n × Fin n, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖ ≤
      Real.sqrt (matFrobSq P) * Real.sqrt (matFrobSq Q) := by
    have h2 := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq hS0, Real.sqrt_sq (mul_nonneg ha0 hb0)] at h2
  have hpt : ∀ p : Fin n × Fin n, ‖P p.1 p.2 + Q p.1 p.2‖ ^ 2 ≤
      ‖P p.1 p.2‖ ^ 2 + 2 * (‖P p.1 p.2‖ * ‖Q p.1 p.2‖) + ‖Q p.1 p.2‖ ^ 2 := by
    intro p
    have hnt := norm_add_le (P p.1 p.2) (Q p.1 p.2)
    have hsq := pow_le_pow_left₀ (norm_nonneg (P p.1 p.2 + Q p.1 p.2)) hnt 2
    calc ‖P p.1 p.2 + Q p.1 p.2‖ ^ 2 ≤ (‖P p.1 p.2‖ + ‖Q p.1 p.2‖) ^ 2 := hsq
      _ = ‖P p.1 p.2‖ ^ 2 + 2 * (‖P p.1 p.2‖ * ‖Q p.1 p.2‖) + ‖Q p.1 p.2‖ ^ 2 := by ring
  have hsplit : ∑ p : Fin n × Fin n, (‖P p.1 p.2‖ ^ 2 + 2 * (‖P p.1 p.2‖ * ‖Q p.1 p.2‖) +
        ‖Q p.1 p.2‖ ^ 2) =
      matFrobSq P + 2 * (∑ p : Fin n × Fin n, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖) + matFrobSq Q := by
    have e1 : ∑ p : Fin n × Fin n, (‖P p.1 p.2‖ ^ 2 + 2 * (‖P p.1 p.2‖ * ‖Q p.1 p.2‖) +
        ‖Q p.1 p.2‖ ^ 2) =
        (∑ p : Fin n × Fin n, ‖P p.1 p.2‖ ^ 2) +
          (∑ p : Fin n × Fin n, 2 * (‖P p.1 p.2‖ * ‖Q p.1 p.2‖)) +
          (∑ p : Fin n × Fin n, ‖Q p.1 p.2‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e2 : (2 : ℝ) * ∑ p : Fin n × Fin n, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖ =
        ∑ p : Fin n × Fin n, 2 * (‖P p.1 p.2‖ * ‖Q p.1 p.2‖) := by
      rw [Finset.mul_sum]
    rw [e1, e2, hnormP, hnormQ]
  have htri : matFrobSq (P + Q) ≤
      matFrobSq P + 2 * (∑ p : Fin n × Fin n, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖) + matFrobSq Q := by
    rw [hnormPQ, ← hsplit]
    exact Finset.sum_le_sum fun p _ ↦ hpt p
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg ha0 hb0, ?_⟩
  have hexpand : (Real.sqrt (matFrobSq P) + Real.sqrt (matFrobSq Q)) ^ 2 =
      Real.sqrt (matFrobSq P) ^ 2 + 2 * (Real.sqrt (matFrobSq P) * Real.sqrt (matFrobSq Q)) +
        Real.sqrt (matFrobSq Q) ^ 2 := by ring
  rw [hexpand, ha2, hb2]
  linarith

private lemma matFrobSq_unitary_sub_one {n : ℕ} (A : Matrix.unitaryGroup (Fin n) ℂ) :
    matFrobSq (A.1 - 1) = 2 * ((n : ℝ) - (Matrix.trace A.1).re) := by
  have hA : A.1ᴴ * A.1 = 1 := (Unitary.mem_iff.mp A.2).1
  have hexp : (A.1 - 1)ᴴ * (A.1 - 1) = 1 - A.1ᴴ - A.1 + 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hA, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
    abel
  rw [matFrobSq_eq_trace, hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_one, Matrix.trace_conjTranspose, Fintype.card_fin]
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.star_def,
    Complex.conj_re]
  ring

private lemma sqrt_unitary_deficit_mul_le {n : ℕ} (A B : Matrix.unitaryGroup (Fin n) ℂ) :
    Real.sqrt ((n : ℝ) - (Matrix.trace (A * B).1).re) ≤
      Real.sqrt ((n : ℝ) - (Matrix.trace A.1).re) +
        Real.sqrt ((n : ℝ) - (Matrix.trace B.1).re) := by
  have hsplit : (A * B).1 - 1 = A.1 * (B.1 - 1) + (A.1 - 1) := by
    change A.1 * B.1 - 1 = A.1 * (B.1 - 1) + (A.1 - 1)
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  have htri := sqrt_matFrobSq_add_le (A.1 * (B.1 - 1)) (A.1 - 1)
  rw [← hsplit, matFrobSq_unitary_mul_left A (B.1 - 1),
    matFrobSq_unitary_sub_one (A * B), matFrobSq_unitary_sub_one B,
    matFrobSq_unitary_sub_one A] at htri
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_add] at htri
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact le_of_mul_le_mul_left (by linarith : Real.sqrt 2 * _ ≤ Real.sqrt 2 * _) hs2

private lemma unitary_deficit_inv_and_conj {n : ℕ} (g U : Matrix.unitaryGroup (Fin n) ℂ) :
    (Matrix.trace (U⁻¹).1).re = (Matrix.trace U.1).re ∧
      (Matrix.trace (g * U * g⁻¹).1).re = (Matrix.trace U.1).re := by
  have hinv : (U⁻¹).1 = U.1ᴴ := rfl
  constructor
  · rw [hinv, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  · change (Matrix.trace (g.1 * U.1 * g.1ᴴ)).re = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hg : g.1ᴴ * g.1 = 1 := (Unitary.mem_iff.mp g.2).1
    rw [hg, Matrix.one_mul]

private lemma five_term_sq_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

/-- **GD3a (`su2_cube_bianchi_sqrt_deficit_le`, `Reading Log §62.58 (2)`):**
    For any 4D `SU(2)` configuration `U`, any plaquette `p = (x, (μ, ν))`, and any third axis
    `ρ ∉ {μ, ν}`, the 3-cube non-Abelian Bianchi identity + unitary Frobenius triangle inequality
    yields BOTH the subadditive square-root inequality
      `√(2 - Re Tr U_p) ≤ ∑_{i : Fin 5} √(2 - Re Tr U_{q_i})`
    and the 5-term Cauchy–Schwarz quadratic bound
      `2 - Re Tr U_p ≤ 5 * ∑_{i : Fin 5} (2 - Re Tr U_{q_i})`. -/
theorem su2_cube_bianchi_sqrt_deficit_le {N : Fin 4 → ℕ}
    (U : Link4D N → SU2Group) (p : Plaquette4D N) (ρ : Fin 4)
    (hρμ : ρ ≠ p.2.1.1) (hρν : ρ ≠ p.2.1.2) :
    Real.sqrt (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ≤
      ∑ i : Fin 5,
        Real.sqrt (2 - charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρμ hρν i))) ∧
    2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤
      5 * ∑ i : Fin 5,
        (2 - charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρμ hρν i))) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  have hμν : μ ≠ ν := ne_of_lt hlt
  have hbi := cube_bianchi_product_4D U x hμν hρμ.symm hρν.symm
  have htr : ∀ g : SU2Group, charPlaq SU2Group su2FundRep g = (Matrix.trace g.1.1).re :=
    fun _ ↦ rfl
  let F2 : SU2Group := U (x, μ) * orientedLoop4D U (shiftSite4D x μ) ν ρ * (U (x, μ))⁻¹
  let F3 : SU2Group := U (x, ν) * orientedLoop4D U (shiftSite4D x ν) μ ρ * (U (x, ν))⁻¹
  let F4 : SU2Group := U (x, ρ) * orientedLoop4D U (shiftSite4D x ρ) μ ν * (U (x, ρ))⁻¹
  let F5 : SU2Group := orientedLoop4D U x μ ρ
  let F6 : SU2Group := orientedLoop4D U x ν ρ
  have hhol_eq : plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩) = F2 * F5 * F4 * F6⁻¹ * F3⁻¹ := hbi
  have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h1 : Real.sqrt (2 - (Matrix.trace (F2 * F5 * F4 * F6⁻¹ * F3⁻¹).1.1).re) ≤
      Real.sqrt (2 - (Matrix.trace (F2 * F5 * F4 * F6⁻¹).1.1).re) +
        Real.sqrt (2 - (Matrix.trace (F3⁻¹).1.1).re) := by
    have h := sqrt_unitary_deficit_mul_le (F2 * F5 * F4 * F6⁻¹).1 (F3⁻¹).1
    rw [hcast2] at h
    exact h
  have h2 : Real.sqrt (2 - (Matrix.trace (F2 * F5 * F4 * F6⁻¹).1.1).re) ≤
      Real.sqrt (2 - (Matrix.trace (F2 * F5 * F4).1.1).re) +
        Real.sqrt (2 - (Matrix.trace (F6⁻¹).1.1).re) := by
    have h := sqrt_unitary_deficit_mul_le (F2 * F5 * F4).1 (F6⁻¹).1
    rw [hcast2] at h
    exact h
  have h3 : Real.sqrt (2 - (Matrix.trace (F2 * F5 * F4).1.1).re) ≤
      Real.sqrt (2 - (Matrix.trace (F2 * F5).1.1).re) +
        Real.sqrt (2 - (Matrix.trace F4.1.1).re) := by
    have h := sqrt_unitary_deficit_mul_le (F2 * F5).1 F4.1
    rw [hcast2] at h
    exact h
  have h4 : Real.sqrt (2 - (Matrix.trace (F2 * F5).1.1).re) ≤
      Real.sqrt (2 - (Matrix.trace F2.1.1).re) +
        Real.sqrt (2 - (Matrix.trace F5.1.1).re) := by
    have h := sqrt_unitary_deficit_mul_le F2.1 F5.1
    rw [hcast2] at h
    exact h
  have htr_F2 : (Matrix.trace F2.1.1).re =
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν),
        hlt⟩) ρ hρμ hρν 0)) := by
    have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρμ hρν 0 =
        mkOrderedPlaq4D (shiftSite4D x μ) ν ρ hρν.symm := rfl
    rw [hface, charPlaq_plaquetteHolonomy4D_mkOrderedPlaq4D, ← htr F2]
    exact charPlaq_conj SU2Group su2FundRep (U (x, μ)) (orientedLoop4D U (shiftSite4D x μ) ν ρ)
  have htr_F3 : (Matrix.trace (F3⁻¹).1.1).re =
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν),
        hlt⟩) ρ hρμ hρν 1)) := by
    have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρμ hρν 1 =
        mkOrderedPlaq4D (shiftSite4D x ν) μ ρ hρμ.symm := rfl
    rw [hface, charPlaq_plaquetteHolonomy4D_mkOrderedPlaq4D, ← htr F3⁻¹,
      charPlaq_inv SU2Group su2FundRep]
    exact charPlaq_conj SU2Group su2FundRep (U (x, ν)) (orientedLoop4D U (shiftSite4D x ν) μ ρ)
  have htr_F4 : (Matrix.trace F4.1.1).re =
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν),
        hlt⟩) ρ hρμ hρν 2)) := by
    have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρμ hρν 2 =
        (shiftSite4D x ρ, ⟨(μ, ν), hlt⟩) := rfl
    rw [hface, ← htr F4]
    exact charPlaq_conj SU2Group su2FundRep (U (x, ρ)) (orientedLoop4D U (shiftSite4D x ρ) μ ν)
  have htr_F5 : (Matrix.trace F5.1.1).re =
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν),
        hlt⟩) ρ hρμ hρν 3)) := by
    have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρμ hρν 3 =
        mkOrderedPlaq4D x μ ρ hρμ.symm := rfl
    rw [hface, charPlaq_plaquetteHolonomy4D_mkOrderedPlaq4D]
    rfl
  have htr_F6 : (Matrix.trace (F6⁻¹).1.1).re =
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν),
        hlt⟩) ρ hρμ hρν 4)) := by
    have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρμ hρν 4 =
        mkOrderedPlaq4D x ν ρ hρν.symm := rfl
    rw [hface, charPlaq_plaquetteHolonomy4D_mkOrderedPlaq4D, ← htr F6⁻¹]
    exact charPlaq_inv SU2Group su2FundRep (orientedLoop4D U x ν ρ)
  have hsqrt_le :
      Real.sqrt (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩))) ≤
      ∑ i : Fin 5,
        Real.sqrt (2 - charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρμ hρν i))) := by
    rw [Fin.sum_univ_five, hhol_eq, htr, ← htr_F2, ← htr_F3, ← htr_F4, ← htr_F5, ← htr_F6]
    linarith
  refine ⟨hsqrt_le, ?_⟩
  have hdef_nn : ∀ g : SU2Group, 0 ≤ 2 - charPlaq SU2Group su2FundRep g := fun g ↦ by
    have h0 := matFrobSq_nonneg (g.1.1 - 1)
    rw [matFrobSq_unitary_sub_one g.1] at h0
    change 0 ≤ 2 - (Matrix.trace g.1.1).re
    norm_num at h0
    linarith
  have hsq1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt (hdef_nn _), Fin.sum_univ_five] at hsq1
  have hcs := five_term_sq_le
    (Real.sqrt (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ,
      ν), hlt⟩) ρ hρμ hρν 0))))
    (Real.sqrt (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ,
      ν), hlt⟩) ρ hρμ hρν 1))))
    (Real.sqrt (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ,
      ν), hlt⟩) ρ hρμ hρν 2))))
    (Real.sqrt (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ,
      ν), hlt⟩) ρ hρμ hρν 3))))
    (Real.sqrt (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ,
      ν), hlt⟩) ρ hρμ hρν 4))))
  rw [Real.sq_sqrt (hdef_nn _), Real.sq_sqrt (hdef_nn _), Real.sq_sqrt (hdef_nn _),
    Real.sq_sqrt (hdef_nn _), Real.sq_sqrt (hdef_nn _)] at hcs
  rw [Fin.sum_univ_five]
  linarith

/-- Generic removed-plaquette + two-hyperplane GD + 3-line Jensen coupling-free exponential moment
    bound `E[exp (θ (s 1 - s U_p))] ≤ exp (25 * r)` for ANY compact group with isometric
    `2 * r`-dimensional embedding and 3-cube 5-face deficit bound `s 1 - s U_p ≤ 5 ∑ (s 1 -
      s U_{q_i})`. -/
private lemma wilson_exp_plaquette_deficit_le_exp25r_of_embedding
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N)
    {m₁ m₂ : ℕ} (hN1 : N p.2.1.1 = 2 * m₁) (hm1 : 2 ≤ m₁)
    (hN2 : N p.2.1.2 = 2 * m₂) (hm2 : 2 ≤ m₂)
    (ρ : Fin 4) (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) (hNρ : 2 ≤ N ρ)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {r : ℕ} (ι : G → Fin (2 * r) → ℝ) (hι : ∀ k, Continuous (fun g ↦ ι g k))
    (hι_eq : ∀ A B : G, s (B * A⁻¹) = s 1 - ∑ k : Fin (2 * r), (ι A k - ι B k) ^ 2)
    (hBianchi : ∀ U : Link4D N → G,
      s 1 - s (plaquetteHolonomy4D U p) ≤
        5 * ∑ i : Fin 5, (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i))))
    {β θ : ℝ} (hβ : 0 < β) (_hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D G s β N
        (fun U ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D U p)))) ≤
      Real.exp (25 * (r : ℝ)) := by
  have hdef_nn : ∀ g : G, 0 ≤ s 1 - s g := fun g ↦ by
    have h := hι_eq 1 g
    rw [inv_one, mul_one] at h
    have hsq : 0 ≤ ∑ k : Fin (2 * r), (ι 1 k - ι g k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  -- Step 1: reduce `θ ≤ β` to `θ = β`
  have hred : ymExpect4D G s β N (fun U ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D U p)))) ≤
      ymExpect4D G s β N (fun U ↦ Real.exp (β * (s 1 - s (plaquetteHolonomy4D U p)))) := by
    refine ymExpect4D_mono G hs β N
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))))
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))))) fun U ↦ ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθβ (hdef_nn _))
  refine hred.trans ?_
  -- Step 2: removed-plaquette ensemble `w' U = exp (∑_{q ≠ p} β s(U_q))`
  let w' : (Link4D N → G) → ℝ := fun U ↦
    Real.exp (∑ q : Plaquette4D N, (if q = p then 0 else β) * s (plaquetteHolonomy4D U q))
  have hw'_cont : Continuous w' :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun q _ ↦
      continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G q)))
  have hw'_pos : ∀ U, 0 < w' U := fun U ↦ Real.exp_pos _
  let Z' : ℝ := ∫ U : Link4D N → G, w' U ∂(linkHaar4D G N)
  have hZ'_pos : 0 < Z' := by
    obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw'_cont.continuousOn
    have hle := integral_mono (integrable_const (w' U₀))
      (integrable_continuous_linkHaar4D G hw'_cont) (fun U ↦ hU₀ (Set.mem_univ U))
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hw'_pos U₀) hle
  -- Check that every one of the 5 other faces `q_i` is distinct from `p`
  have hne_p : ∀ i : Fin 5, cubeOtherFaces4D p ρ hρ1 hρ2 i ≠ p := by
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    intro i heq
    have hne_plane : ∀ (y : Site4D N) (a b : Fin 4) (hab : a ≠ b),
        (a = ρ ∨ b = ρ) → mkOrderedPlaq4D y a b hab ≠ (x, ⟨(μ, ν), hlt⟩) := by
      intro y a b hab hρab hEq
      unfold mkOrderedPlaq4D at hEq
      split_ifs at hEq
      · have h1 := congrArg (fun q : Plaquette4D N ↦ q.2.1.1) hEq
        have h2 := congrArg (fun q : Plaquette4D N ↦ q.2.1.2) hEq
        dsimp only at h1 h2
        rcases hρab with rfl | rfl
        · exact hρ1 h1
        · exact hρ2 h2
      · have h1 := congrArg (fun q : Plaquette4D N ↦ q.2.1.1) hEq
        have h2 := congrArg (fun q : Plaquette4D N ↦ q.2.1.2) hEq
        dsimp only at h1 h2
        rcases hρab with rfl | rfl
        · exact hρ2 h2
        · exact hρ1 h1
    fin_cases i
    · exact hne_plane (shiftSite4D x μ) ν ρ hρ2.symm (Or.inr rfl) heq
    · exact hne_plane (shiftSite4D x ν) μ ρ hρ1.symm (Or.inr rfl) heq
    · have heq' : ((shiftSite4D x ρ, ⟨(μ, ν), hlt⟩) : Plaquette4D N) = (x, ⟨(μ, ν), hlt⟩) := heq
      have hx : shiftSite4D x ρ ρ = x ρ := congrFun (congrArg Prod.fst heq') ρ
      have hx2 : x ρ + 1 = x ρ := by
        unfold shiftSite4D at hx
        rwa [Function.update_self] at hx
      have h10 : (1 : ZMod (N ρ)) = 0 := by linear_combination hx2
      have hval := congrArg ZMod.val h10
      rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < N ρ)] at hval
      exact Nat.one_ne_zero hval
    · exact hne_plane x μ ρ hρ1.symm (Or.inr rfl) heq
    · exact hne_plane x ν ρ hρ2.symm (Or.inr rfl) heq
  -- Helper: in the `p`-removed ensemble, any face `q ≠ p` that shares axis `α` and `α`-coord with
  -- `p`
  -- has `E'[β (s 1 - s U_q)] ≤ r` via GD across `Π_α`
  have hface_mean : ∀ (α : Fin 4) {m_α : ℕ} (_hNα : N α = 2 * m_α) (_hmα : 2 ≤ m_α)
      (_hpα : p.2.1.1 = α ∨ p.2.1.2 = α) (q : Plaquette4D N) (_hqne : q ≠ p)
      (_hqα : q.2.1.1 = α ∨ q.2.1.2 = α) (_hcoord : q.1 α = p.1 α),
      (∫ U : Link4D N → G, w' U * (β * (s 1 - s
        (plaquetteHolonomy4D U q))) ∂(linkHaar4D G N)) / Z' ≤
        (r : ℝ) := by
    intro α m_α hNα hmα hpα q hqne hqα hcoord
    let j : ZMod (N α) := p.1 α - ((m_α - 1 : ℕ) : ZMod (N α))
    let p' : Plaquette4D N := (shiftAxisSite4D α (-j) p.1, p.2)
    let q' : Plaquette4D N := (shiftAxisSite4D α (-j) q.1, q.2)
    have hp'_val : (p'.1 α).val = m_α - 1 := by
      simp only [p', shiftAxisSite4D, Function.update_self, j]
      have heq : p.1 α + -(p.1 α - ((m_α - 1 : ℕ) : ZMod (N α))) = ((m_α - 1 : ℕ) : ZMod (N α)) :=
        by
        ring
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
    have hq'_val : (q'.1 α).val = m_α - 1 := by
      simp only [q', shiftAxisSite4D, Function.update_self, hcoord, j]
      have heq : p.1 α + -(p.1 α - ((m_α - 1 : ℕ) : ZMod (N α))) = ((m_α - 1 : ℕ) : ZMod (N α)) :=
        by
        ring
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
    have hp'_cross : isCrossPlaqPi4D α m_α p' := ⟨hpα, hp'_val⟩
    have hq'_cross : isCrossPlaqPi4D α m_α q' := ⟨hqα, hq'_val⟩
    have hq'_ne : q' ≠ p' := by
      intro heq
      apply hqne
      have h1 : q.1 = p.1 := (shiftAxisSiteEquiv4D α (-j)).injective (congrArg Prod.fst heq)
      have h2 := congrArg Prod.snd heq
      exact Prod.ext h1 h2
    -- Shifted `w_sh` pulls back to `w'` via `shiftAxisConf4D α j`
    let c_cross : Plaquette4D N → ℝ := fun r' ↦ if r' = p' then 0 else β
    let w_sh : (Link4D N → G) → ℝ := fun U ↦
      Real.exp (∑ r' : Plaquette4D N,
        (if isCrossPlaqPi4D α m_α r' ∨ isCrossPlaqPiPrime4D α m_α r' then c_cross r' else β) *
          s (plaquetteHolonomy4D U r'))
    have hshift_p : shiftAxisSite4D α j p'.1 = p.1 := by
      funext μ; simp only [p', shiftAxisSite4D]
      by_cases hμ : μ = α
      · subst hμ; simp only [Function.update_self, neg_add_cancel_right]
      · simp only [Function.update_of_ne hμ]
    have hshift_q : shiftAxisSite4D α j q'.1 = q.1 := by
      funext μ; simp only [q', shiftAxisSite4D]
      by_cases hμ : μ = α
      · subst hμ; simp only [Function.update_self, neg_add_cancel_right]
      · simp only [Function.update_of_ne hμ]
    have hw_sh_eq : ∀ U : Link4D N → G, w_sh (shiftAxisConf4D α j U) = w' U := by
      intro U
      simp only [w', w_sh]
      congr 1
      let eqP : Plaquette4D N ≃ Plaquette4D N := (shiftAxisSiteEquiv4D α j).prodCongr (Equiv.refl _)
      have hheq : ∀ r' : Plaquette4D N,
          (if isCrossPlaqPi4D α m_α r' ∨ isCrossPlaqPiPrime4D α m_α r' then c_cross r' else β) *
            s (plaquetteHolonomy4D (shiftAxisConf4D α j U) r') =
          (if eqP r' = p then 0 else β) * s (plaquetteHolonomy4D U (eqP r')) := by
        intro r'
        rw [plaquetteHolonomy4D_shiftAxisConf4D]
        have heq_iff : eqP r' = p ↔ r' = p' := by
          constructor
          · intro h
            apply Prod.ext
            · exact (shiftAxisSiteEquiv4D α j).injective
                ((congrArg Prod.fst h).trans hshift_p.symm)
            · have h2 := congrArg Prod.snd h
              exact h2
          · intro h; subst h
            exact Prod.ext hshift_p rfl
        by_cases hr : r' = p'
        · subst hr
          have h1 : eqP p' = p := heq_iff.mpr rfl
          have hcr : isCrossPlaqPi4D α m_α p' ∨ isCrossPlaqPiPrime4D α m_α p' := Or.inl hp'_cross
          simp only [h1, hcr, c_cross, ↓reduceIte, zero_mul]
        · have h1 : eqP r' ≠ p := fun h ↦ hr (heq_iff.mp h)
          simp only [h1, hr, c_cross, ↓reduceIte, ite_self]
          rfl
      calc ∑ r' : Plaquette4D N,
            (if isCrossPlaqPi4D α m_α r' ∨ isCrossPlaqPiPrime4D α m_α r' then c_cross r' else β) *
              s (plaquetteHolonomy4D (shiftAxisConf4D α j U) r')
          = ∑ r' : Plaquette4D N,
              (if eqP r' = p then 0 else β) * s (plaquetteHolonomy4D U (eqP r')) :=
            Finset.sum_congr rfl fun r' _ ↦ hheq r'
        _ = ∑ r'' : Plaquette4D N,
              (if r'' = p then 0 else β) * s (plaquetteHolonomy4D U r'') :=
            Equiv.sum_comp eqP (fun r'' ↦ (if r'' = p then 0 else β) * s
              (plaquetteHolonomy4D U r''))
    have hshift_int : ∀ (F : (Link4D N → G) → ℝ),
        ∫ U : Link4D N → G, F (shiftAxisConf4D α j U) ∂(linkHaar4D G N) =
          ∫ U : Link4D N → G, F U ∂(linkHaar4D G N) := by
      intro F
      let e : (Link4D N → G) ≃ᵐ (Link4D N → G) :=
        MeasurableEquiv.piCongrLeft (fun _ ↦ G) (shiftAxisLinkEquiv4D α j).symm
      have hmp : MeasurePreserving e (linkHaar4D G N) (linkHaar4D G N) :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
          (shiftAxisLinkEquiv4D α j).symm
      conv_rhs => rw [← hmp.map_eq, e.measurableEmbedding.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      have he : e U = shiftAxisConf4D α j U := by
        funext l
        have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Link4D N ↦ G)
          (shiftAxisLinkEquiv4D (N := N) α j).symm U (shiftAxisLinkEquiv4D α j l)
        rw [Equiv.symm_apply_apply] at h1
        exact h1
      change F (shiftAxisConf4D α j U) = F (e U)
      rw [he]
    have hZ'_eq : Z' = ∫ U : Link4D N → G, w_sh U ∂(linkHaar4D G N) := by
      rw [← hshift_int w_sh]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (hw_sh_eq U).symm)
    have hq_shift : ∀ U : Link4D N → G,
        plaquetteHolonomy4D (shiftAxisConf4D α j U) q' = plaquetteHolonomy4D U q := fun U ↦ by
      rw [plaquetteHolonomy4D_shiftAxisConf4D]
      exact congrArg (plaquetteHolonomy4D U) (Prod.ext hshift_q rfl)
    have hpull_num :
        ∫ U : Link4D N → G, w' U * (β * (s 1 - s (plaquetteHolonomy4D U q))) ∂(linkHaar4D G N) =
        ∫ U : Link4D N → G, w_sh U * (β * (s 1 - s
          (plaquetteHolonomy4D U q'))) ∂(linkHaar4D G N) := by
      rw [← hshift_int (fun U ↦ w_sh U * (β * (s 1 - s (plaquetteHolonomy4D U q'))))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      change w' U * (β * (s 1 - s (plaquetteHolonomy4D U q))) =
        w_sh (shiftAxisConf4D α j U) *
          (β * (s 1 - s (plaquetteHolonomy4D (shiftAxisConf4D α j U) q')))
      rw [hw_sh_eq U, hq_shift U]
    have hZ'_pos_sh : 0 < ∫ U : Link4D N → G, w_sh U ∂(linkHaar4D G N) := by
      rw [← hZ'_eq]; exact hZ'_pos
    have hw_sh_cont : Continuous w_sh :=
      Real.continuous_exp.comp (continuous_finsetSum _ fun r' _ ↦
        continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G r')))
    have hX_cont : Continuous (fun U : Link4D N → G ↦ β * (s 1 - s (plaquetteHolonomy4D U q'))) :=
      continuous_const.mul (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G q')))
    have hmean_sh :
        (∫ U : Link4D N → G, w_sh U * (β * (s 1 - s
          (plaquetteHolonomy4D U q'))) ∂(linkHaar4D G N)) /
          (∫ U : Link4D N → G, w_sh U ∂(linkHaar4D G N)) ≤ (r : ℝ) := by
      refine mean_le_of_mgf_inv_pow (r := r) fun t ht0 ht1 ↦ ?_
      let θ_fn : Plaquette4D N → ℝ := fun r' ↦ if r' = q' then t else 0
      have hmgf := wilson_modified_layer_mgf_of_embedding α hNα hmα hs hs_conj hs_inv
        ι hι hι_eq β c_cross (fun r' ↦ by simp only [c_cross]; split_ifs; exacts [le_rfl, hβ.le])
        θ_fn (fun r' _ ↦ by simp only [θ_fn]; split_ifs; exacts [ht0.le, le_rfl])
        (fun r' _ ↦ by simp only [θ_fn]; split_ifs; exacts [ht1, zero_lt_one])
      have hsum_eq : ∀ U : Link4D N → G,
          ∑ r' ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) α m_α),
            θ_fn r' * (c_cross r' * (s 1 - s (plaquetteHolonomy4D U r'))) =
          t * (β * (s 1 - s (plaquetteHolonomy4D U q'))) := by
        intro U
        rw [Finset.sum_eq_single q']
        · simp [θ_fn, c_cross, hq'_ne]
        · intro r' _ hr'; simp [θ_fn, hr']
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q', hq'_cross⟩) hnot
      have hprod_eq :
          ∏ r' ∈ Finset.univ.filter (isCrossPlaqPi4D (N := N) α m_α), ((1 - θ_fn r') ^ r)⁻¹ =
          ((1 - t) ^ r)⁻¹ := by
        rw [Finset.prod_eq_single q']
        · simp [θ_fn]
        · intro r' _ hr'; simp [θ_fn, hr']
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q', hq'_cross⟩) hnot
      dsimp only at hmgf
      simp_rw [hsum_eq] at hmgf
      rw [hprod_eq] at hmgf
      have hlin :
          (∫ U : Link4D N → G, w_sh U * (1 + t * (β * (s 1 - s (plaquetteHolonomy4D U q'))))
              ∂(linkHaar4D G N)) / (∫ U : Link4D N → G, w_sh U ∂(linkHaar4D G N)) ≤
          (∫ U : Link4D N → G, w_sh U * Real.exp (t * (β * (s 1 - s (plaquetteHolonomy4D U q'))))
              ∂(linkHaar4D G N)) / (∫ U : Link4D N → G, w_sh U ∂(linkHaar4D G N)) := by
        refine div_le_div_of_nonneg_right ?_ hZ'_pos_sh.le
        refine integral_mono
          (integrable_continuous_linkHaar4D G (hw_sh_cont.mul (continuous_const.add
            (continuous_const.mul hX_cont))))
          (integrable_continuous_linkHaar4D G (hw_sh_cont.mul (Real.continuous_exp.comp
            (continuous_const.mul hX_cont))))
          fun U ↦ mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (t * (β * (s 1 - s (plaquetteHolonomy4D U q'))))])
            (Real.exp_pos _).le
      have hsplit :
          (∫ U : Link4D N → G, w_sh U * (1 + t * (β * (s 1 - s (plaquetteHolonomy4D U q'))))
              ∂(linkHaar4D G N)) / (∫ U : Link4D N → G, w_sh U ∂(linkHaar4D G N)) =
          1 + t * ((∫ U : Link4D N → G, w_sh U * (β * (s 1 - s (plaquetteHolonomy4D U q')))
              ∂(linkHaar4D G N)) / (∫ U : Link4D N → G, w_sh U ∂(linkHaar4D G N))) := by
        have hadd : (fun U : Link4D N → G ↦ w_sh U * (1 + t * (β * (s 1 - s
          (plaquetteHolonomy4D U q'))))) =
            fun U ↦ w_sh U + t * (w_sh U * (β * (s 1 - s (plaquetteHolonomy4D U q')))) := by
          funext U; ring
        have hI1 : Integrable (fun U : Link4D N → G ↦ w_sh U) (linkHaar4D G N) :=
          integrable_continuous_linkHaar4D G hw_sh_cont
        have hI2 : Integrable (fun U : Link4D N → G ↦
            t * (w_sh U * (β * (s 1 - s (plaquetteHolonomy4D U q'))))) (linkHaar4D G N) :=
          (integrable_continuous_linkHaar4D G (hw_sh_cont.mul hX_cont)).const_mul t
        rw [hadd, integral_add hI1 hI2, integral_const_mul, add_div, div_self hZ'_pos_sh.ne',
          mul_div_assoc]
      rw [← hsplit]
      exact hlin.trans hmgf
    rw [hZ'_eq, hpull_num]
    exact hmean_sh
  -- Apply `hface_mean` to all 5 faces: `i = 1, 2, 3` along `p.2.1.1`; `i = 0, 4` along `p.2.1.2`
  have h5 : ∀ i : Fin 5,
      (∫ U : Link4D N → G, w' U *
          (β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i))))
          ∂(linkHaar4D G N)) / Z' ≤ (r : ℝ) := by
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    have hμν : μ ≠ ν := ne_of_lt hlt
    intro i
    fin_cases i
    · refine hface_mean ν hN2 hm2 (Or.inr rfl) _ (hne_p 0) ?_ ?_
      · unfold cubeOtherFaces4D mkOrderedPlaq4D; dsimp only; split_ifs <;> simp
      · unfold cubeOtherFaces4D mkOrderedPlaq4D; dsimp only; split_ifs <;>
          simp [shiftSite4D, Function.update_of_ne hμν.symm]
    · refine hface_mean μ hN1 hm1 (Or.inl rfl) _ (hne_p 1) ?_ ?_
      · unfold cubeOtherFaces4D mkOrderedPlaq4D; dsimp only; split_ifs <;> simp
      · unfold cubeOtherFaces4D mkOrderedPlaq4D; dsimp only; split_ifs <;>
          simp [shiftSite4D, Function.update_of_ne hμν]
    · refine hface_mean μ hN1 hm1 (Or.inl rfl) _ (hne_p 2) (Or.inl rfl) ?_
      simp [cubeOtherFaces4D, shiftSite4D, Function.update_of_ne hρ1.symm]
    · refine hface_mean μ hN1 hm1 (Or.inl rfl) _ (hne_p 3) ?_ ?_
      · unfold cubeOtherFaces4D mkOrderedPlaq4D; dsimp only; split_ifs <;> simp
      · unfold cubeOtherFaces4D mkOrderedPlaq4D; dsimp only; split_ifs <;> rfl
    · refine hface_mean ν hN2 hm2 (Or.inr rfl) _ (hne_p 4) ?_ ?_
      · unfold cubeOtherFaces4D mkOrderedPlaq4D; dsimp only; split_ifs <;> simp
      · unfold cubeOtherFaces4D mkOrderedPlaq4D; dsimp only; split_ifs <;> rfl
  -- Step 3: `E'[X_p] ≤ 25 * r`
  let Xp : (Link4D N → G) → ℝ := fun U ↦ β * (s 1 - s (plaquetteHolonomy4D U p))
  have hXp_cont : Continuous Xp :=
    continuous_const.mul (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))
  let μ_p : ℝ := (∫ U : Link4D N → G, w' U * Xp U ∂(linkHaar4D G N)) / Z'
  have hμ_le : μ_p ≤ 25 * (r : ℝ) := by
    have hpt : ∀ U : Link4D N → G,
        w' U * Xp U ≤
          5 * ∑ i : Fin 5, w' U *
            (β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i)))) := by
      intro U
      have hb := mul_le_mul_of_nonneg_left (hBianchi U) hβ.le
      have hb' : Xp U ≤ 5 * ∑ i : Fin 5,
          β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i))) := by
        simp only [Xp]
        rw [← Finset.mul_sum]
        linarith
      have hm := mul_le_mul_of_nonneg_left hb' (hw'_pos U).le
      have hfac : w' U * ∑ i : Fin 5,
            β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i))) =
          ∑ i : Fin 5, w' U *
            (β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i)))) :=
        Finset.mul_sum _ _ _
      calc w' U * Xp U
          ≤ w' U * (5 * ∑ i : Fin 5,
              β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i)))) := hm
        _ = 5 * (w' U * ∑ i : Fin 5,
              β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i)))) := by ring
        _ = 5 * ∑ i : Fin 5, w' U *
              (β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i)))) := by
            rw [hfac]
    have hint_rhs : Integrable (fun U : Link4D N → G ↦
        5 * ∑ i : Fin 5, w' U *
          (β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i)))))
        (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        hw'_cont.mul (continuous_const.mul (continuous_const.sub
          (hs.comp (continuous_plaquetteHolonomy4D G _))))))
    have hint_i : ∀ i : Fin 5, Integrable (fun U : Link4D N → G ↦ w' U *
        (β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i)))))
        (linkHaar4D G N) := fun i ↦
      integrable_continuous_linkHaar4D G (hw'_cont.mul (continuous_const.mul
        (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G _)))))
    have hint_lhs : Integrable (fun U : Link4D N → G ↦ w' U * Xp U) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G (hw'_cont.mul hXp_cont)
    have hle_int : ∫ U : Link4D N → G, w' U * Xp U ∂(linkHaar4D G N) ≤
        ∫ U : Link4D N → G, 5 * ∑ i : Fin 5, w' U *
          (β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i))))
          ∂(linkHaar4D G N) :=
      integral_mono hint_lhs hint_rhs hpt
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i] at hle_int
    have hdiv := div_le_div_of_nonneg_right hle_int hZ'_pos.le
    rw [mul_div_assoc, Finset.sum_div] at hdiv
    have hsum5 : ∑ i : Fin 5,
        (∫ U : Link4D N → G, w' U *
            (β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i))))
            ∂(linkHaar4D G N)) / Z' ≤ 5 * (r : ℝ) := by
      have hle5 : ∑ i : Fin 5,
          (∫ U : Link4D N → G, w' U *
              (β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i))))
              ∂(linkHaar4D G N)) / Z' ≤ ∑ _i : Fin 5, (r : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ h5 i
      have hconst : ∑ _i : Fin 5, (r : ℝ) = 5 * (r : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      exact hle5.trans_eq hconst
    calc μ_p
        ≤ 5 * ∑ i : Fin 5,
            (∫ U : Link4D N → G, w' U *
              (β * (s 1 - s (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i))))
              ∂(linkHaar4D G N)) / Z' := hdiv
      _ ≤ 5 * (5 * (r : ℝ)) := mul_le_mul_of_nonneg_left hsum5 (by norm_num)
      _ = 25 * (r : ℝ) := by ring
  -- Step 4: 3-line Jensen `E'[exp (-X_p)] ≥ exp (-μ_p)` using `Real.add_one_le_exp`
  have hjensen : Real.exp (-μ_p) ≤
      (∫ U : Link4D N → G, w' U * Real.exp (-Xp U) ∂(linkHaar4D G N)) / Z' := by
    have hpt : ∀ U : Link4D N → G,
        Real.exp (-μ_p) * (w' U * (1 + μ_p - Xp U)) ≤ w' U * Real.exp (-Xp U) := by
      intro U
      have h1 := Real.add_one_le_exp (μ_p - Xp U)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-μ_p)).le
      rw [← Real.exp_add] at h2
      have harg : -μ_p + (μ_p - Xp U) = -Xp U := by ring
      rw [harg] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (hw'_pos U).le
      linarith
    have hintL : Integrable (fun U : Link4D N → G ↦
        Real.exp (-μ_p) * (w' U * (1 + μ_p - Xp U))) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G (continuous_const.mul
        (hw'_cont.mul (continuous_const.sub hXp_cont)))
    have hintR : Integrable (fun U : Link4D N → G ↦ w' U * Real.exp (-Xp U)) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G (hw'_cont.mul (Real.continuous_exp.comp hXp_cont.neg))
    have hmono := integral_mono hintL hintR hpt
    rw [integral_const_mul] at hmono
    have hlin_eval : ∫ U : Link4D N → G, w' U * (1 + μ_p - Xp U) ∂(linkHaar4D G N) = Z' := by
      have heq : (fun U : Link4D N → G ↦ w' U * (1 + μ_p - Xp U)) =
          fun U ↦ (1 + μ_p) * w' U - w' U * Xp U := by funext U; ring
      have hJ1 : Integrable (fun U : Link4D N → G ↦ (1 + μ_p) * w' U) (linkHaar4D G N) :=
        (integrable_continuous_linkHaar4D G hw'_cont).const_mul (1 + μ_p)
      have hJ2 : Integrable (fun U : Link4D N → G ↦ w' U * Xp U) (linkHaar4D G N) :=
        integrable_continuous_linkHaar4D G (hw'_cont.mul hXp_cont)
      rw [heq, integral_sub hJ1 hJ2, integral_const_mul]
      have hμ_mul : ∫ U : Link4D N → G, w' U * Xp U ∂(linkHaar4D G N) = μ_p * Z' :=
        (div_eq_iff hZ'_pos.ne').mp rfl
      change (1 + μ_p) * Z' - ∫ U, w' U * Xp U ∂(linkHaar4D G N) = Z'
      rw [hμ_mul]
      ring
    rw [hlin_eval] at hmono
    exact (le_div_iff₀ hZ'_pos).mpr hmono
  -- Step 5: exact ratio identity `E[exp X_p] = (E'[exp (-X_p)])⁻¹ ≤ exp (25 * r)`
  have hboltz : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U = Real.exp (β * s 1) * (w' U * Real.exp (-Xp U)) := by
    intro U
    unfold wilsonBoltzmann4D wilsonAction4D
    simp only [w', Xp, ← Real.exp_add]
    congr 1
    rw [Finset.mul_sum]
    have hsum_split : ∑ q : Plaquette4D N, β * s (plaquetteHolonomy4D U q) =
        β * s (plaquetteHolonomy4D U p) +
          ∑ q : Plaquette4D N, (if q = p then 0 else β) * s (plaquetteHolonomy4D U q) := by
      have hadd : ∀ q : Plaquette4D N,
          β * s (plaquetteHolonomy4D U q) =
            (if q = p then β * s (plaquetteHolonomy4D U q) else 0) +
              (if q = p then 0 else β) * s (plaquetteHolonomy4D U q) := fun q ↦ by
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun q _ ↦ hadd q, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ p]
      simp
    rw [hsum_split]
    ring
  have hnum_boltz : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U * Real.exp (Xp U) = Real.exp (β * s 1) * w' U := by
    intro U
    rw [hboltz U]
    have hcancel : Real.exp (-Xp U) * Real.exp (Xp U) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (β * s 1) * (w' U * Real.exp (-Xp U)) * Real.exp (Xp U)
        = Real.exp (β * s 1) * w' U * (Real.exp (-Xp U) * Real.exp (Xp U)) := by ring
      _ = Real.exp (β * s 1) * w' U := by rw [hcancel, mul_one]
  have hden_pos : 0 < ∫ U : Link4D N → G, w' U * Real.exp (-Xp U) ∂(linkHaar4D G N) := by
    have hlow : 0 < Real.exp (-μ_p) * Z' := mul_pos (Real.exp_pos _) hZ'_pos
    exact lt_of_lt_of_le hlow ((le_div_iff₀ hZ'_pos).mp hjensen)
  have hinv_le : Z' / (∫ U : Link4D N → G, w' U * Real.exp (-Xp U) ∂(linkHaar4D G N)) ≤
      Real.exp μ_p := by
    rw [div_le_iff₀ hden_pos]
    have h1 := (le_div_iff₀ hZ'_pos).mp hjensen
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos μ_p).le
    have hcancel : Real.exp μ_p * Real.exp (-μ_p) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : Real.exp μ_p * (Real.exp (-μ_p) * Z') = Z' := by
      rw [← mul_assoc, hcancel, one_mul]
    rw [h3] at h2
    exact h2
  have hnum_int : ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * Real.exp (Xp U)
      ∂(linkHaar4D G N) =
      Real.exp (β * s 1) * ∫ U : Link4D N → G, w' U ∂(linkHaar4D G N) := by
    have hfun : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * Real.exp (Xp U)) =
        fun U ↦ Real.exp (β * s 1) * w' U := funext hnum_boltz
    rw [hfun, integral_const_mul]
  have hden_int : ∫ U : Link4D N → G, wilsonBoltzmann4D s β U ∂(linkHaar4D G N) =
      Real.exp (β * s 1) *
        ∫ U : Link4D N → G, w' U * Real.exp (-Xp U) ∂(linkHaar4D G N) := by
    have hfun : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) =
        fun U ↦ Real.exp (β * s 1) * (w' U * Real.exp (-Xp U)) := funext hboltz
    rw [hfun, integral_const_mul]
  have hexp_eq : ymExpect4D G s β N
      (fun U ↦ Real.exp (β * (s 1 - s (plaquetteHolonomy4D U p)))) =
      (∫ U : Link4D N → G, w' U ∂(linkHaar4D G N)) /
        (∫ U : Link4D N → G, w' U * Real.exp (-Xp U) ∂(linkHaar4D G N)) := by
    change (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * Real.exp (Xp U)
      ∂(linkHaar4D G N)) / (∫ U : Link4D N → G, wilsonBoltzmann4D s β U ∂(linkHaar4D G N)) = _
    rw [hnum_int, hden_int, mul_div_mul_left _ _ (Real.exp_pos (β * s 1)).ne']
  rw [hexp_eq]
  exact hinv_le.trans (Real.exp_le_exp.mpr hμ_le)

/-- **GD3b (`su2_exp_plaquette_deficit_le_exp50_4D`, `Reading Log §62.58 (2)` — Coupling-Free
    Upgrade Over `EvenBoxPlaquetteChessboard4D.su2_exp_plaquette_deficit_le_evenBox` `EB5`):**
    For EVERY `β > 0` (eliminating `EB5`'s `1 ≤ β`), EVERY `0 ≤ θ ≤ β`, and EVERY plaquette `p`
    whose two axes have even sides `≥ 4` with a third side `N ρ ≥ 2`:
      `ymExpect4D SU2Group charPlaq β N (fun U ↦ exp (θ * (2 - charPlaq (U_p)))) ≤ Real.exp 50`,
    eliminating `EB5`'s `su2RateConst * β ^ 24 = (6 π³)^16 * exp 384 * β^24`. -/
theorem su2_exp_plaquette_deficit_le_exp50_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (p : Plaquette4D N)
    {m₁ m₂ : ℕ} (hN1 : N p.2.1.1 = 2 * m₁) (hm1 : 2 ≤ m₁)
    (hN2 : N p.2.1.2 = 2 * m₂) (hm2 : 2 ≤ m₂)
    (ρ : Fin 4) (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) (hNρ : 2 ≤ N ρ)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ Real.exp (θ * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))) ≤
      Real.exp 50 := by
  have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  have h := wilson_exp_plaquette_deficit_le_exp25r_of_embedding p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    (charPlaq_inv SU2Group su2FundRep) (r := 2) su2QuatEmbed continuous_su2QuatEmbed
    su2QuatEmbed_dist_sq_eq
    (fun U ↦ by rw [h1]; exact (su2_cube_bianchi_sqrt_deficit_le U p ρ hρ1 hρ2).2)
    hβ hθ0 hθβ
  rw [h1] at h
  have h50 : 25 * ((2 : ℕ) : ℝ) = 50 := by norm_num
  rwa [h50] at h

/-- **GD3c (`su2_plaquette_largeField_exp50_4D`, Coupling-Free Large-Field Tail):**
    For EVERY `β > 0`, EVERY `δ : ℝ`, and EVERY plaquette `p` with even sides `≥ 4` along its two
    axes and `N ρ ≥ 2` along a third axis:
      `wilsonProb4D SU2Group charPlaq β N {U | δ ≤ 2 - charPlaq U_p} ≤ exp 50 * exp (-(β * δ))`. -/
theorem su2_plaquette_largeField_exp50_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (p : Plaquette4D N)
    {m₁ m₂ : ℕ} (hN1 : N p.2.1.1 = 2 * m₁) (hm1 : 2 ≤ m₁)
    (hN2 : N p.2.1.2 = 2 * m₂) (hm2 : 2 ≤ m₂)
    (ρ : Fin 4) (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) (hNρ : 2 ≤ N ρ)
    {β : ℝ} (hβ : 0 < β) (δ : ℝ) :
    wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β N
        {U | δ ≤ 2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)} ≤
      Real.exp 50 * Real.exp (-(β * δ)) := by
  have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  have hmom := su2_exp_plaquette_deficit_le_exp50_4D p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ hβ hβ.le le_rfl
  have hch := wilsonProb4D_deficit_le_of_expMoment (continuous_charPlaq SU2Group su2FundRep)
    β p (θ := β) (δ := δ) (K := Real.exp 50) hβ.le (by rw [h1]; exact hmom)
  rw [h1] at hch
  exact hch.trans (le_of_eq (mul_comm _ _))

/-- **GD3d (`sun_exp_plaquette_deficit_le_exp25nsq_4D`, Coupling-Free `SU(n)` Large-Field Moment):**
    For ALL `n : ℕ`, ALL `β > 0`, and ALL `0 ≤ θ ≤ β`:
      `ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N`
        `(fun U ↦ exp (θ * (n - Re Tr U_p))) ≤ Real.exp (25 * n²)`. -/
theorem sun_exp_plaquette_deficit_le_exp25nsq_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : ℕ) (p : Plaquette4D N)
    {m₁ m₂ : ℕ} (hN1 : N p.2.1.1 = 2 * m₁) (hm1 : 2 ≤ m₁)
    (hN2 : N p.2.1.2 = 2 * m₂) (hm2 : 2 ≤ m₂)
    (ρ : Fin 4) (hρ1 : ρ ≠ p.2.1.1) (hρ2 : ρ ≠ p.2.1.2) (hNρ : 2 ≤ N ρ)
    {β θ : ℝ} (hβ : 0 < β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n)) β N
        (fun U ↦ Real.exp
          (θ * ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p)))) ≤
      Real.exp (25 * ((n : ℝ) ^ 2)) := by
  have h1 : charPlaq (SUNGroup n) (sunFundRep n) 1 = (n : ℝ) := by
    unfold charPlaq ContUnitaryRep.char sunFundRep; simp [Matrix.trace, Matrix.diag]
  have hsun_emb : ∀ k : Fin (2 * (n * n)), Continuous (fun U : SUNGroup n ↦
    sunMatrixEmbed n U k) := by
    intro k
    have hmat : Continuous (fun U : SUNGroup n ↦ (U.1.1 : Matrix (Fin n) (Fin n) ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hentry : ∀ i j : Fin n, Continuous (fun U : SUNGroup n ↦ U.1.1 i j) := fun i j ↦
      (continuous_apply j).comp ((continuous_apply i).comp hmat)
    have hfun : (fun U : SUNGroup n ↦ sunMatrixEmbed n U k) =
        if ((sunIdxEquiv n).symm k).2 = 0
        then (fun U : SUNGroup n ↦
          (U.1.1 ((sunIdxEquiv n).symm k).1.1 ((sunIdxEquiv n).symm k).1.2).re / Real.sqrt 2)
        else (fun U : SUNGroup n ↦
          (U.1.1 ((sunIdxEquiv n).symm k).1.1 ((sunIdxEquiv n).symm k).1.2).im / Real.sqrt 2) := by
      funext U
      change (if ((sunIdxEquiv n).symm k).2 = 0 then _ else _) = _
      split_ifs <;> rfl
    rw [hfun]
    split_ifs
    · exact (Complex.continuous_re.comp (hentry ((sunIdxEquiv n).symm k).1.1
        ((sunIdxEquiv n).symm k).1.2)).div_const (Real.sqrt 2)
    · exact (Complex.continuous_im.comp (hentry ((sunIdxEquiv n).symm k).1.1
        ((sunIdxEquiv n).symm k).1.2)).div_const (Real.sqrt 2)
  have hbi_sun : ∀ U : Link4D N → SUNGroup n,
      (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U p) ≤
        5 * ∑ i : Fin 5,
          ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
            (plaquetteHolonomy4D U (cubeOtherFaces4D p ρ hρ1 hρ2 i))) := by
    intro U
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    have hμν : μ ≠ ν := ne_of_lt hlt
    have hbi := cube_bianchi_product_4D U x hμν hρ1.symm hρ2.symm
    let F2 : SUNGroup n := U (x, μ) * orientedLoop4D U (shiftSite4D x μ) ν ρ * (U (x, μ))⁻¹
    let F3 : SUNGroup n := U (x, ν) * orientedLoop4D U (shiftSite4D x ν) μ ρ * (U (x, ν))⁻¹
    let F4 : SUNGroup n := U (x, ρ) * orientedLoop4D U (shiftSite4D x ρ) μ ν * (U (x, ρ))⁻¹
    let F5 : SUNGroup n := orientedLoop4D U x μ ρ
    let F6 : SUNGroup n := orientedLoop4D U x ν ρ
    have htr : ∀ g : SUNGroup n,
        charPlaq (SUNGroup n) (sunFundRep n) g = (Matrix.trace g.1.1).re := fun _ ↦ rfl
    have h1' : Real.sqrt ((n : ℝ) - (Matrix.trace (F2 * F5 * F4 * F6⁻¹ * F3⁻¹).1.1).re) ≤
        Real.sqrt ((n : ℝ) - (Matrix.trace (F2 * F5 * F4 * F6⁻¹).1.1).re) +
          Real.sqrt ((n : ℝ) - (Matrix.trace (F3⁻¹).1.1).re) :=
      sqrt_unitary_deficit_mul_le (F2 * F5 * F4 * F6⁻¹).1 (F3⁻¹).1
    have h2' : Real.sqrt ((n : ℝ) - (Matrix.trace (F2 * F5 * F4 * F6⁻¹).1.1).re) ≤
        Real.sqrt ((n : ℝ) - (Matrix.trace (F2 * F5 * F4).1.1).re) +
          Real.sqrt ((n : ℝ) - (Matrix.trace (F6⁻¹).1.1).re) :=
      sqrt_unitary_deficit_mul_le (F2 * F5 * F4).1 (F6⁻¹).1
    have h3' : Real.sqrt ((n : ℝ) - (Matrix.trace (F2 * F5 * F4).1.1).re) ≤
        Real.sqrt ((n : ℝ) - (Matrix.trace (F2 * F5).1.1).re) +
          Real.sqrt ((n : ℝ) - (Matrix.trace F4.1.1).re) :=
      sqrt_unitary_deficit_mul_le (F2 * F5).1 F4.1
    have h4' : Real.sqrt ((n : ℝ) - (Matrix.trace (F2 * F5).1.1).re) ≤
        Real.sqrt ((n : ℝ) - (Matrix.trace F2.1.1).re) +
          Real.sqrt ((n : ℝ) - (Matrix.trace F5.1.1).re) :=
      sqrt_unitary_deficit_mul_le F2.1 F5.1
    have htr_F2 : (Matrix.trace F2.1.1).re =
        charPlaq (SUNGroup n) (sunFundRep n)
          (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 0)) := by
      rw [← htr F2, charPlaq_conj (SUNGroup n) (sunFundRep n)]
      rcases plaquetteHolonomy4D_mkOrderedPlaq4D U (shiftSite4D x μ) ν ρ hρ2.symm with h | h
      · simp only [cubeOtherFaces4D, Matrix.cons_val_zero, h]
      · simp only [cubeOtherFaces4D, Matrix.cons_val_zero, h,
          charPlaq_inv (SUNGroup n) (sunFundRep n)]
    have htr_F3 : (Matrix.trace (F3⁻¹).1.1).re =
        charPlaq (SUNGroup n) (sunFundRep n)
          (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 1)) := by
      have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 1 =
          mkOrderedPlaq4D (shiftSite4D x ν) μ ρ hρ1.symm := rfl
      rw [hface, charPlaq_plaquetteHolonomy4D_mkOrderedPlaq4D, ← htr F3⁻¹,
        charPlaq_inv (SUNGroup n) (sunFundRep n)]
      exact charPlaq_conj (SUNGroup n) (sunFundRep n) (U (x, ν))
        (orientedLoop4D U (shiftSite4D x ν) μ ρ)
    have htr_F4 : (Matrix.trace F4.1.1).re =
        charPlaq (SUNGroup n) (sunFundRep n)
          (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 2)) := by
      rw [← htr F4, charPlaq_conj (SUNGroup n) (sunFundRep n)]; rfl
    have htr_F5 : (Matrix.trace F5.1.1).re =
        charPlaq (SUNGroup n) (sunFundRep n)
          (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 3)) := by
      have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 3 =
          mkOrderedPlaq4D x μ ρ hρ1.symm := rfl
      rw [hface, charPlaq_plaquetteHolonomy4D_mkOrderedPlaq4D]
      rfl
    have htr_F6 : (Matrix.trace (F6⁻¹).1.1).re =
        charPlaq (SUNGroup n) (sunFundRep n)
          (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 4)) := by
      have hface : cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 4 =
          mkOrderedPlaq4D x ν ρ hρ2.symm := rfl
      rw [hface, charPlaq_plaquetteHolonomy4D_mkOrderedPlaq4D, ← htr F6⁻¹]
      exact charPlaq_inv (SUNGroup n) (sunFundRep n) (orientedLoop4D U x ν ρ)
    have hsqrt_le :
        Real.sqrt ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U (x, ⟨(μ,
          ν), hlt⟩))) ≤
        ∑ i : Fin 5,
          Real.sqrt ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n)
            (plaquetteHolonomy4D U (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 i))) := by
      rw [Fin.sum_univ_five, show plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩) = F2 * F5 * F4 * F6⁻¹ *
        F3⁻¹ from hbi,
        htr, ← htr_F2, ← htr_F3, ← htr_F4, ← htr_F5, ← htr_F6]
      linarith
    have hdef_nn : ∀ g : SUNGroup n, 0 ≤ (n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) g :=
      fun g ↦ by
      have h0 := matFrobSq_nonneg (g.1.1 - 1)
      rw [matFrobSq_unitary_sub_one g.1] at h0
      rw [htr g]
      linarith
    have hsq1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (hdef_nn _), Fin.sum_univ_five] at hsq1
    have hcs := five_term_sq_le
      (Real.sqrt ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U
        (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 0))))
      (Real.sqrt ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U
        (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 1))))
      (Real.sqrt ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U
        (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 2))))
      (Real.sqrt ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U
        (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 3))))
      (Real.sqrt ((n : ℝ) - charPlaq (SUNGroup n) (sunFundRep n) (plaquetteHolonomy4D U
        (cubeOtherFaces4D (x, ⟨(μ, ν), hlt⟩) ρ hρ1 hρ2 4))))
    rw [Real.sq_sqrt (hdef_nn _), Real.sq_sqrt (hdef_nn _), Real.sq_sqrt (hdef_nn _),
      Real.sq_sqrt (hdef_nn _), Real.sq_sqrt (hdef_nn _)] at hcs
    rw [Fin.sum_univ_five]
    linarith
  have h := wilson_exp_plaquette_deficit_le_exp25r_of_embedding p hN1 hm1 hN2 hm2 ρ hρ1 hρ2 hNρ
    (continuous_charPlaq (SUNGroup n) (sunFundRep n))
    (charPlaq_conj (SUNGroup n) (sunFundRep n))
    (charPlaq_inv (SUNGroup n) (sunFundRep n))
    (r := n * n) (sunMatrixEmbed n) hsun_emb (sunMatrixEmbed_dist_sq_eq n)
    (fun U ↦ by rw [h1]; exact hbi_sun U) hβ hθ0 hθβ
  rw [h1] at h
  have hcast : 25 * ((n * n : ℕ) : ℝ) = 25 * ((n : ℝ) ^ 2) := by
    push_cast; ring
  rwa [hcast] at h

end GD3BianchiExp50

/-! ## Section 4 (`GD4`). Complementary `S³` / `SU(2)` Integration-by-Parts Lower Bound &
  Two-Sided Energy Window -/

section GD4S3IBP

/-- Construct an element of `SU2Group` from `(a, b) : ℂ × ℂ` with `normSq a + normSq b = 1`. -/
private def mkSU2OfPair (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) : SU2Group :=
  ⟨⟨!![a, -(starRingEnd ℂ) b; b, (starRingEnd ℂ) a], by
      have hc : (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) = 1 := by exact_mod_cast h
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Aperanton.LatticeGaugeModel4D.matrix_conjTranspose_fin2,
        Aperanton.LatticeGaugeModel4D.matrix_mul_fin2,
        Aperanton.LatticeGaugeModel4D.matrix_one_fin2]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Complex.star_def, neg_mul, mul_neg, neg_neg,
          map_neg, Complex.conj_conj, Complex.mul_conj]
      · have hmc : (starRingEnd ℂ) b * b = (Complex.normSq b : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        rw [hmc]
        exact hc
      · ring
      · ring
      · have hmc : (starRingEnd ℂ) a * a = (Complex.normSq a : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        rw [hmc]
        exact (add_comm _ _).trans hc⟩,
    by
      have hc : (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) = 1 := by exact_mod_cast h
      change (!![a, -(starRingEnd ℂ) b; b, (starRingEnd ℂ) a] : Matrix (Fin 2) (Fin 2) ℂ).det = 1
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_mul, sub_neg_eq_add, Complex.mul_conj]
      have hmc : (starRingEnd ℂ) b * b = (Complex.normSq b : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [hmc]
      exact hc⟩

/-- The three orthogonal 1-parameter subgroups `exp (t * i σ_k)` on `SU2Group` (`k = 0, 1, 2`). -/
private def su2Rot (k : Fin 3) (t : ℝ) : SU2Group :=
  match k with
  | 0 => mkSU2OfPair ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) 0 (by
      rw [Complex.normSq_zero, add_zero, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq t])
  | 1 => mkSU2OfPair (Real.cos t : ℂ) (Real.sin t : ℂ) (by
      rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
      nlinarith [Real.sin_sq_add_cos_sq t])
  | 2 => mkSU2OfPair (Real.cos t : ℂ) (Complex.I * (Real.sin t : ℂ)) (by
      rw [Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_I, one_mul,
        Complex.normSq_ofReal]
      nlinarith [Real.sin_sq_add_cos_sq t])

/-- Three orthonormal tangent frames `J_0, J_1, J_2 : (Fin 4 → ℝ) → (Fin 4 → ℝ)` on `S³ ⊂ ℝ⁴`. -/
private def su2QuatTang (k : Fin 3) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match k with
  | 0 => ![-q 1, q 0, -q 3, q 2]
  | 1 => ![-q 2, q 3, q 0, -q 1]
  | 2 => ![-q 3, -q 2, q 1, q 0]

private lemma vec4_apply_zero_gd (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 0 = a := rfl

private lemma vec4_apply_one_gd (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 1 = b := rfl

private lemma vec4_apply_two_gd (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl

private lemma vec4_apply_three_gd (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

/-- The quaternion coordinates of `u * mkSU2OfPair a b h`, read off the first column of the
    product matrix. -/
private lemma su2QuatEmbed_mul_mkSU2OfPair (u : SU2Group) (a b : ℂ)
    (h : Complex.normSq a + Complex.normSq b = 1) :
    su2QuatEmbed (u * mkSU2OfPair a b h) =
      ![(u.1.1 0 0 * a - (starRingEnd ℂ) (u.1.1 1 0) * b).re,
        (u.1.1 0 0 * a - (starRingEnd ℂ) (u.1.1 1 0) * b).im,
        (u.1.1 1 0 * a + (starRingEnd ℂ) (u.1.1 0 0) * b).re,
        (u.1.1 1 0 * a + (starRingEnd ℂ) (u.1.1 0 0) * b).im] := by
  obtain ⟨hu11, hu01, _⟩ := su2_entries_of_mem u
  have hmul : (u * mkSU2OfPair a b h).1.1 =
      u.1.1 * !![a, -(starRingEnd ℂ) b; b, (starRingEnd ℂ) a] := rfl
  have h00 : (u * mkSU2OfPair a b h).1.1 0 0 =
      u.1.1 0 0 * a - (starRingEnd ℂ) (u.1.1 1 0) * b := by
    rw [hmul, Matrix.mul_apply, Fin.sum_univ_two, hu01]
    change u.1.1 0 0 * a + -(starRingEnd ℂ) (u.1.1 1 0) * b = _
    ring
  have h10 : (u * mkSU2OfPair a b h).1.1 1 0 =
      u.1.1 1 0 * a + (starRingEnd ℂ) (u.1.1 0 0) * b := by
    rw [hmul, Matrix.mul_apply, Fin.sum_univ_two, hu11]
    rfl
  unfold su2QuatEmbed
  rw [h00, h10]

private lemma su2QuatEmbed_mul_su2Rot (u : SU2Group) (k : Fin 3) (t : ℝ) (r : Fin 4) :
    su2QuatEmbed (u * su2Rot k t) r =
      Real.cos t * su2QuatEmbed u r + Real.sin t * su2QuatTang k (su2QuatEmbed u) r := by
  have hk : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hr : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hk k with rfl | rfl | rfl <;> rcases hr r with rfl | rfl | rfl | rfl <;>
    simp only [su2Rot] <;> rw [su2QuatEmbed_mul_mkSU2OfPair] <;>
    simp only [su2QuatEmbed, su2QuatTang, vec4_apply_zero_gd, vec4_apply_one_gd,
      vec4_apply_two_gd, vec4_apply_three_gd, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.zero_re,
      Complex.zero_im] <;>
    ring

/-- Each coordinate of a tangent frame vector `J_k q` is plus or minus one coordinate of `q`. -/
private lemma su2QuatTang_eq_sign_mul_gd (k : Fin 3) (r : Fin 4) :
    ∃ (s : ℝ) (j : Fin 4), ∀ q : Fin 4 → ℝ, su2QuatTang k q r = s * q j := by
  have hk3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hr4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hk3 k with rfl | rfl | rfl <;> rcases hr4 r with rfl | rfl | rfl | rfl
  · exact ⟨-1, 1, fun q ↦ (neg_one_mul (q 1)).symm⟩
  · exact ⟨1, 0, fun q ↦ (one_mul (q 0)).symm⟩
  · exact ⟨-1, 3, fun q ↦ (neg_one_mul (q 3)).symm⟩
  · exact ⟨1, 2, fun q ↦ (one_mul (q 2)).symm⟩
  · exact ⟨-1, 2, fun q ↦ (neg_one_mul (q 2)).symm⟩
  · exact ⟨1, 3, fun q ↦ (one_mul (q 3)).symm⟩
  · exact ⟨1, 0, fun q ↦ (one_mul (q 0)).symm⟩
  · exact ⟨-1, 1, fun q ↦ (neg_one_mul (q 1)).symm⟩
  · exact ⟨-1, 3, fun q ↦ (neg_one_mul (q 3)).symm⟩
  · exact ⟨-1, 2, fun q ↦ (neg_one_mul (q 2)).symm⟩
  · exact ⟨1, 1, fun q ↦ (one_mul (q 1)).symm⟩
  · exact ⟨1, 0, fun q ↦ (one_mul (q 0)).symm⟩

/-- Euler's four-square identity on `S³`: for any `S : Fin 4 → ℝ` and unit quaternion `q`
    (`∑ q_r² = 1`), `⟨S, q⟩² + ∑_{k : Fin 3} ⟨S, J_k q⟩² = ‖S‖²`. -/
private lemma euler_four_square_quat (S q : Fin 4 → ℝ) (hq : ∑ r : Fin 4, (q r) ^ 2 = 1) :
    (∑ r : Fin 4, S r * q r) ^ 2 +
      ∑ k : Fin 3, (∑ r : Fin 4, S r * su2QuatTang k q r) ^ 2 =
      ∑ r : Fin 4, (S r) ^ 2 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.sum_univ_four, Fin.sum_univ_four]
  rw [Fin.sum_univ_four] at hq
  simp only [su2QuatTang, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2) * hq

/-- Exact 4D `SU(2)` quaternion staple sum `S_e(U) ∈ ℝ⁴` around link `e = (x, μ)` (`6` unit
    quaternion staples, two per orthogonal axis `ν ≠ μ`), satisfying
    `∑_{p ∋ e} charPlaq U_p = 2 * ⟨S_e(U), su2QuatEmbed (U e)⟩` whenever `∀ ν, 2 ≤ N ν`. -/
def su2LinkStaple4D {N : Fin 4 → ℕ} (U : Link4D N → SU2Group) (e : Link4D N) : Fin 4 → ℝ :=
  fun r ↦ ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 ↦ ν ≠ e.2),
    (su2QuatEmbed (U (e.1, ν) * U (shiftSite4D e.1 ν, e.2) * (U (shiftSite4D e.1 e.2, ν))⁻¹) r +
      su2QuatEmbed ((U (shiftAxisSite4D ν (-1) e.1, ν))⁻¹ * U (shiftAxisSite4D ν (-1) e.1, e.2) *
        U (shiftSite4D (shiftAxisSite4D ν (-1) e.1) e.2, ν)) r)

private lemma continuous_su2LinkStaple4D {N : Fin 4 → ℕ} (e : Link4D N) (r : Fin 4) :
    Continuous (fun U : Link4D N → SU2Group ↦ su2LinkStaple4D U e r) := by
  have hπ : ∀ i : Link4D N, Continuous (fun U : Link4D N → SU2Group ↦ U i) :=
    fun i ↦ continuous_apply i
  have hq : Continuous (fun u : SU2Group ↦ su2QuatEmbed u r) := continuous_su2QuatEmbed r
  have hterm : ∀ ν : Fin 4, Continuous (fun U : Link4D N → SU2Group ↦
      su2QuatEmbed (U (e.1, ν) * U (shiftSite4D e.1 ν, e.2) *
          (U (shiftSite4D e.1 e.2, ν))⁻¹) r +
        su2QuatEmbed ((U (shiftAxisSite4D ν (-1) e.1, ν))⁻¹ *
          U (shiftAxisSite4D ν (-1) e.1, e.2) *
          U (shiftSite4D (shiftAxisSite4D ν (-1) e.1) e.2, ν)) r) := fun ν ↦ by
    have hA : Continuous (fun U : Link4D N → SU2Group ↦
        U (e.1, ν) * U (shiftSite4D e.1 ν, e.2) * (U (shiftSite4D e.1 e.2, ν))⁻¹) :=
      ((hπ (e.1, ν)).mul (hπ (shiftSite4D e.1 ν, e.2))).mul (hπ (shiftSite4D e.1 e.2, ν)).inv
    have hB : Continuous (fun U : Link4D N → SU2Group ↦
        (U (shiftAxisSite4D ν (-1) e.1, ν))⁻¹ * U (shiftAxisSite4D ν (-1) e.1, e.2) *
          U (shiftSite4D (shiftAxisSite4D ν (-1) e.1) e.2, ν)) :=
      ((hπ (shiftAxisSite4D ν (-1) e.1, ν)).inv.mul
        (hπ (shiftAxisSite4D ν (-1) e.1, e.2))).mul
        (hπ (shiftSite4D (shiftAxisSite4D ν (-1) e.1) e.2, ν))
    exact (hq.comp hA).add (hq.comp hB)
  unfold su2LinkStaple4D
  exact continuous_finsetSum _ fun ν _ ↦ hterm ν

private lemma su2QuatEmbed_inner_eq_half_charPlaq (A B : SU2Group) :
    2 * ∑ r : Fin 4, su2QuatEmbed A r * su2QuatEmbed B r =
      charPlaq SU2Group su2FundRep (A * B⁻¹) := by
  have h1 := su2QuatEmbed_dist_sq_eq B A
  have htr1 : charPlaq SU2Group su2FundRep 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  have hAn := su2QuatEmbed_norm_sq A
  have hBn := su2QuatEmbed_norm_sq B
  have hexp : ∑ r : Fin 4, (su2QuatEmbed B r - su2QuatEmbed A r) ^ 2 =
      ∑ r : Fin 4, (su2QuatEmbed B r) ^ 2 + ∑ r : Fin 4, (su2QuatEmbed A r) ^ 2 -
        2 * ∑ r : Fin 4, su2QuatEmbed A r * su2QuatEmbed B r := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [htr1, hexp, hAn, hBn] at h1
  linarith

/-- A finite sum of pairs of unit vectors of `ℝ⁴`, paired with a unit vector, is at most twice
    the number of pairs; its squared norm is at most the square of that bound. -/
private lemma unitVecSum_inner_and_norm_le_gd {ι : Type*} (s : Finset ι)
    (a b : ι → Fin 4 → ℝ)
    (ha : ∀ i, ∑ r : Fin 4, (a i r) ^ 2 = 1) (hb : ∀ i, ∑ r : Fin 4, (b i r) ^ 2 = 1) :
    (∀ y : Fin 4 → ℝ, ∑ r : Fin 4, (y r) ^ 2 = 1 →
      |∑ r : Fin 4, (∑ i ∈ s, (a i r + b i r)) * y r| ≤ 2 * (s.card : ℝ)) ∧
    ∑ r : Fin 4, (∑ i ∈ s, (a i r + b i r)) ^ 2 ≤ (2 * (s.card : ℝ)) ^ 2 := by
  have hcs : ∀ u v : Fin 4 → ℝ, ∑ r : Fin 4, (u r) ^ 2 = 1 → ∑ r : Fin 4, (v r) ^ 2 = 1 →
      |∑ r : Fin 4, u r * v r| ≤ 1 := by
    intro u v hu hv
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    rw [hu, hv, mul_one] at h
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ((∑ r : Fin 4, u r * v r) + 1)],
      by nlinarith [sq_nonneg ((∑ r : Fin 4, u r * v r) - 1)]⟩
  have hinner : ∀ y : Fin 4 → ℝ, ∑ r : Fin 4, (y r) ^ 2 = 1 →
      |∑ r : Fin 4, (∑ i ∈ s, (a i r + b i r)) * y r| ≤ 2 * (s.card : ℝ) := by
    intro y hy
    have hsum : ∑ r : Fin 4, (∑ i ∈ s, (a i r + b i r)) * y r =
        ∑ i ∈ s, ((∑ r : Fin 4, a i r * y r) + (∑ r : Fin 4, b i r * y r)) := by
      have h1 : ∀ r : Fin 4, (∑ i ∈ s, (a i r + b i r)) * y r =
          ∑ i ∈ s, (a i r * y r + b i r * y r) := fun r ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ add_mul _ _ _
      rw [Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
    rw [hsum]
    have hterm : ∀ i ∈ s,
        |(∑ r : Fin 4, a i r * y r) + (∑ r : Fin 4, b i r * y r)| ≤ (2 : ℝ) := fun i _ ↦
      (abs_add_le _ _).trans (by linarith [hcs (a i) y (ha i) hy, hcs (b i) y (hb i) hy])
    calc |∑ i ∈ s, ((∑ r : Fin 4, a i r * y r) + (∑ r : Fin 4, b i r * y r))|
        ≤ ∑ i ∈ s, |(∑ r : Fin 4, a i r * y r) + (∑ r : Fin 4, b i r * y r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, (2 : ℝ) := Finset.sum_le_sum hterm
      _ = 2 * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨hinner, ?_⟩
  have hexp : ∑ r : Fin 4, (∑ i ∈ s, (a i r + b i r)) ^ 2 =
      ∑ i ∈ s, ((∑ r : Fin 4, (∑ j ∈ s, (a j r + b j r)) * a i r) +
        (∑ r : Fin 4, (∑ j ∈ s, (a j r + b j r)) * b i r)) := by
    have h1 : ∀ r : Fin 4, (∑ i ∈ s, (a i r + b i r)) ^ 2 =
        ∑ i ∈ s, ((∑ j ∈ s, (a j r + b j r)) * a i r +
          (∑ j ∈ s, (a j r + b j r)) * b i r) := fun r ↦ by
      rw [sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _
    rw [Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
  rw [hexp]
  have hterm : ∀ i ∈ s, (∑ r : Fin 4, (∑ j ∈ s, (a j r + b j r)) * a i r) +
      (∑ r : Fin 4, (∑ j ∈ s, (a j r + b j r)) * b i r) ≤ 2 * (2 * (s.card : ℝ)) := fun i _ ↦ by
    have h1 := (le_abs_self _).trans (hinner (a i) (ha i))
    have h2 := (le_abs_self _).trans (hinner (b i) (hb i))
    linarith
  calc ∑ i ∈ s, ((∑ r : Fin 4, (∑ j ∈ s, (a j r + b j r)) * a i r) +
        (∑ r : Fin 4, (∑ j ∈ s, (a j r + b j r)) * b i r))
      ≤ ∑ _i ∈ s, (2 * (2 * (s.card : ℝ))) := Finset.sum_le_sum hterm
    _ = (2 * (s.card : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma su2LinkStaple4D_norm_le_six {N : Fin 4 → ℕ} (U : Link4D N → SU2Group) (e : Link4D N) :
    ∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2 ≤ 36 ∧
      |∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r| ≤ 6 := by
  have hcard : (Finset.univ.filter (fun ν : Fin 4 ↦ ν ≠ e.2)).card = 3 := by
    have h1 : Finset.univ.filter (fun ν : Fin 4 ↦ ν ≠ e.2) = Finset.univ.erase e.2 := by
      ext ν; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hS : ∀ r : Fin 4, su2LinkStaple4D U e r =
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 ↦ ν ≠ e.2),
        (su2QuatEmbed (U (e.1, ν) * U (shiftSite4D e.1 ν, e.2) *
            (U (shiftSite4D e.1 e.2, ν))⁻¹) r +
          su2QuatEmbed ((U (shiftAxisSite4D ν (-1) e.1, ν))⁻¹ *
            U (shiftAxisSite4D ν (-1) e.1, e.2) *
            U (shiftSite4D (shiftAxisSite4D ν (-1) e.1) e.2, ν)) r) := fun _ ↦ rfl
  obtain ⟨hin, hsq⟩ := unitVecSum_inner_and_norm_le_gd
    (Finset.univ.filter (fun ν : Fin 4 ↦ ν ≠ e.2))
    (fun ν ↦ su2QuatEmbed (U (e.1, ν) * U (shiftSite4D e.1 ν, e.2) *
      (U (shiftSite4D e.1 e.2, ν))⁻¹))
    (fun ν ↦ su2QuatEmbed ((U (shiftAxisSite4D ν (-1) e.1, ν))⁻¹ *
      U (shiftAxisSite4D ν (-1) e.1, e.2) *
      U (shiftSite4D (shiftAxisSite4D ν (-1) e.1) e.2, ν)))
    (fun _ ↦ su2QuatEmbed_norm_sq _) (fun _ ↦ su2QuatEmbed_norm_sq _)
  have h6 : 2 * (((Finset.univ.filter (fun ν : Fin 4 ↦ ν ≠ e.2)).card : ℕ) : ℝ) = 6 := by
    rw [hcard]; norm_num
  refine ⟨?_, ?_⟩
  · rw [h6] at hsq
    have h36 : ((6 : ℝ)) ^ 2 = 36 := by norm_num
    rw [h36] at hsq
    simpa only [hS] using hsq
  · have h := hin (su2QuatEmbed (U e)) (su2QuatEmbed_norm_sq (U e))
    rw [h6] at h
    simpa only [hS] using h

/-- Exact 1D symmetric second-difference MVT identity for `φ(t) = exp (a cos t + b sin t)`:
    for every `t > 0`, `∃ c ∈ (0, t)` such that
    `(φ(t) + φ(-t) - 2 φ(0)) / t² = (φ''(c) + φ''(-c)) / 2`. -/
private lemma exp_trig_second_diff_mvt (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    let φ : ℝ → ℝ := fun s ↦ Real.exp (a * Real.cos s + b * Real.sin s)
    let φ'' : ℝ → ℝ := fun s ↦
      ((-a * Real.cos s - b * Real.sin s) + (-a * Real.sin s + b * Real.cos s) ^ 2) * φ s
    ∃ c : ℝ, 0 < c ∧ c < t ∧ (φ t + φ (-t) - 2 * φ 0) / t ^ 2 = (φ'' c + φ'' (-c)) / 2 := by
  intro φ φ''
  let φ' : ℝ → ℝ := fun s ↦ (-a * Real.sin s + b * Real.cos s) * φ s
  have hφ' : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have h1 : HasDerivAt (fun u ↦ a * Real.cos u + b * Real.sin u)
        (-a * Real.sin s + b * Real.cos s) s := by
      have hc := (Real.hasDerivAt_cos s).const_mul a
      have hs := (Real.hasDerivAt_sin s).const_mul b
      convert hc.add hs using 1; ring
    have he := h1.exp
    convert he using 1; simp only [φ, φ']; ring
  have hφ'' : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := by
    intro s
    have h1 : HasDerivAt (fun u ↦ -a * Real.sin u + b * Real.cos u)
        (-a * Real.cos s - b * Real.sin s) s := by
      have hs := (Real.hasDerivAt_sin s).const_mul (-a)
      have hc := (Real.hasDerivAt_cos s).const_mul b
      convert hs.add hc using 1; ring
    have hmul := h1.mul (hφ' s)
    convert hmul using 1; simp only [φ', φ'']; ring
  let g : ℝ → ℝ := fun s ↦ φ s + φ (-s) - 2 * φ 0
  let g' : ℝ → ℝ := fun s ↦ φ' s - φ' (-s)
  let g'' : ℝ → ℝ := fun s ↦ φ'' s + φ'' (-s)
  have hg' : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hneg : HasDerivAt (fun u ↦ φ (-u)) (-φ' (-s)) s := by
      have h := (hφ' (-s)).comp s (hasDerivAt_neg s)
      exact h.congr_deriv (by ring)
    have h1 := ((hφ' s).add hneg).sub (hasDerivAt_const s (2 * φ 0))
    convert h1 using 1; simp only [g']; ring
  have hg'' : ∀ s : ℝ, HasDerivAt g' (g'' s) s := by
    intro s
    have hneg : HasDerivAt (fun u ↦ φ' (-u)) (-φ'' (-s)) s := by
      have h := (hφ'' (-s)).comp s (hasDerivAt_neg s)
      exact h.congr_deriv (by ring)
    have h1 := (hφ'' s).sub hneg
    convert h1 using 1; simp only [g'']; ring
  let h_aux : ℝ → ℝ := fun s ↦ g s - (g t / t ^ 2) * s ^ 2
  let h_aux' : ℝ → ℝ := fun s ↦ g' s - (g t / t ^ 2) * (2 * s)
  have hh_aux' : ∀ s : ℝ, HasDerivAt h_aux (h_aux' s) s := by
    intro s
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s :=
      (hasDerivAt_pow 2 s).congr_deriv (by norm_num)
    exact (hg' s).sub (hsq.const_mul (g t / t ^ 2))
  obtain ⟨c₁, ⟨hc1_pos, hc1_lt⟩, hslope1⟩ := exists_hasDerivAt_eq_slope h_aux h_aux' ht
    (fun s _ ↦ (hh_aux' s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hh_aux' s)
  obtain ⟨c₂, ⟨hc2_pos, hc2_lt⟩, hslope2⟩ := exists_hasDerivAt_eq_slope g' g'' hc1_pos
    (fun s _ ↦ (hg'' s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hg'' s)
  refine ⟨c₂, hc2_pos, hc2_lt.trans hc1_lt, ?_⟩
  have hg0 : g 0 = 0 := by simp only [g, neg_zero]; ring
  have hg'0 : g' 0 = 0 := by simp only [g', neg_zero]; ring
  have ht_ne : t ≠ 0 := ht.ne'
  have hh0 : h_aux 0 = 0 := by simp only [h_aux, hg0]; ring
  have hht : h_aux t = 0 := by
    simp only [h_aux]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 ht_ne), sub_self]
  rw [hht, hh0, sub_zero, zero_div] at hslope1
  rw [hg'0, sub_zero, sub_zero] at hslope2
  have hc1_ne : c₁ ≠ 0 := hc1_pos.ne'
  have h1 : g t / t ^ 2 = g' c₁ / (2 * c₁) := by
    simp only [h_aux'] at hslope1
    rw [eq_div_iff (mul_ne_zero two_ne_zero hc1_ne)]
    linarith
  have h2 : g' c₁ / c₁ = g'' c₂ := hslope2.symm
  rw [h1]
  have h3 : g' c₁ / (2 * c₁) = (g' c₁ / c₁) / 2 := by field_simp [hc1_ne]
  rw [h3, h2]

/-- `exp_trig_second_diff_mvt` with its two local functions written out. -/
private lemma exp_trig_second_diff_mvt_explicit_gd (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ c < t ∧
      (Real.exp (a * Real.cos t + b * Real.sin t) +
          Real.exp (a * Real.cos (-t) + b * Real.sin (-t)) -
          2 * Real.exp (a * Real.cos 0 + b * Real.sin 0)) / t ^ 2 =
        (((-a * Real.cos c - b * Real.sin c) + (-a * Real.sin c + b * Real.cos c) ^ 2) *
            Real.exp (a * Real.cos c + b * Real.sin c) +
          ((-a * Real.cos (-c) - b * Real.sin (-c)) +
              (-a * Real.sin (-c) + b * Real.cos (-c)) ^ 2) *
            Real.exp (a * Real.cos (-c) + b * Real.sin (-c))) / 2 :=
  exp_trig_second_diff_mvt a b ht

/-- Single-link right-translation perturbation `(rightMulLink4D e g U)` multiplies `U e` on the
    right by `g` and leaves all other links fixed. -/
private def rightMulLink4D {N : Fin 4 → ℕ} {G : Type*} [Mul G] (e : Link4D N) (g : G)
    (U : Link4D N → G) : Link4D N → G :=
  fun l ↦ if l = e then U e * g else U l

private lemma rightMulLink4D_one_gd {N : Fin 4 → ℕ} {G : Type*} [Group G] (e : Link4D N)
    (U : Link4D N → G) : rightMulLink4D e (1 : G) U = U := by
  funext l
  unfold rightMulLink4D
  by_cases hl : l = e
  · rw [ite_eq_left hl, mul_one, hl]
  · rw [ite_eq_right hl]

private lemma measurePreserving_rightMulLink4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (e : Link4D N) (g : G) :
    MeasurePreserving (rightMulLink4D e g) (linkHaar4D G N) (linkHaar4D G N) := by
  have hf : ∀ l : Link4D N, MeasurePreserving (fun u : G ↦ if l = e then u * g else u)
      (probHaar G) (probHaar G) := by
    intro l
    by_cases hl : l = e
    · simp only [hl, ↓reduceIte]
      exact ⟨measurable_mul_const g, probHaar_mul_right G g⟩
    · simp only [hl, ↓reduceIte]
      exact MeasurePreserving.id _
  have h := MeasureTheory.measurePreserving_pi (fun _ : Link4D N ↦ probHaar G)
    (fun _ : Link4D N ↦ probHaar G) hf
  have heq : (fun (a : Link4D N → G) (l : Link4D N) ↦ if l = e then a l * g else a l) =
      rightMulLink4D e g := by
    funext a l
    unfold rightMulLink4D
    by_cases hl : l = e
    · rw [ite_eq_left hl, ite_eq_left hl, hl]
    · rw [ite_eq_right hl, ite_eq_right hl]
  rw [← heq]
  exact h

/-- Predicate asserting that plaquette `p` contains link `e`. -/
private def plaqContainsLink4D {N : Fin 4 → ℕ} (e : Link4D N) (p : Plaquette4D N) : Prop :=
  (p.1, p.2.1.1) = e ∨ (shiftSite4D p.1 p.2.1.1, p.2.1.2) = e ∨
    (shiftSite4D p.1 p.2.1.2, p.2.1.1) = e ∨ (p.1, p.2.1.2) = e

private instance decPlaqContainsLink4D {N : Fin 4 → ℕ} (e : Link4D N) :
    DecidablePred (plaqContainsLink4D (N := N) e) := fun p ↦ by
  unfold plaqContainsLink4D; infer_instance

/-- Exact link-staple decomposition on any 4D torus with `∀ ν, 2 ≤ N ν`:
    for any link `e` and any group element `g : SU2Group`,
    `∑_{p ∋ e} charPlaq (hol (rightMulLink4D e g U) p) = 2 * ⟨S_e U, q (U e * g)⟩`,
    while all plaquettes `p ∌ e` are untouched by `rightMulLink4D e g`. -/
private lemma sum_plaq_touching_link4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN2 : ∀ ν : Fin 4, 2 ≤ N ν) (e : Link4D N) (g : SU2Group) (U : Link4D N → SU2Group) :
    ∑ p ∈ Finset.univ.filter (plaqContainsLink4D e),
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (rightMulLink4D e g U) p) =
    2 * ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e * g) r := by
  rcases e with ⟨x, μ⟩
  have hshift_ne : ∀ (y : Site4D N) (α : Fin 4), shiftSite4D y α ≠ y := by
    intro y α hEq
    have h1 := congrFun hEq α
    simp only [shiftSite4D, Function.update_self] at h1
    have h10 : (1 : ZMod (N α)) = 0 := by linear_combination h1
    have hv := congrArg ZMod.val h10
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by have := hN2 α; omega)] at hv
    exact Nat.one_ne_zero hv
  have hback_shift : ∀ (y : Site4D N) (α : Fin 4),
      shiftSite4D (shiftAxisSite4D α (-1) y) α = y := by
    intro y α; funext β'; unfold shiftSite4D shiftAxisSite4D
    by_cases h : β' = α
    · subst h; simp only [Function.update_self]; ring
    · simp only [Function.update_of_ne h]
  have hshift_back : ∀ (y : Site4D N) (α : Fin 4),
      shiftAxisSite4D α (-1) (shiftSite4D y α) = y := by
    intro y α; funext β'; unfold shiftSite4D shiftAxisSite4D
    by_cases h : β' = α
    · subst h; simp only [Function.update_self]; ring
    · simp only [Function.update_of_ne h]
  have hback_ne : ∀ (y : Site4D N) (α : Fin 4), shiftAxisSite4D α (-1) y ≠ y := by
    intro y α hEq
    have h1 := congrArg (fun z ↦ shiftSite4D z α) hEq
    rw [hback_shift] at h1
    exact hshift_ne y α h1.symm
  -- Bijection between `({ν : Fin 4 // ν ≠ μ} × Bool)` and `{p // plaqContainsLink4D (x, μ) p}`
  let toPlaq : {ν : Fin 4 // ν ≠ μ} × Bool → Plaquette4D N := fun ⟨⟨ν, hν⟩, b⟩ ↦
    if b then mkOrderedPlaq4D (shiftAxisSite4D ν (-1) x) μ ν hν.symm
    else mkOrderedPlaq4D x μ ν hν.symm
  have htoPlaq_mem : ∀ w : {ν : Fin 4 // ν ≠ μ} × Bool,
      plaqContainsLink4D (x, μ) (toPlaq w) := by
    intro ⟨⟨ν, hν⟩, b⟩
    cases b
    · unfold toPlaq mkOrderedPlaq4D plaqContainsLink4D
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp
    · unfold toPlaq mkOrderedPlaq4D plaqContainsLink4D
      simp only [↓reduceIte]
      split_ifs <;> simp [hback_shift]
  have htoPlaq_inj : ∀ w₁ w₂ : {ν : Fin 4 // ν ≠ μ} × Bool, toPlaq w₁ = toPlaq w₂ → w₁ = w₂ := by
    intro ⟨⟨ν₁, hν₁⟩, b₁⟩ ⟨⟨ν₂, hν₂⟩, b₂⟩ heq
    have hplane : ({μ, ν₁} : Finset (Fin 4)) = {μ, ν₂} := by
      have hpair : ∀ (y : Site4D N) (ν : Fin 4) (hν : ν ≠ μ),
          ({(mkOrderedPlaq4D y μ ν hν.symm).2.1.1, (mkOrderedPlaq4D y μ ν hν.symm).2.1.2} :
            Finset (Fin 4)) = {μ, ν} := by
        intro y ν hν; unfold mkOrderedPlaq4D; split_ifs
        · rfl
        · exact Finset.pair_comm ν μ
      have hw : ∀ (ν : Fin 4) (hν : ν ≠ μ) (b : Bool),
          ({(toPlaq (⟨ν, hν⟩, b)).2.1.1, (toPlaq (⟨ν, hν⟩, b)).2.1.2} : Finset (Fin 4)) =
            {μ, ν} := by
        intro ν hν b
        cases b
        · exact hpair x ν hν
        · exact hpair (shiftAxisSite4D ν (-1) x) ν hν
      have h1 := congrArg (fun p : Plaquette4D N ↦ ({p.2.1.1, p.2.1.2} : Finset (Fin 4))) heq
      exact (hw ν₁ hν₁ b₁).symm.trans (h1.trans (hw ν₂ hν₂ b₂))
    have hνeq : ν₁ = ν₂ := by
      have hmem : ν₁ ∈ ({μ, ν₂} : Finset (Fin 4)) := by
        rw [← hplane]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hν₁
    subst hνeq
    have hbase := congrArg Prod.fst heq
    cases b₁ <;> cases b₂
    · rfl
    · unfold toPlaq mkOrderedPlaq4D at hbase
      simp only [Bool.false_eq_true, ↓reduceIte] at hbase
      split_ifs at hbase <;> exact absurd hbase.symm (hback_ne x ν₁)
    · unfold toPlaq mkOrderedPlaq4D at hbase
      simp only [Bool.false_eq_true, ↓reduceIte] at hbase
      split_ifs at hbase <;> exact absurd hbase (hback_ne x ν₁)
    · rfl
  have htoPlaq_surj : ∀ p : Plaquette4D N, plaqContainsLink4D (x, μ) p →
      ∃ w : {ν : Fin 4 // ν ≠ μ} × Bool, toPlaq w = p := by
    intro ⟨y, ⟨⟨α, γ⟩, hlt⟩⟩ hp
    have hαγ : α ≠ γ := ne_of_lt hlt
    rcases hp with h | h | h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      refine ⟨⟨⟨γ, hαγ.symm⟩, false⟩, ?_⟩
      simp [toPlaq, mkOrderedPlaq4D, hlt]
    · rcases Prod.mk.inj h with ⟨hsh, rfl⟩
      refine ⟨⟨⟨α, hαγ⟩, true⟩, ?_⟩
      have hy : y = shiftAxisSite4D α (-1) x := by rw [← hsh, hshift_back]
      have hnot : ¬ γ < α := not_lt.mpr hlt.le
      simp [toPlaq, mkOrderedPlaq4D, hnot, hy]
    · rcases Prod.mk.inj h with ⟨hsh, rfl⟩
      refine ⟨⟨⟨γ, hαγ.symm⟩, true⟩, ?_⟩
      have hy : y = shiftAxisSite4D γ (-1) x := by rw [← hsh, hshift_back]
      simp [toPlaq, mkOrderedPlaq4D, hlt, hy]
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      refine ⟨⟨⟨α, hαγ⟩, false⟩, ?_⟩
      have hnot : ¬ γ < α := not_lt.mpr hlt.le
      simp [toPlaq, mkOrderedPlaq4D, hnot]
  -- Evaluate each of the 6 plaquettes
  have heval_fwd : ∀ (ν : Fin 4) (hν : ν ≠ μ),
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (rightMulLink4D (x, μ) g U)
        (mkOrderedPlaq4D x μ ν hν.symm)) =
      2 * ∑ r : Fin 4,
        su2QuatEmbed (U (x, ν) * U (shiftSite4D x ν, μ) * (U (shiftSite4D x μ, ν))⁻¹) r *
          su2QuatEmbed (U (x, μ) * g) r := by
    intro ν hν
    have hloop : charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (rightMulLink4D (x, μ) g U)
        (mkOrderedPlaq4D x μ ν hν.symm)) =
      charPlaq SU2Group su2FundRep (orientedLoop4D (rightMulLink4D (x, μ) g U) x μ ν) := by
      rcases plaquetteHolonomy4D_mkOrderedPlaq4D (rightMulLink4D (x, μ) g U) x μ ν hν.symm with h |
        h
      · rw [h]
      · rw [h, charPlaq_inv SU2Group su2FundRep]
    rw [hloop]
    have hne1 : (shiftSite4D x μ, ν) ≠ (x, μ) := fun h ↦ hν (congrArg Prod.snd h)
    have hne2 : (shiftSite4D x ν, μ) ≠ (x, μ) := fun h ↦ hshift_ne x ν (congrArg Prod.fst h)
    have hne3 : (x, ν) ≠ (x, μ) := fun h ↦ hν (congrArg Prod.snd h)
    have hhol : orientedLoop4D (rightMulLink4D (x, μ) g U) x μ ν =
        (U (x, μ) * g) * (U (x, ν) * U (shiftSite4D x ν, μ) * (U (shiftSite4D x μ, ν))⁻¹)⁻¹ := by
      simp only [orientedLoop4D, rightMulLink4D, hne1, hne2, hne3, ↓reduceIte]
      group
    rw [hhol, ← su2QuatEmbed_inner_eq_half_charPlaq]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have heval_bwd : ∀ (ν : Fin 4) (hν : ν ≠ μ),
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (rightMulLink4D (x, μ) g U)
        (mkOrderedPlaq4D (shiftAxisSite4D ν (-1) x) μ ν hν.symm)) =
      2 * ∑ r : Fin 4,
        su2QuatEmbed ((U (shiftAxisSite4D ν (-1) x, ν))⁻¹ * U (shiftAxisSite4D ν (-1) x, μ) *
          U (shiftSite4D (shiftAxisSite4D ν (-1) x) μ, ν)) r *
          su2QuatEmbed (U (x, μ) * g) r := by
    intro ν hν
    set x' : Site4D N := shiftAxisSite4D ν (-1) x
    have hloop : charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (rightMulLink4D (x, μ) g U)
        (mkOrderedPlaq4D x' μ ν hν.symm)) =
      charPlaq SU2Group su2FundRep (orientedLoop4D (rightMulLink4D (x, μ) g U) x' μ ν) := by
      rcases plaquetteHolonomy4D_mkOrderedPlaq4D (rightMulLink4D (x,
        μ) g U) x' μ ν hν.symm with h | h
      · rw [h]
      · rw [h, charPlaq_inv SU2Group su2FundRep]
    rw [hloop]
    have hne1 : (x', μ) ≠ (x, μ) := fun h ↦ hback_ne x ν (congrArg Prod.fst h)
    have hne2 : (shiftSite4D x' μ, ν) ≠ (x, μ) := fun h ↦ hν (congrArg Prod.snd h)
    have hne3 : (x', ν) ≠ (x, μ) := fun h ↦ hν (congrArg Prod.snd h)
    have hsh : shiftSite4D x' ν = x := hback_shift x ν
    have hconj : orientedLoop4D (rightMulLink4D (x, μ) g U) x' μ ν =
        U (x', ν) * ((U (x, μ) * g) *
          ((U (x', ν))⁻¹ * U (x', μ) * U (shiftSite4D x' μ, ν))⁻¹)⁻¹ * (U (x', ν))⁻¹ := by
      simp only [orientedLoop4D, rightMulLink4D, hne1, hne2, hne3, hsh, ↓reduceIte]
      group
    rw [hconj, charPlaq_conj SU2Group su2FundRep, charPlaq_inv SU2Group su2FundRep,
      ← su2QuatEmbed_inner_eq_half_charPlaq]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  -- Re-index the 6-term sum via `Finset.sum_bij`
  have hbij : ∑ p ∈ Finset.univ.filter (plaqContainsLink4D (x, μ)),
        charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (rightMulLink4D (x, μ) g U) p) =
      ∑ w : {ν : Fin 4 // ν ≠ μ} × Bool,
        charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (rightMulLink4D (x, μ) g U)
          (toPlaq w)) := by
    symm
    refine Finset.sum_bij (fun w _ ↦ toPlaq w) ?_ ?_ ?_ ?_
    · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoPlaq_mem w⟩
    · intro w₁ _ w₂ _ h; exact htoPlaq_inj w₁ w₂ h
    · intro p hp
      obtain ⟨w, hw⟩ := htoPlaq_surj p (Finset.mem_filter.mp hp).2
      exact ⟨w, Finset.mem_univ w, hw⟩
    · intro w _; rfl
  rw [hbij, Fintype.sum_prod_type]
  have hbool : ∑ ν : {ν : Fin 4 // ν ≠ μ},
        ∑ b : Bool, charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D (rightMulLink4D (x, μ) g U) (toPlaq (ν, b))) =
      ∑ ν : {ν : Fin 4 // ν ≠ μ},
        (2 * ∑ r : Fin 4, su2QuatEmbed (U (x, ν.1) * U (shiftSite4D x ν.1, μ) *
            (U (shiftSite4D x μ, ν.1))⁻¹) r * su2QuatEmbed (U (x, μ) * g) r +
         2 * ∑ r : Fin 4, su2QuatEmbed ((U (shiftAxisSite4D ν.1 (-1) x, ν.1))⁻¹ *
            U (shiftAxisSite4D ν.1 (-1) x, μ) *
            U (shiftSite4D (shiftAxisSite4D ν.1 (-1) x) μ, ν.1)) r *
            su2QuatEmbed (U (x, μ) * g) r) := by
    refine Finset.sum_congr rfl fun ⟨ν, hν⟩ _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
    simp only [toPlaq, Bool.false_eq_true, ↓reduceIte]
    rw [heval_fwd ν hν, heval_bwd ν hν]
  rw [hbool]
  have hrhs : 2 * ∑ r : Fin 4, su2LinkStaple4D U (x, μ) r * su2QuatEmbed (U (x, μ) * g) r =
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 ↦ ν ≠ μ),
        (2 * ∑ r : Fin 4, su2QuatEmbed (U (x, ν) * U (shiftSite4D x ν, μ) *
            (U (shiftSite4D x μ, ν))⁻¹) r * su2QuatEmbed (U (x, μ) * g) r +
         2 * ∑ r : Fin 4, su2QuatEmbed ((U (shiftAxisSite4D ν (-1) x, ν))⁻¹ *
            U (shiftAxisSite4D ν (-1) x, μ) *
            U (shiftSite4D (shiftAxisSite4D ν (-1) x) μ, ν)) r *
            su2QuatEmbed (U (x, μ) * g) r) := by
    have hS : ∀ r : Fin 4, su2LinkStaple4D U (x, μ) r =
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 ↦ ν ≠ μ),
          (su2QuatEmbed (U (x, ν) * U (shiftSite4D x ν, μ) *
              (U (shiftSite4D x μ, ν))⁻¹) r +
            su2QuatEmbed ((U (shiftAxisSite4D ν (-1) x, ν))⁻¹ *
              U (shiftAxisSite4D ν (-1) x, μ) *
              U (shiftSite4D (shiftAxisSite4D ν (-1) x) μ, ν)) r) := fun _ ↦ rfl
    have h1 : ∀ r : Fin 4,
        su2LinkStaple4D U (x, μ) r * su2QuatEmbed (U (x, μ) * g) r =
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 ↦ ν ≠ μ),
          (su2QuatEmbed (U (x, ν) * U (shiftSite4D x ν, μ) *
              (U (shiftSite4D x μ, ν))⁻¹) r * su2QuatEmbed (U (x, μ) * g) r +
            su2QuatEmbed ((U (shiftAxisSite4D ν (-1) x, ν))⁻¹ *
              U (shiftAxisSite4D ν (-1) x, μ) *
              U (shiftSite4D (shiftAxisSite4D ν (-1) x) μ, ν)) r *
              su2QuatEmbed (U (x, μ) * g) r) := fun r ↦ by
      rw [hS r, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ add_mul _ _ _
    rw [Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_add_distrib, mul_add]
  rw [hrhs]
  exact (Finset.sum_subtype (Finset.univ.filter (fun ν : Fin 4 ↦ ν ≠ μ))
    (fun ν ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun ν : Fin 4 ↦
      2 * ∑ r : Fin 4, su2QuatEmbed (U (x, ν) * U (shiftSite4D x ν, μ) *
          (U (shiftSite4D x μ, ν))⁻¹) r * su2QuatEmbed (U (x, μ) * g) r +
        2 * ∑ r : Fin 4, su2QuatEmbed ((U (shiftAxisSite4D ν (-1) x, ν))⁻¹ *
          U (shiftAxisSite4D ν (-1) x, μ) *
          U (shiftSite4D (shiftAxisSite4D ν (-1) x) μ, ν)) r *
          su2QuatEmbed (U (x, μ) * g) r)).symm

private lemma wilsonAction4D_rightMulLink4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN2 : ∀ ν : Fin 4, 2 ≤ N ν) (β : ℝ) (e : Link4D N) (g : SU2Group)
    (U : Link4D N → SU2Group) :
    wilsonAction4D (charPlaq SU2Group su2FundRep) β (rightMulLink4D e g U) -
      wilsonAction4D (charPlaq SU2Group su2FundRep) β U =
    (2 * β) * (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e * g) r) -
      (2 * β) * (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) := by
  unfold wilsonAction4D
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hzero : ∀ p : Plaquette4D N, ¬ plaqContainsLink4D e p →
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (rightMulLink4D e g U) p) -
        charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) = 0 := by
    intro p hnp
    unfold plaqContainsLink4D at hnp
    have h1 : (p.1, p.2.1.1) ≠ e := fun h ↦ hnp (Or.inl h)
    have h2 : (shiftSite4D p.1 p.2.1.1, p.2.1.2) ≠ e := fun h ↦ hnp (Or.inr (Or.inl h))
    have h3 : (shiftSite4D p.1 p.2.1.2, p.2.1.1) ≠ e := fun h ↦ hnp (Or.inr (Or.inr (Or.inl h)))
    have h4 : (p.1, p.2.1.2) ≠ e := fun h ↦ hnp (Or.inr (Or.inr (Or.inr h)))
    have hhol : plaquetteHolonomy4D (rightMulLink4D e g U) p = plaquetteHolonomy4D U p := by
      simp only [plaquetteHolonomy4D, rightMulLink4D, h1, h2, h3, h4, ↓reduceIte]
    rw [hhol, sub_self]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (plaqContainsLink4D e)]
  have hrest : ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ plaqContainsLink4D e p),
      (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (rightMulLink4D e g U) p) -
        charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ hzero p (Finset.mem_filter.mp hp).2
  rw [hrest, add_zero, Finset.sum_sub_distrib]
  have h1 := sum_plaq_touching_link4D hN2 e g U
  have h0 := sum_plaq_touching_link4D hN2 e 1 U
  have hrm1 : rightMulLink4D e (1 : SU2Group) U = U := rightMulLink4D_one_gd e U
  rw [hrm1, mul_one] at h0
  rw [h1, h0]
  ring

/-- **GD4a (`su2_link_staple_ibp_identity_4D`, `Reading Log §62.58 (1)` S³ IBP Identity):**
    For EVERY 4D periodic torus with `∀ ν, 2 ≤ N ν`, EVERY `β > 0` (`β_std = 2 * β`), and EVERY
    link `e : Link4D N`, second-order right-translation Haar integration by parts along the three
    orthogonal 1-parameter subgroups `su2Rot 0, 1, 2` proves the exact identity
      `E[‖S_e‖² - ⟨S_e, U_e⟩²] = (3 / (2 * β)) * E[⟨S_e, U_e⟩]`. -/
theorem su2_link_staple_ibp_identity_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN2 : ∀ ν : Fin 4, 2 ≤ N ν) {β : ℝ} (hβ : 0 < β) (e : Link4D N) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ (∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2) -
          (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ^ 2) =
      (3 / (2 * β)) *
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hZ_pos : 0 < wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N :=
    wilsonPartition4D_pos SU2Group hs β N
  let a : (Link4D N → SU2Group) → ℝ := fun U ↦
    (2 * β) * ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r
  let bk : Fin 3 → (Link4D N → SU2Group) → ℝ := fun k U ↦
    (2 * β) * ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k (su2QuatEmbed (U e)) r
  have hcont_q : ∀ r : Fin 4,
      Continuous (fun U : Link4D N → SU2Group ↦ su2QuatEmbed (U e) r) := fun r ↦
    (continuous_su2QuatEmbed r).comp
      (continuous_apply e : Continuous fun U : Link4D N → SU2Group ↦ U e)
  have hcont_tang : ∀ (k : Fin 3) (r : Fin 4),
      Continuous (fun U : Link4D N → SU2Group ↦ su2QuatTang k (su2QuatEmbed (U e)) r) := by
    intro k r
    obtain ⟨s, j, hsj⟩ := su2QuatTang_eq_sign_mul_gd k r
    have hfun : (fun U : Link4D N → SU2Group ↦ su2QuatTang k (su2QuatEmbed (U e)) r) =
        fun U ↦ s * su2QuatEmbed (U e) j := funext fun U ↦ hsj _
    rw [hfun]
    exact continuous_const.mul (hcont_q j)
  have hcont_a : Continuous a :=
    continuous_const.mul (continuous_finsetSum _ fun r _ ↦
      (continuous_su2LinkStaple4D e r).mul (hcont_q r))
  have hcont_bk_all : ∀ k : Fin 3, Continuous (bk k) := fun k ↦
    continuous_const.mul (continuous_finsetSum _ fun r _ ↦
      (continuous_su2LinkStaple4D e r).mul (hcont_tang k r))
  -- For each tangent direction `k : Fin 3`, prove `∫ w(U) * (-a U + (bk k U)²) dμ = 0`
  have hdir : ∀ k : Fin 3,
      ∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * (-a U + (bk k U) ^ 2)
        ∂(linkHaar4D SU2Group N) = 0 := by
    intro k
    let R : (Link4D N → SU2Group) → ℝ := fun U ↦
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Real.exp (-a U)
    have hbolt_shift : ∀ (t : ℝ) (U : Link4D N → SU2Group),
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β (rightMulLink4D e (su2Rot k t) U) =
          R U * Real.exp (a U * Real.cos t + bk k U * Real.sin t) := by
      intro t U
      unfold R wilsonBoltzmann4D
      have hact := wilsonAction4D_rightMulLink4D hN2 β e (su2Rot k t) U
      have hlin : (2 * β) * (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e *
        su2Rot k t) r) =
          a U * Real.cos t + bk k U * Real.sin t := by
        simp only [a, bk]
        simp_rw [su2QuatEmbed_mul_su2Rot]
        have hsum : ∑ r : Fin 4,
            su2LinkStaple4D U e r *
              (Real.cos t * su2QuatEmbed (U e) r +
                Real.sin t * su2QuatTang k (su2QuatEmbed (U e)) r) =
            Real.cos t * (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) +
              Real.sin t * (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k (su2QuatEmbed
                (U e)) r) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hsum]
        ring
      have hact' : wilsonAction4D (charPlaq SU2Group su2FundRep) β (rightMulLink4D e
        (su2Rot k t) U) =
          wilsonAction4D (charPlaq SU2Group su2FundRep) β U + (-a U) +
            (a U * Real.cos t + bk k U * Real.sin t) := by
        simp only [a] at hlin ⊢
        linarith
      rw [hact', Real.exp_add, Real.exp_add]
    have hinv_int : ∀ t : ℝ,
        ∫ U : Link4D N → SU2Group,
          R U * Real.exp (a U * Real.cos t + bk k U * Real.sin t) ∂(linkHaar4D SU2Group N) =
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N := by
      intro t
      have hfun : (fun U : Link4D N → SU2Group ↦
          R U * Real.exp (a U * Real.cos t + bk k U * Real.sin t)) =
          fun U ↦ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β
            (rightMulLink4D e (su2Rot k t) U) := funext fun U ↦ (hbolt_shift t U).symm
      rw [hfun]
      have hmp := measurePreserving_rightMulLink4D SU2Group N e (su2Rot k t)
      have hint : ∫ V, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β V
            ∂(Measure.map (rightMulLink4D e (su2Rot k t)) (linkHaar4D SU2Group N)) =
          ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β
            (rightMulLink4D e (su2Rot k t) U) ∂(linkHaar4D SU2Group N) :=
        MeasureTheory.integral_map hmp.measurable.aemeasurable
          (continuous_wilsonBoltzmann4D SU2Group hs β).aestronglyMeasurable
      rw [hmp.map_eq] at hint
      unfold wilsonPartition4D
      exact hint.symm
    -- Dominated convergence along `t_n = 1 / (n + 1)`
    let tseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let Fseq : ℕ → (Link4D N → SU2Group) → ℝ := fun n U ↦
      R U * ((Real.exp (a U * Real.cos (tseq n) + bk k U * Real.sin (tseq n)) +
        Real.exp (a U * Real.cos (-(tseq n)) + bk k U * Real.sin (-(tseq n))) -
        2 * Real.exp (a U * Real.cos 0 + bk k U * Real.sin 0)) / (tseq n) ^ 2)
    have hcont_bk : Continuous (bk k) := hcont_bk_all k
    have hcont_R : Continuous R :=
      (continuous_wilsonBoltzmann4D SU2Group hs β).mul (Real.continuous_exp.comp hcont_a.neg)
    obtain ⟨Umax, _, hUmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_R.continuousOn
    let MR : ℝ := R Umax
    have hMR_pos : 0 < MR :=
      mul_pos (wilsonBoltzmann4D_pos (charPlaq SU2Group su2FundRep) β Umax)
        (Real.exp_pos (-a Umax))
    have hbound_ab : ∀ U : Link4D N → SU2Group, |a U| ≤ 12 * β ∧ |bk k U| ≤ 12 * β := by
      intro U
      have ⟨hnorm, hinner⟩ := su2LinkStaple4D_norm_le_six U e
      have h2β : (0 : ℝ) < 2 * β := by linarith
      have h1 : |a U| ≤ 12 * β := by
        have ha_eq : a U =
            (2 * β) * ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r := rfl
        rw [ha_eq, abs_mul, abs_of_pos h2β]
        calc 2 * β * |∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r|
            ≤ 2 * β * 6 := mul_le_mul_of_nonneg_left hinner h2β.le
          _ = 12 * β := by ring
      have h2 : |bk k U| ≤ 12 * β := by
        have heul := euler_four_square_quat (su2LinkStaple4D U e) (su2QuatEmbed (U e))
          (su2QuatEmbed_norm_sq (U e))
        have hterm : (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k (su2QuatEmbed
          (U e)) r) ^ 2 ≤
            ∑ k' : Fin 3,
              (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k' (su2QuatEmbed (U e)) r) ^ 2 :=
          Finset.single_le_sum
            (f := fun k' : Fin 3 ↦
              (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k' (su2QuatEmbed (U e)) r) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
        have hsq36 : (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k (su2QuatEmbed
          (U e)) r) ^ 2 ≤ 36 := by
          nlinarith [sq_nonneg (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r)]
        have habs6 : |∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k (su2QuatEmbed (U e)) r| ≤
          6 := by
          rw [← sq_abs] at hsq36
          nlinarith [abs_nonneg (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k (su2QuatEmbed
            (U e)) r)]
        have hb_eq : bk k U = (2 * β) *
            ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k (su2QuatEmbed (U e)) r := rfl
        rw [hb_eq, abs_mul, abs_of_pos h2β]
        calc 2 * β *
              |∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k (su2QuatEmbed (U e)) r|
            ≤ 2 * β * 6 := mul_le_mul_of_nonneg_left habs6 h2β.le
          _ = 12 * β := by ring
      exact ⟨h1, h2⟩
    let Cbound : ℝ := MR * ((24 * β + (24 * β) ^ 2) * Real.exp (24 * β))
    have hF_bound : ∀ n U, ‖Fseq n U‖ ≤ Cbound := by
      intro n U
      have ht : 0 < tseq n := by simp only [tseq]; positivity
      obtain ⟨c, _, _, hmvt⟩ := exp_trig_second_diff_mvt_explicit_gd (a U) (bk k U) ht
      have hR_le : 0 ≤ R U ∧ R U ≤ MR :=
        ⟨mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le, hUmax (Set.mem_univ U)⟩
      have ⟨ha12, hb12⟩ := hbound_ab U
      have hφ''_le : ∀ s : ℝ,
          |((-a U * Real.cos s - bk k U * Real.sin s) +
              (-a U * Real.sin s + bk k U * Real.cos s) ^ 2) *
            Real.exp (a U * Real.cos s + bk k U * Real.sin s)| ≤
          (24 * β + (24 * β) ^ 2) * Real.exp (24 * β) := by
        intro s
        have hlin1 : |-a U * Real.cos s - bk k U * Real.sin s| ≤ 24 * β := by
          calc |-a U * Real.cos s - bk k U * Real.sin s|
              ≤ |-a U * Real.cos s| + |bk k U * Real.sin s| := abs_sub _ _
            _ = |a U| * |Real.cos s| + |bk k U| * |Real.sin s| := by
                rw [abs_mul (-a U) (Real.cos s), abs_neg (a U),
                  abs_mul (bk k U) (Real.sin s)]
            _ ≤ 12 * β * 1 + 12 * β * 1 :=
                add_le_add (mul_le_mul ha12 (Real.abs_cos_le_one s) (abs_nonneg _) (by linarith))
                  (mul_le_mul hb12 (Real.abs_sin_le_one s) (abs_nonneg _) (by linarith))
            _ = 24 * β := by ring
        have hlin2 : |-a U * Real.sin s + bk k U * Real.cos s| ≤ 24 * β := by
          calc |-a U * Real.sin s + bk k U * Real.cos s|
              ≤ |-a U * Real.sin s| + |bk k U * Real.cos s| := abs_add_le _ _
            _ = |a U| * |Real.sin s| + |bk k U| * |Real.cos s| := by
                rw [abs_mul (-a U) (Real.sin s), abs_neg (a U),
                  abs_mul (bk k U) (Real.cos s)]
            _ ≤ 12 * β * 1 + 12 * β * 1 :=
                add_le_add (mul_le_mul ha12 (Real.abs_sin_le_one s) (abs_nonneg _) (by linarith))
                  (mul_le_mul hb12 (Real.abs_cos_le_one s) (abs_nonneg _) (by linarith))
            _ = 24 * β := by ring
        have hexp_le : Real.exp (a U * Real.cos s + bk k U * Real.sin s) ≤ Real.exp (24 * β) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : a U * Real.cos s ≤ |a U * Real.cos s| := le_abs_self _
          have h2 : bk k U * Real.sin s ≤ |bk k U * Real.sin s| := le_abs_self _
          rw [abs_mul] at h1 h2
          have h1' : |a U| * |Real.cos s| ≤ 12 * β * 1 :=
            mul_le_mul ha12 (Real.abs_cos_le_one s) (abs_nonneg _) (by linarith)
          have h2' : |bk k U| * |Real.sin s| ≤ 12 * β * 1 :=
            mul_le_mul hb12 (Real.abs_sin_le_one s) (abs_nonneg _) (by linarith)
          linarith
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hfac : |(-a U * Real.cos s - bk k U * Real.sin s) +
            (-a U * Real.sin s + bk k U * Real.cos s) ^ 2| ≤ 24 * β + (24 * β) ^ 2 := by
          calc |(-a U * Real.cos s - bk k U * Real.sin s) +
                (-a U * Real.sin s + bk k U * Real.cos s) ^ 2|
              ≤ |-a U * Real.cos s - bk k U * Real.sin s| +
                |(-a U * Real.sin s + bk k U * Real.cos s) ^ 2| := abs_add_le _ _
            _ = |-a U * Real.cos s - bk k U * Real.sin s| +
                |-a U * Real.sin s + bk k U * Real.cos s| ^ 2 := by rw [abs_pow]
            _ ≤ 24 * β + (24 * β) ^ 2 :=
                add_le_add hlin1 (pow_le_pow_left₀ (abs_nonneg _) hlin2 2)
        exact mul_le_mul hfac hexp_le (Real.exp_pos _).le (by positivity)
      rw [Real.norm_eq_abs]
      simp only [Fseq]
      rw [hmvt, abs_mul, abs_of_nonneg hR_le.1]
      have havg : |( ((-a U * Real.cos c - bk k U * Real.sin c) +
            (-a U * Real.sin c + bk k U * Real.cos c) ^ 2) *
            Real.exp (a U * Real.cos c + bk k U * Real.sin c) +
          ((-a U * Real.cos (-c) - bk k U * Real.sin (-c)) +
            (-a U * Real.sin (-c) + bk k U * Real.cos (-c)) ^ 2) *
            Real.exp (a U * Real.cos (-c) + bk k U * Real.sin (-c)) ) / 2| ≤
          (24 * β + (24 * β) ^ 2) * Real.exp (24 * β) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := abs_add_le
          (((-a U * Real.cos c - bk k U * Real.sin c) +
            (-a U * Real.sin c + bk k U * Real.cos c) ^ 2) *
            Real.exp (a U * Real.cos c + bk k U * Real.sin c))
          (((-a U * Real.cos (-c) - bk k U * Real.sin (-c)) +
            (-a U * Real.sin (-c) + bk k U * Real.cos (-c)) ^ 2) *
            Real.exp (a U * Real.cos (-c) + bk k U * Real.sin (-c)))
        linarith [hφ''_le c, hφ''_le (-c)]
      exact mul_le_mul hR_le.2 havg (abs_nonneg _) hMR_pos.le
    have hF_lim : ∀ U : Link4D N → SU2Group,
        Tendsto (fun n ↦ Fseq n U) atTop
          (nhds (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
            (-a U + (bk k U) ^ 2))) := by
      intro U
      have hRnn : 0 ≤ R U :=
        mul_nonneg (wilsonBoltzmann4D_pos (charPlaq SU2Group su2FundRep) β U).le
          (Real.exp_pos (-a U)).le
      have hRpos : 0 < R U + 1 := by linarith
      let φ'' : ℝ → ℝ := fun s ↦
        ((-a U * Real.cos s - bk k U * Real.sin s) + (-a U * Real.sin s + bk k U *
          Real.cos s) ^ 2) *
          Real.exp (a U * Real.cos s + bk k U * Real.sin s)
      have hφ''_cont : Continuous φ'' := by
        have h1 : Continuous (fun s : ℝ ↦ -a U * Real.cos s - bk k U * Real.sin s) :=
          (continuous_const.mul Real.continuous_cos).sub (continuous_const.mul Real.continuous_sin)
        have h2 : Continuous (fun s : ℝ ↦ (-a U * Real.sin s + bk k U * Real.cos s) ^ 2) :=
          ((continuous_const.mul Real.continuous_sin).add
            (continuous_const.mul Real.continuous_cos)).pow 2
        have h3 : Continuous (fun s : ℝ ↦ Real.exp (a U * Real.cos s + bk k U * Real.sin s)) :=
          Real.continuous_exp.comp
            ((continuous_const.mul Real.continuous_cos).add
              (continuous_const.mul Real.continuous_sin))
        exact (h1.add h2).mul h3
      have hval0 : R U * φ'' 0 =
          wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * (-a U + (bk k U) ^ 2) := by
        simp only [R, φ'', Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_add,
          add_zero]
        have hcancel : Real.exp (-a U) * Real.exp (a U) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Real.exp (-a U) *
              ((-a U + bk k U ^ 2) * Real.exp (a U))
            = wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * (-a U + bk k U ^ 2) *
              (Real.exp (-a U) * Real.exp (a U)) := by ring
          _ = wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * (-a U + bk k U ^ 2) := by
              rw [hcancel, mul_one]
      rw [← hval0, Metric.tendsto_atTop]
      intro ε hε
      have hcont0 := Metric.continuousAt_iff.mp (hφ''_cont.continuousAt (x := 0))
        (ε / (R U + 1)) (div_pos hε hRpos)
      obtain ⟨δ, hδ, hδ_spec⟩ := hcont0
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have ht : 0 < tseq n := by simp only [tseq]; positivity
      obtain ⟨c, hc_pos, hc_lt, hmvt⟩ :=
        exp_trig_second_diff_mvt_explicit_gd (a U) (bk k U) ht
      have htn_lt : tseq n < δ := by
        have hmono : tseq n ≤ 1 / ((N₀ : ℝ) + 1) := by
          simp only [tseq]
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hn 1)
        exact lt_of_le_of_lt hmono hN₀
      have hc_dist : dist c 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]; exact hc_lt.trans htn_lt
      have hnc_dist : dist (-c) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hc_pos]; exact hc_lt.trans htn_lt
      have hd1 := hδ_spec hc_dist
      have hd2 := hδ_spec hnc_dist
      rw [Real.dist_eq] at hd1 hd2 ⊢
      have hF_eq : Fseq n U - R U * φ'' 0 = R U * (((φ'' c - φ'' 0) + (φ'' (-c) - φ'' 0)) / 2) := by
        simp only [Fseq, φ'']
        rw [hmvt]
        ring
      rw [hF_eq, abs_mul, abs_of_nonneg hRnn]
      have hhalf : |((φ'' c - φ'' 0) + (φ'' (-c) - φ'' 0)) / 2| < ε / (R U + 1) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := abs_add_le (φ'' c - φ'' 0) (φ'' (-c) - φ'' 0)
        linarith
      have hR_lt : R U < R U + 1 := by linarith
      calc R U * |((φ'' c - φ'' 0) + (φ'' (-c) - φ'' 0)) / 2|
          ≤ R U * (ε / (R U + 1)) := mul_le_mul_of_nonneg_left hhalf.le hRnn
        _ < (R U + 1) * (ε / (R U + 1)) :=
            mul_lt_mul_of_pos_right hR_lt (div_pos hε hRpos)
        _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hRpos.ne']
    have hF_int_zero : ∀ n : ℕ,
        ∫ U : Link4D N → SU2Group, Fseq n U ∂(linkHaar4D SU2Group N) = 0 := by
      intro n
      have hc1 : Continuous (fun U : Link4D N → SU2Group ↦
          R U * Real.exp (a U * Real.cos (tseq n) + bk k U * Real.sin (tseq n))) :=
        hcont_R.mul (Real.continuous_exp.comp
          ((hcont_a.mul continuous_const).add (hcont_bk.mul continuous_const)))
      have hc2 : Continuous (fun U : Link4D N → SU2Group ↦
          R U * Real.exp (a U * Real.cos (-(tseq n)) + bk k U * Real.sin (-(tseq n)))) :=
        hcont_R.mul (Real.continuous_exp.comp
          ((hcont_a.mul continuous_const).add (hcont_bk.mul continuous_const)))
      have hc0 : Continuous (fun U : Link4D N → SU2Group ↦
          R U * Real.exp (a U * Real.cos 0 + bk k U * Real.sin 0)) :=
        hcont_R.mul (Real.continuous_exp.comp
          ((hcont_a.mul continuous_const).add (hcont_bk.mul continuous_const)))
      have hsplit : Fseq n = fun U ↦
          ((tseq n) ^ 2)⁻¹ *
            ((R U * Real.exp (a U * Real.cos (tseq n) + bk k U * Real.sin (tseq n)) +
              R U * Real.exp (a U * Real.cos (-(tseq n)) + bk k U * Real.sin (-(tseq n)))) -
              2 * (R U * Real.exp (a U * Real.cos 0 + bk k U * Real.sin 0))) := by
        funext U; simp only [Fseq]; ring
      have hi1 := integrable_continuous_linkHaar4D SU2Group hc1
      have hi2 := integrable_continuous_linkHaar4D SU2Group hc2
      have hi12 : Integrable (fun U : Link4D N → SU2Group ↦
          R U * Real.exp (a U * Real.cos (tseq n) + bk k U * Real.sin (tseq n)) +
            R U * Real.exp (a U * Real.cos (-(tseq n)) + bk k U * Real.sin (-(tseq n))))
          (linkHaar4D SU2Group N) :=
        integrable_continuous_linkHaar4D SU2Group (hc1.add hc2)
      have hi0 : Integrable (fun U : Link4D N → SU2Group ↦
          2 * (R U * Real.exp (a U * Real.cos 0 + bk k U * Real.sin 0)))
          (linkHaar4D SU2Group N) :=
        integrable_continuous_linkHaar4D SU2Group (continuous_const.mul hc0)
      rw [hsplit, integral_const_mul, integral_sub hi12 hi0, integral_add hi1 hi2,
        integral_const_mul, hinv_int (tseq n), hinv_int (-(tseq n)), hinv_int 0]
      ring
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (Fseq n) (linkHaar4D SU2Group N) := by
      intro n
      have hcont_n : Continuous (Fseq n) :=
        hcont_R.mul (((Real.continuous_exp.comp
          ((hcont_a.mul continuous_const).add (hcont_bk.mul continuous_const))).add
          (Real.continuous_exp.comp
            ((hcont_a.mul continuous_const).add (hcont_bk.mul continuous_const)))).sub
          (continuous_const.mul (Real.continuous_exp.comp
            ((hcont_a.mul continuous_const).add (hcont_bk.mul continuous_const)))) |>.div_const _)
      exact hcont_n.aestronglyMeasurable
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Cbound)
      hF_meas (integrable_const Cbound)
      (fun n ↦ Filter.Eventually.of_forall (hF_bound n))
      (Filter.Eventually.of_forall hF_lim)
    simp_rw [hF_int_zero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- Sum `hdir` over `k : Fin 3` and apply Euler's four-square identity
  have hsum_zero :
      ∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          ∑ k : Fin 3, (-a U + (bk k U) ^ 2) ∂(linkHaar4D SU2Group N) = 0 := by
    have hcont_k : ∀ k : Fin 3, Continuous (fun U : Link4D N → SU2Group ↦
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * (-a U + (bk k U) ^ 2)) := by
      intro k
      exact (continuous_wilsonBoltzmann4D SU2Group hs β).mul
        (hcont_a.neg.add ((hcont_bk_all k).pow 2))
    have hdist : (fun U : Link4D N → SU2Group ↦
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          ∑ k : Fin 3, (-a U + (bk k U) ^ 2)) =
        fun U ↦ ∑ k : Fin 3,
          wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * (-a U + (bk k U) ^ 2) := by
      funext U; exact Finset.mul_sum _ _ _
    rw [hdist, integral_finsetSum _ fun k _ ↦ integrable_continuous_linkHaar4D SU2Group (hcont_k k)]
    exact Finset.sum_eq_zero fun k _ ↦ hdir k
  have heuler_sum : ∀ U : Link4D N → SU2Group,
      ∑ k : Fin 3, (-a U + (bk k U) ^ 2) =
      (2 * β) ^ 2 * ((∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2) -
        (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ^ 2) -
      (6 * β) * (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) := by
    intro U
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hbk_sq : ∑ k : Fin 3, (bk k U) ^ 2 =
        (2 * β) ^ 2 * ∑ k : Fin 3,
          (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatTang k (su2QuatEmbed (U e)) r) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_pow _ _ _
    have heul := euler_four_square_quat (su2LinkStaple4D U e) (su2QuatEmbed (U e))
      (su2QuatEmbed_norm_sq (U e))
    rw [hbk_sq]
    simp only [a]
    linear_combination (2 * β) ^ 2 * heul
  simp_rw [heuler_sum] at hsum_zero
  have hcont_lhs : Continuous (fun U : Link4D N → SU2Group ↦
      (∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2) -
        (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ^ 2) :=
    (continuous_finsetSum _ fun r _ ↦ (continuous_su2LinkStaple4D e r).pow 2).sub
      ((continuous_finsetSum _ fun r _ ↦
        (continuous_su2LinkStaple4D e r).mul (hcont_q r)).pow 2)
  have hcont_rhs : Continuous (fun U : Link4D N → SU2Group ↦
      ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) :=
    continuous_finsetSum _ fun r _ ↦
      (continuous_su2LinkStaple4D e r).mul (hcont_q r)
  have hsplit_int :
      (2 * β) ^ 2 * (∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          ((∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2) -
            (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed
              (U e) r) ^ 2) ∂(linkHaar4D SU2Group N)) -
      (6 * β) * (∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ∂(linkHaar4D SU2Group N)) =
            0 := by
    have hint_lhs : Integrable (fun U : Link4D N → SU2Group ↦
        (2 * β) ^ 2 * (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          ((∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2) -
            (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ^ 2)))
        (linkHaar4D SU2Group N) :=
      integrable_continuous_linkHaar4D SU2Group
        (continuous_const.mul ((continuous_wilsonBoltzmann4D SU2Group hs β).mul hcont_lhs))
    have hint_rhs : Integrable (fun U : Link4D N → SU2Group ↦
        (6 * β) * (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r)))
        (linkHaar4D SU2Group N) :=
      integrable_continuous_linkHaar4D SU2Group
        (continuous_const.mul ((continuous_wilsonBoltzmann4D SU2Group hs β).mul hcont_rhs))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hint_lhs hint_rhs]
    have heq : (fun U : Link4D N → SU2Group ↦
        (2 * β) ^ 2 * (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          ((∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2) -
            (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ^ 2)) -
        (6 * β) * (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r))) =
        fun U ↦ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          ((2 * β) ^ 2 * ((∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2) -
            (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ^ 2) -
          (6 * β) * (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r)) := by
      funext U; ring
    rw [heq]
    exact hsum_zero
  unfold ymExpect4D
  have hβ2_ne : (2 * β) ≠ 0 := (mul_pos two_pos hβ).ne'
  have h3 : ∀ I : ℝ, (2 * β) ^ 2 * ((3 / (2 * β)) * I) = (6 * β) * I := fun I ↦ by
    have hc : (3 : ℝ) / (2 * β) * (2 * β) = 3 := div_mul_cancel₀ 3 hβ2_ne
    calc (2 * β) ^ 2 * ((3 / (2 * β)) * I)
        = (2 * β) * ((3 / (2 * β)) * (2 * β)) * I := by ring
      _ = (6 * β) * I := by rw [hc]; ring
  have h1 : (2 * β) ^ 2 * (∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          ((∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2) -
            (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed
              (U e) r) ^ 2) ∂(linkHaar4D SU2Group N)) =
      (6 * β) * (∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ∂(linkHaar4D SU2Group N)) :=
            by
    linarith
  have h2 := mul_left_cancel₀ (pow_ne_zero 2 hβ2_ne) (h1.trans (h3 _).symm)
  rw [div_eq_iff hZ_pos.ne', mul_assoc, div_mul_cancel₀ _ hZ_pos.ne']
  exact h2

/-- Incidence sum identity on any 4D torus with `∀ ν, 2 ≤ N ν`:
    summing `⟨S_e(U), q(U_e)⟩` over all links `e` equals `2 * ∑_p charPlaq U_p = 4 * ∑_p
      (½ Re Tr U_p)`. -/
private lemma sum_link_staple_inner_eq_two_sum_plaq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN2 : ∀ ν : Fin 4, 2 ≤ N ν) (U : Link4D N → SU2Group) :
    ∑ e : Link4D N, (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) =
      2 * ∑ p : Plaquette4D N, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) := by
  have hshift_ne : ∀ (y : Site4D N) (α : Fin 4), shiftSite4D y α ≠ y := by
    intro y α hEq
    have h1 := congrFun hEq α
    simp only [shiftSite4D, Function.update_self] at h1
    have h10 : (1 : ZMod (N α)) = 0 := by linear_combination h1
    have hv := congrArg ZMod.val h10
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by have := hN2 α; omega)] at hv
    exact Nat.one_ne_zero hv
  have h2sum : 2 * ∑ e : Link4D N, (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) =
      ∑ e : Link4D N, ∑ p ∈ Finset.univ.filter (plaqContainsLink4D e),
        charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h0 := sum_plaq_touching_link4D hN2 e 1 U
    have hrm1 : rightMulLink4D e (1 : SU2Group) U = U := rightMulLink4D_one_gd e U
    rw [hrm1, mul_one] at h0
    exact h0.symm
  have hcard4 : ∀ p : Plaquette4D N,
      (Finset.univ.filter (fun e : Link4D N ↦ plaqContainsLink4D e p)).card = 4 := by
    intro ⟨y, ⟨⟨α, γ⟩, hlt⟩⟩
    have hαγ : α ≠ γ := ne_of_lt hlt
    have hset : Finset.univ.filter (fun e : Link4D N ↦ plaqContainsLink4D e (y, ⟨(α, γ), hlt⟩)) =
        {(y, α), (shiftSite4D y α, γ), (shiftSite4D y γ, α), (y, γ)} := by
      ext e
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, h | h | h | h⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · exact Or.inr (Or.inr (Or.inr h.symm))
      · rintro (h | h | h | h)
        · exact ⟨Finset.mem_univ _, Or.inl h.symm⟩
        · exact ⟨Finset.mem_univ _, Or.inr (Or.inl h.symm)⟩
        · exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl h.symm))⟩
        · exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr h.symm))⟩
    rw [hset]
    have hd1 : (y, α) ∉ ({(shiftSite4D y α, γ), (shiftSite4D y γ, α), (y, γ)} : Finset
      (Link4D N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h ↦ hαγ h.2, fun h ↦ hshift_ne y γ h.1.symm, fun h ↦ hαγ h.2⟩
    have hd2 : (shiftSite4D y α, γ) ∉ ({(shiftSite4D y γ, α), (y, γ)} : Finset (Link4D N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h ↦ hαγ h.2.symm, fun h ↦ hshift_ne y α h.1⟩
    have hd3 : (shiftSite4D y γ, α) ∉ ({(y, γ)} : Finset (Link4D N)) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      exact fun h ↦ hαγ h.2
    rw [Finset.card_insert_of_notMem hd1, Finset.card_insert_of_notMem hd2,
      Finset.card_insert_of_notMem hd3, Finset.card_singleton]
  have hswap : ∑ e : Link4D N, ∑ p ∈ Finset.univ.filter (plaqContainsLink4D e),
        charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) =
      4 * ∑ p : Plaquette4D N, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, hcard4 p, nsmul_eq_mul]
    norm_num
  linarith

/-- **GD4b (`su2_plaquette_deficit_two_sided_window_4D`, `Reading Log §§62.58(1), 62.59(4)`):**
    On EVERY 4D periodic torus with even sides `N μ = 2 * m μ` (`2 ≤ m μ` for all `μ : Fin 4`)
    and EVERY `β > 0` (`β_std = 2 * β`), let `ū(U)` be the lattice-averaged normalized plaquette
    `(1 / |P|) ∑_p (½ Re Tr U_p)` and `X̄(U) = (2 * β) * (1 - ū(U)) = (1 / |P|) ∑_p X_p`.
    Then BOTH sides of the exact non-perturbative energy window hold unconditionally:
    1. `E[ū] / 4 ≤ E[X̄]` (`§62.59(4)` exact `S³` IBP lower bound);
    2. `(2 * β) / (8 * β + 1) ≤ E[X̄]` (strictly positive floor for every `β > 0`);
    3. `E[X̄] ≤ 2` (`§62.58(1)(a)` Gaussian domination upper bound). -/
theorem su2_plaquette_deficit_two_sided_window_4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (m : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * m μ) (hm : ∀ μ, 2 ≤ m μ) {β : ℝ} (hβ : 0 < β) :
    let uBar : (Link4D N → SU2Group) → ℝ := fun U ↦
      (∑ p : Plaquette4D N, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) / 2) /
        (Fintype.card (Plaquette4D N) : ℝ)
    let XBar : (Link4D N → SU2Group) → ℝ := fun U ↦ (2 * β) * (1 - uBar U)
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N uBar / 4 ≤
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N XBar ∧
      (2 * β) / (8 * β + 1) ≤
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N XBar ∧
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N XBar ≤ 2 := by
  intro uBar XBar
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hN2 : ∀ ν : Fin 4, 2 ≤ N ν := fun ν ↦ by have := hN ν; have := hm ν; omega
  have hcardP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D N) : ℝ) := by
    rw [card_plaquette4D]
    have hprod : 0 < ∏ μ : Fin 4, N μ :=
      Finset.prod_pos fun μ _ ↦ Nat.pos_of_ne_zero (NeZero.ne (N μ))
    have : 0 < 6 * ∏ μ : Fin 4, N μ := by positivity
    exact_mod_cast this
  have hcard_rel : 6 * (Fintype.card (Link4D N) : ℝ) = 4 * (Fintype.card (Plaquette4D N) : ℝ) := by
    rw [card_link4D, card_plaquette4D]
    push_cast
    ring
  have hXBar_avg : ∀ U : Link4D N → SU2Group,
      XBar U = (∑ p : Plaquette4D N,
        β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) /
          (Fintype.card (Plaquette4D N) : ℝ) := by
    intro U
    simp only [XBar, uBar]
    have hsum_split : ∑ p : Plaquette4D N,
        β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) =
        (2 * β) * ((Fintype.card (Plaquette4D N) : ℝ) -
          ∑ p : Plaquette4D N, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) / 2) := by
      have h1 : ∀ p : Plaquette4D N,
          β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) =
            (2 * β) * (1 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) / 2) := fun p ↦ by
        ring
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul,
        mul_one]
    rw [hsum_split]
    field_simp [hcardP_pos.ne']
  -- Part 3 (upper bound `E[XBar] ≤ 2` from GD2b)
  have hupper : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N XBar ≤ 2 := by
    have hcont_p : ∀ p : Plaquette4D N, Continuous (fun U : Link4D N → SU2Group ↦
        β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) := fun p ↦
      continuous_const.mul (continuous_const.sub (hs.comp
        (continuous_plaquetteHolonomy4D SU2Group p)))
    have hEX_eq : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N XBar =
        (∑ p : Plaquette4D N,
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))) /
          (Fintype.card (Plaquette4D N) : ℝ) := by
      have h1 : XBar = fun U ↦ (Fintype.card (Plaquette4D N) : ℝ)⁻¹ *
          ∑ p : Plaquette4D N, β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) :=
            by
        funext U; rw [hXBar_avg U, div_eq_inv_mul]
      rw [h1, ymExpect4D_const_mul, div_eq_inv_mul]
      congr 1
      unfold ymExpect4D
      rw [← Finset.sum_div]
      congr 1
      have hdist : (fun U : Link4D N → SU2Group ↦
          wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
            ∑ p : Plaquette4D N, β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) =
          fun U ↦ ∑ p : Plaquette4D N,
            wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
              (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) := by
        funext U; exact Finset.mul_sum _ _ _
      have hint_p : ∀ p : Plaquette4D N, Integrable (fun U : Link4D N → SU2Group ↦
          wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
            (β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))))
          (linkHaar4D SU2Group N) := fun p ↦
        integrable_continuous_linkHaar4D SU2Group
          ((continuous_wilsonBoltzmann4D SU2Group hs β).mul (hcont_p p))
      rw [hdist, integral_finsetSum _ fun p _ ↦ hint_p p]
    rw [hEX_eq, div_le_iff₀ hcardP_pos]
    calc ∑ p : Plaquette4D N, ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ β * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))
        ≤ ∑ _p : Plaquette4D N, (2 : ℝ) := Finset.sum_le_sum fun p _ ↦
            su2_plaquette_deficit_mean_le_two_4D p.2.1.1 (Or.inl rfl) (hN p.2.1.1) (hm p.2.1.1) hβ
      _ = 2 * (Fintype.card (Plaquette4D N) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  -- Part 1 (lower bound `E[uBar] / 4 ≤ E[XBar]` from GD4a)
  have hlower1 : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N uBar / 4 ≤
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N XBar := by
    have hlink_ineq : ∀ e : Link4D N,
        (3 / (2 * β)) * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ≤
        12 * (6 - ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r)) := by
      intro e
      rw [← su2_link_staple_ibp_identity_4D hN2 hβ e]
      have hcont_L : Continuous (fun U : Link4D N → SU2Group ↦
          (∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2) -
            (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ^ 2) :=
        (continuous_finsetSum _ fun r _ ↦ (continuous_su2LinkStaple4D e r).pow 2).sub
          ((continuous_finsetSum _ fun r _ ↦
            (continuous_su2LinkStaple4D e r).mul
              ((continuous_su2QuatEmbed r).comp (continuous_apply e))).pow 2)
      have hcont_inn : Continuous (fun U : Link4D N → SU2Group ↦
          ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) :=
        continuous_finsetSum _ fun r _ ↦
          (continuous_su2LinkStaple4D e r).mul ((continuous_su2QuatEmbed r).comp
            (continuous_apply e))
      have hpt : ∀ U : Link4D N → SU2Group,
          (∑ r : Fin 4, (su2LinkStaple4D U e r) ^ 2) -
            (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) ^ 2 ≤
          12 * (6 - ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) := by
        intro U
        have hnorm := (su2LinkStaple4D_norm_le_six U e).1
        nlinarith [sq_nonneg (6 - ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r)]
      have hcont_cmp : Continuous (fun U : Link4D N → SU2Group ↦
          12 * (6 - ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r)) :=
        continuous_const.mul (continuous_const.sub hcont_inn)
      have hmono := ymExpect4D_mono SU2Group hs β N hcont_L hcont_cmp hpt
      rw [ymExpect4D_const_mul, ymExpect4D_sub SU2Group hs β N continuous_const hcont_inn,
        ymExpect4D_const SU2Group hs β N 6] at hmono
      exact hmono
    have hsum_links := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hlink_ineq e
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hsum_links
    have hsum_E : ∑ e : Link4D N, ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) =
        4 * (Fintype.card (Plaquette4D N) : ℝ) *
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N uBar := by
      have hcont_inn : ∀ e : Link4D N, Continuous (fun U : Link4D N → SU2Group ↦
          ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) := fun e ↦
        continuous_finsetSum _ fun r _ ↦
          (continuous_su2LinkStaple4D e r).mul ((continuous_su2QuatEmbed r).comp
            (continuous_apply e))
      have hlin_sum : ∑ e : Link4D N, ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) =
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ ∑ e : Link4D N, ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) :=
              by
        unfold ymExpect4D
        rw [← Finset.sum_div]
        congr 1
        have hdist : (fun U : Link4D N → SU2Group ↦
            wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
              ∑ e : Link4D N, ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) =
            fun U ↦ ∑ e : Link4D N,
              wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
                (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) := by
          funext U; exact Finset.mul_sum _ _ _
        have hint_e : ∀ e : Link4D N, Integrable (fun U : Link4D N → SU2Group ↦
            wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
              (∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r))
            (linkHaar4D SU2Group N) := fun e ↦
          integrable_continuous_linkHaar4D SU2Group
            ((continuous_wilsonBoltzmann4D SU2Group hs β).mul (hcont_inn e))
        rw [hdist, integral_finsetSum _ fun e _ ↦ hint_e e]
      rw [hlin_sum]
      have hpt_u : (fun U : Link4D N → SU2Group ↦
          ∑ e : Link4D N, ∑ r : Fin 4, su2LinkStaple4D U e r * su2QuatEmbed (U e) r) =
          fun U ↦ (4 * (Fintype.card (Plaquette4D N) : ℝ)) * uBar U := by
        funext U
        rw [sum_link_staple_inner_eq_two_sum_plaq hN2 U]
        simp only [uBar]
        have hhalf : ∑ p : Plaquette4D N, charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D U p) / 2 =
            (∑ p : Plaquette4D N, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) / 2 := by
          rw [Finset.sum_div]
        rw [hhalf]
        field_simp [hcardP_pos.ne']
        ring
      rw [hpt_u, ymExpect4D_const_mul]
    have hEX_u : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N XBar =
        (2 * β) * (1 - ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N uBar) := by
      have hcont_u : Continuous uBar :=
        (continuous_finsetSum _ fun p _ ↦
          (hs.comp (continuous_plaquetteHolonomy4D SU2Group p)).div_const 2).div_const _
      simp only [XBar]
      rw [ymExpect4D_const_mul, ymExpect4D_sub SU2Group hs β N continuous_const hcont_u,
        ymExpect4D_one SU2Group hs β N]
    rw [hsum_E] at hsum_links
    have hcard_six : (Fintype.card (Link4D N) : ℝ) * 6 = 4 * (Fintype.card (Plaquette4D N) : ℝ) :=
      by
      linarith
    rw [hcard_six] at hsum_links
    have h4P_pos : 0 < 4 * (Fintype.card (Plaquette4D N) : ℝ) := by positivity
    have hstep : (3 / (2 * β)) * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N uBar ≤
        12 * (1 - ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N uBar) := by
      nlinarith
    rw [hEX_u]
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * β)
    have hcancel : (2 * β) * ((3 / (2 * β)) *
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N uBar) =
        3 * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N uBar := by
      field_simp [hβ.ne']
    rw [hcancel] at hmul
    linarith
  -- Part 2 (strictly positive floor `(2 * β) / (8 * β + 1) ≤ E[XBar]`)
  have hlower2 : (2 * β) / (8 * β + 1) ≤
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N XBar := by
    have hcont_u : Continuous uBar :=
      (continuous_finsetSum _ fun p _ ↦
        (hs.comp (continuous_plaquetteHolonomy4D SU2Group p)).div_const 2).div_const _
    have hEX_u : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N XBar =
        (2 * β) * (1 - ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N uBar) := by
      simp only [XBar]
      rw [ymExpect4D_const_mul, ymExpect4D_sub SU2Group hs β N continuous_const hcont_u,
        ymExpect4D_one SU2Group hs β N]
    rw [div_le_iff₀ (by linarith : 0 < 8 * β + 1)]
    nlinarith
  exact ⟨hlower1, hlower2, hupper⟩

end GD4S3IBP

end

end Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
