/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OSPoincareAndTubeRelation4D

/-!
# The evolutions along the two light rays of a datum whose spectrum lies in the cone

Namespace `Aperanton.LightRayEvolutions4D`.

Let `D` be a datum with a mirror of the time and `U` a family with the laws of the translations of
space and time on its complexified space (`OSSpaceTimeLaws D U`), with the measure
`momentumMeasure hL v` of a vector `v` in the energy `q 0` and the momenta `q 1, q 2, q 3`.

* `damp hL y`: the average of the translations along the line of `y` with the density of Cauchy's
  law. `inner_stOp_damp`, `inner_damp_damp`: its quadratic form is the integral of
  `exp (-|m(q, y)|)`, with `m` the form of Minkowski, and the same for two of them.
* `isSymContrSemigroup_damp`: `t ↦ damp hL (t y)` is a symmetric semigroup of contractions, for
  every `y`, with no hypothesis on the spectrum.
* `along hL y z`: its power of the complex order `z`, for `Re z > 0`: analytic
  (`differentiableOn_along`), at most one (`norm_along_le`), a semigroup (`along_add`), with the
  mirror as adjoint (`along_star`), leaving the vacuum as it is (`along_vacuum`).
* `inner_along_along`: if `m(q, y₁)` and `m(q, y₂)` are not negative on the spectrum, the quadratic
  form of the product at `a, b` is the integral of `exp (-a m(q, y₁) - b m(q, y₂))`.
* `along_light`: THE STATEMENT: if the spectrum of every vector lies in `|q 1| ≤ q 0`, then for
  `t > 0` and every real `x` the product of the two evolutions along the light rays at
  `(t - x i) / 2` and `(t + x i) / 2` is the evolution by the time `t` with the translation by `x`
  along the first axis of the space.

FROM WHICH HYPOTHESES: the laws of the translations, no mass of the energy measures at the point
`0`, and for `along_light` the cone in the first momentum.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: no constant enters: every operator here has a norm
of at most one.

THE CONTROLS: for `y = 0` the average is the identity; the semigroup law of `damp` holds with
`|m(q, y)|` also where `m(q, y)` is negative, and there `along_light` fails, so the cone is used in
it and only there.

THE FIELD IT WORKS TOWARDS: the light systems of the module
`TurnsOfThePlaneFromTwoMirrorsAndFewerThanFourPowersForEachInsertion4D`, and with them the
invariance of the limits of the correlators under `O(4)`.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace Aperanton.LightRayEvolutions4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.LorentzForwardTube4D

noncomputable section

/-! ## 1. Two integrals -/

section Integrals

lemma measurable_form (y : Spacetime4) : Measurable fun q : Spacetime4 ↦ minkowskiInner4 q y := by
  have h : Continuous fun q : Spacetime4 ↦ minkowskiInner4 q y := by
    unfold minkowskiInner4
    fun_prop
  exact h.measurable

/-- The average of the waves `exp (i s f)` with the density of Cauchy's law is `exp (-|f|)`, under
    an integral with a bounded factor. -/
lemma average_exp {μ : Measure Spacetime4} [IsFiniteMeasure μ] {f : Spacetime4 → ℝ}
    (hf : Measurable f) {h : Spacetime4 → ℂ} (hh : Measurable h) {C : ℝ} (hC : ∀ q, ‖h q‖ ≤ C) :
    (1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) •
        ∫ q, Complex.exp (Complex.I * ((s * f q : ℝ) : ℂ)) * h q ∂μ
      = ∫ q, ((Real.exp (-|f q|) : ℝ) : ℂ) * h q ∂μ := by
  have hk : Integrable (Function.uncurry fun (s : ℝ) (q : Spacetime4) ↦
      (1 / (1 + s ^ 2) : ℝ) • (Complex.exp (Complex.I * ((s * f q : ℝ) : ℂ)) * h q))
      ((volume : Measure ℝ).prod μ) := by
    have hdom : Integrable (fun p : ℝ × Spacetime4 ↦ (1 + p.1 ^ 2)⁻¹ * C)
        ((volume : Measure ℝ).prod μ) :=
      integrable_inv_one_add_sq.mul_prod (integrable_const C)
    refine hdom.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have m1 : Measurable fun p : ℝ × Spacetime4 ↦ (1 / (1 + p.1 ^ 2) : ℝ) := by fun_prop
      have m2 : Measurable fun p : ℝ × Spacetime4 ↦
          Complex.exp (Complex.I * ((p.1 * f p.2 : ℝ) : ℂ)) * h p.2 := by fun_prop
      exact (m1.smul m2).aestronglyMeasurable
    · change ‖(1 / (1 + p.1 ^ 2) : ℝ) •
        (Complex.exp (Complex.I * ((p.1 * f p.2 : ℝ) : ℂ)) * h p.2)‖ ≤ (1 + p.1 ^ 2)⁻¹ * C
      rw [norm_smul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  have e1 : ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) •
        ∫ q, Complex.exp (Complex.I * ((s * f q : ℝ) : ℂ)) * h q ∂μ
      = ∫ q, (∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) •
        (Complex.exp (Complex.I * ((s * f q : ℝ) : ℂ)) * h q)) ∂μ := by
    rw [← integral_integral_swap hk]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    exact (integral_smul _ _).symm
  rw [e1, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  have e2 : ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) •
        (Complex.exp (Complex.I * ((s * f q : ℝ) : ℂ)) * h q)
      = (∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (f q : ℂ)) / ((1 + s ^ 2 : ℝ) : ℂ))
        * h q := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    change (1 / (1 + s ^ 2) : ℝ) • (Complex.exp (Complex.I * ((s * f q : ℝ) : ℂ)) * h q)
      = Complex.exp (Complex.I * (s : ℂ) * (f q : ℂ)) / ((1 + s ^ 2 : ℝ) : ℂ) * h q
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      ← mul_assoc Complex.I]
    ring
  change (1 / Real.pi : ℝ) • (∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) •
    (Complex.exp (Complex.I * ((s * f q : ℝ) : ℂ)) * h q)) = ((Real.exp (-|f q|) : ℝ) : ℂ) * h q
  rw [e2, OSPoincareAndTube4D.integral_exp_mul_I_div_one_add_sq, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

/-- The transform of Laplace of a bounded density on a function that is not negative is analytic on
    the open half plane. -/
lemma differentiableOn_laplace {μ : Measure Spacetime4} [IsFiniteMeasure μ] {f : Spacetime4 → ℝ}
    (hf : Measurable f) (h0 : ∀ᵐ q ∂μ, 0 ≤ f q) {h : Spacetime4 → ℂ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ᵐ q ∂μ, ‖h q‖ ≤ C) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ q, Complex.exp (-(z * (f q : ℂ))) * h q ∂μ)
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz0 : 0 < z₀.re := hz₀
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = z₀.re / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hre : ∀ z ∈ Metric.ball z₀ δ, δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - z₀)).trans hz.le)).1
    rw [Complex.sub_re] at h1
    linarith
  have hm : ∀ z : ℂ, AEStronglyMeasurable (fun q ↦ Complex.exp (-(z * (f q : ℂ))) * h q) μ :=
    fun z ↦ by
      have : Measurable fun q ↦ Complex.exp (-(z * (f q : ℂ))) * h q := by fun_prop
      exact this.aestronglyMeasurable
  have hnorm : ∀ (z : ℂ) (q : Spacetime4),
      ‖Complex.exp (-(z * (f q : ℂ)))‖ = Real.exp (-(z.re * f q)) := by
    intro z q
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (z : ℂ) q ↦ Complex.exp (-(z * (f q : ℂ))) * h q)
    (F' := fun (z : ℂ) q ↦ Complex.exp (-(z * (f q : ℂ))) * (-(f q : ℂ)) * h q)
    (bound := fun _ ↦ 1 / δ * C) (Metric.ball_mem_nhds z₀ hδ0) (Eventually.of_forall hm)
    ?_ ?_ ?_ (integrable_const _) ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · refine (integrable_const C).mono' (hm z₀) ?_
    filter_upwards [h0, hC] with q hq hq2
    rw [norm_mul, hnorm]
    have h1 : Real.exp (-(z₀.re * f q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz0.le hq))
    calc Real.exp (-(z₀.re * f q)) * ‖h q‖ ≤ 1 * ‖h q‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ C := by rw [one_mul]; exact hq2
  · have : Measurable fun q ↦ Complex.exp (-(z₀ * (f q : ℂ))) * (-(f q : ℂ)) * h q := by fun_prop
    exact this.aestronglyMeasurable
  · filter_upwards [h0, hC] with q hq hq2 z hz
    have h1 := hre z hz
    have h2 : Real.exp (-(z.re * f q)) * f q ≤ 1 / δ := by
      have h3 : Real.exp (-(z.re * f q)) ≤ Real.exp (-(δ * f q)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h1 hq))
      have h4 : δ * f q ≤ Real.exp (δ * f q) := by
        linarith [Real.add_one_le_exp (δ * f q)]
      calc Real.exp (-(z.re * f q)) * f q ≤ Real.exp (-(δ * f q)) * f q :=
            mul_le_mul_of_nonneg_right h3 hq
        _ = Real.exp (-(δ * f q)) * (δ * f q) / δ := by
            field_simp
        _ ≤ Real.exp (-(δ * f q)) * Real.exp (δ * f q) / δ :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le) hδ0.le
        _ = 1 / δ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [norm_mul, norm_mul, hnorm, norm_neg, Complex.norm_real, Real.norm_of_nonneg hq]
    exact mul_le_mul h2 hq2 (norm_nonneg _) (by positivity)
  · refine Eventually.of_forall fun q z _ ↦ ?_
    have h1 : HasDerivAt (fun z : ℂ ↦ -(z * (f q : ℂ))) (-((1 : ℂ) * (f q : ℂ))) z :=
      ((hasDerivAt_id z).mul_const (f q : ℂ)).neg
    rw [one_mul] at h1
    exact h1.cexp.mul_const _

end Integrals

section Laws

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D : OSData E}
  {U : ℝ → (Fin 3 → ℝ) → (OSHilbertC D →L[ℂ] OSHilbertC D)}

/-! ## 2. The average along a line -/

lemma integrable_damp (hL : OSSpaceTimeLaws D U) (y : Spacetime4) (v : OSHilbertC D) :
    Integrable fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) v := by
  have hc1 : Continuous fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun s ↦ by positivity
  have hc2 : Continuous fun s : ℝ ↦ stOp U (s • y) v :=
    (continuous_stOp hL v).comp (continuous_id.smul continuous_const)
  refine (integrable_inv_one_add_sq.mul_const ‖v‖).mono' (hc1.smul hc2).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  rw [norm_smul, norm_stOp hL, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]

/-- **the average of the translations along the line of `y`** with the density of Cauchy's law -/
def damp (hL : OSSpaceTimeLaws D U) (y : Spacetime4) : OSHilbertC D →L[ℂ] OSHilbertC D :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) v
      map_add' := fun u v ↦ by
        have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) (u + v)) =
            fun s ↦ (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) u
              + (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) v := by
          funext s
          rw [map_add, smul_add]
        rw [e, integral_add (integrable_damp hL y u) (integrable_damp hL y v), smul_add]
      map_smul' := fun c v ↦ by
        have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) (c • v)) =
            fun s ↦ c • ((1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) v) := by
          funext s
          rw [map_smul, smul_comm]
        rw [e, integral_smul, smul_comm]
        rfl }
    1 (fun v ↦ by
      change ‖(1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) v‖ ≤ 1 * ‖v‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr Real.pi_pos), one_mul]
      have h1 : ‖∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) v‖ ≤ Real.pi * ‖v‖ := by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        have e : (fun s : ℝ ↦ ‖(1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) v‖) =
            fun s ↦ (1 + s ^ 2)⁻¹ * ‖v‖ := by
          funext s
          rw [norm_smul, norm_stOp hL, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
        rw [e, integral_mul_const, integral_univ_inv_one_add_sq]
      calc 1 / Real.pi * ‖∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) v‖
          ≤ 1 / Real.pi * (Real.pi * ‖v‖) :=
            mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr Real.pi_pos).le
        _ = ‖v‖ := by
            have := Real.pi_pos.ne'
            field_simp)

lemma norm_damp_le (hL : OSSpaceTimeLaws D U) (y : Spacetime4) : ‖damp hL y‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma damp_vacuum (hL : OSSpaceTimeLaws D U) (y : Spacetime4) :
    damp hL y (osVacuumC D) = osVacuumC D := by
  change (1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) (osVacuumC D) = _
  have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) (osVacuumC D)) =
      fun s : ℝ ↦ (1 + s ^ 2)⁻¹ • osVacuumC D := by
    funext s
    rw [stOp_vacuum hL, one_div]
  rw [e, integral_smul_const, integral_univ_inv_one_add_sq, smul_smul,
    one_div_mul_cancel Real.pi_pos.ne', one_smul]

/-- The quadratic form of an average after a translation. -/
lemma inner_stOp_damp (hL : OSSpaceTimeLaws D U) (a y : Spacetime4) (v : OSHilbertC D) :
    inner ℂ v (stOp U a (damp hL y v)) = ∫ q, ((Real.exp (-|minkowskiInner4 q y|) : ℝ) : ℂ)
      * Complex.exp (Complex.I * (minkowskiInner4 q a : ℂ)) ∂(momentumMeasure hL v) := by
  have hi := integrable_damp hL y v
  have e1 : ∀ s : ℝ, stOp U a ((1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) v)
      = (1 / (1 + s ^ 2) : ℝ) • stOp U (a + s • y) v := by
    intro s
    rw [OSPoincareAndTube4D.clm_real_smul, stOp_add hL, ContinuousLinearMap.comp_apply]
  have hi2 : Integrable fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • stOp U (a + s • y) v :=
    ((stOp U a).integrable_comp hi).congr (Eventually.of_forall e1)
  have e0 : stOp U a (damp hL y v)
      = (1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • stOp U (a + s • y) v := by
    change stOp U a ((1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y) v) = _
    rw [OSPoincareAndTube4D.clm_real_smul, ← ContinuousLinearMap.integral_comp_comm _ hi]
    congr 1
    exact integral_congr_ae (Eventually.of_forall e1)
  have hm : Measurable fun q : Spacetime4 ↦
      Complex.exp (Complex.I * (minkowskiInner4 q a : ℂ)) := by
    have := measurable_form a
    fun_prop
  have hC : ∀ q : Spacetime4, ‖Complex.exp (Complex.I * (minkowskiInner4 q a : ℂ))‖ ≤ 1 := by
    intro q
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [← average_exp (measurable_form y) hm hC, e0, inner_smul_right_eq_smul,
    ← integral_inner hi2 v]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  change inner ℂ v ((1 / (1 + s ^ 2) : ℝ) • stOp U (a + s • y) v) = (1 / (1 + s ^ 2) : ℝ) • _
  rw [inner_smul_right_eq_smul, momentumMeasure_spec hL v]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  change Complex.exp (Complex.I * (minkowskiInner4 q (a + s • y) : ℂ))
    = Complex.exp (Complex.I * ((s * minkowskiInner4 q y : ℝ) : ℂ))
      * Complex.exp (Complex.I * (minkowskiInner4 q a : ℂ))
  rw [OSPoincareAndTube4D.minkowskiInner4_add_right,
    OSPoincareAndTube4D.minkowskiInner4_smul_right, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma measurable_exp_neg_abs (y : Spacetime4) :
    Measurable fun q : Spacetime4 ↦ ((Real.exp (-|minkowskiInner4 q y|) : ℝ) : ℂ) := by
  have := measurable_form y
  fun_prop

lemma norm_exp_neg_abs_le (y q : Spacetime4) :
    ‖((Real.exp (-|minkowskiInner4 q y|) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

/-- The quadratic form of an average. -/
lemma inner_damp (hL : OSSpaceTimeLaws D U) (y : Spacetime4) (v : OSHilbertC D) :
    inner ℂ v (damp hL y v)
      = ∫ q, ((Real.exp (-|minkowskiInner4 q y|) : ℝ) : ℂ) ∂(momentumMeasure hL v) := by
  have h := inner_stOp_damp hL 0 y v
  rw [stOp_zero hL] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    change _ * Complex.exp (Complex.I * (minkowskiInner4 q 0 : ℂ)) = _
    rw [minkowskiInner4_right_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]

/-- The quadratic form of two averages. -/
lemma inner_damp_damp (hL : OSSpaceTimeLaws D U) (y₁ y₂ : Spacetime4) (v : OSHilbertC D) :
    inner ℂ v (damp hL y₁ (damp hL y₂ v)) = ∫ q, ((Real.exp (-|minkowskiInner4 q y₁|) : ℝ) : ℂ)
      * ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ) ∂(momentumMeasure hL v) := by
  have hi := integrable_damp hL y₁ (damp hL y₂ v)
  change inner ℂ v ((1 / Real.pi : ℝ) •
    ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • stOp U (s • y₁) (damp hL y₂ v)) = _
  rw [← average_exp (measurable_form y₁) (measurable_exp_neg_abs y₂) (norm_exp_neg_abs_le y₂),
    inner_smul_right_eq_smul, ← integral_inner hi v]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  change inner ℂ v ((1 / (1 + s ^ 2) : ℝ) • stOp U (s • y₁) (damp hL y₂ v))
    = (1 / (1 + s ^ 2) : ℝ) • _
  rw [inner_smul_right_eq_smul, inner_stOp_damp hL]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  change ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ)
      * Complex.exp (Complex.I * (minkowskiInner4 q (s • y₁) : ℂ))
    = Complex.exp (Complex.I * ((s * minkowskiInner4 q y₁ : ℝ) : ℂ))
      * ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ)
  rw [OSPoincareAndTube4D.minkowskiInner4_smul_right, mul_comm]

/-! ## 3. The averages along one line are a semigroup, and its complex powers -/

lemma damp_isSelfAdjoint (hL : OSSpaceTimeLaws D U) (y : Spacetime4) :
    IsSelfAdjoint (damp hL y) := by
  change star (damp hL y) = damp hL y
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine OSPoincareAndTube4D.clm_eq_of_inner_self_eq fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_damp, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun q ↦ Complex.conj_ofReal _)

lemma damp_add (hL : OSSpaceTimeLaws D U) (y : Spacetime4) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    damp hL ((s + t) • y) = damp hL (s • y) * damp hL (t • y) := by
  refine OSPoincareAndTube4D.clm_eq_of_inner_self_eq fun v ↦ ?_
  change _ = inner ℂ v (damp hL (s • y) (damp hL (t • y) v))
  rw [inner_damp, inner_damp_damp]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  change ((Real.exp (-|minkowskiInner4 q ((s + t) • y)|) : ℝ) : ℂ)
    = ((Real.exp (-|minkowskiInner4 q (s • y)|) : ℝ) : ℂ)
      * ((Real.exp (-|minkowskiInner4 q (t • y)|) : ℝ) : ℂ)
  rw [OSPoincareAndTube4D.minkowskiInner4_smul_right,
    OSPoincareAndTube4D.minkowskiInner4_smul_right,
    OSPoincareAndTube4D.minkowskiInner4_smul_right, abs_mul, abs_mul, abs_mul, abs_of_pos hs,
    abs_of_pos ht, abs_of_pos (add_pos hs ht), ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- **The averages along the line of `y` are a symmetric semigroup of contractions.** -/
theorem isSymContrSemigroup_damp (hL : OSSpaceTimeLaws D U) (y : Spacetime4) :
    IsSymContrSemigroup fun t : ℝ ↦ damp hL (t • y) where
  add := fun hs ht ↦ damp_add hL y hs ht
  sa := fun _ ↦ damp_isSelfAdjoint hL _
  norm_le := fun _ ↦ norm_damp_le hL _

lemma damp_nonneg (hL : OSSpaceTimeLaws D U) (y : Spacetime4) : 0 ≤ damp hL y := by
  have h := (isSymContrSemigroup_damp hL y).gen_nonneg
  change 0 ≤ damp hL ((1 : ℝ) • y) at h
  rwa [one_smul] at h

lemma damp_eq_hpow (hL : OSSpaceTimeLaws D U) (y : Spacetime4) {t : ℝ} (ht : 0 < t) :
    hpow (damp hL y) (t : ℂ) = damp hL (t • y) := by
  have h := (isSymContrSemigroup_damp hL y).eq_hpow ht
  change damp hL (t • y) = hpow (damp hL ((1 : ℝ) • y)) (t : ℂ) at h
  rw [one_smul] at h
  exact h.symm

/-- **the evolution along the line of `y`**, of the complex order `z` -/
def along (hL : OSSpaceTimeLaws D U) (y : Spacetime4) (z : ℂ) : OSHilbertC D →L[ℂ] OSHilbertC D :=
  evo (damp hL y) z

lemma along_ofReal (hL : OSSpaceTimeLaws D U) (y : Spacetime4) {t : ℝ} (ht : 0 < t) :
    along hL y (t : ℂ) = damp hL (t • y) := by
  unfold along
  rw [evo_of_pos (by rwa [Complex.ofReal_re]), damp_eq_hpow hL y ht]

lemma differentiableOn_along (hL : OSSpaceTimeLaws D U) (y : Spacetime4) :
    DifferentiableOn ℂ (along hL y) {z : ℂ | 0 < z.re} :=
  differentiableOn_evo (damp_nonneg hL y) (norm_damp_le hL y)

lemma norm_along_le (hL : OSSpaceTimeLaws D U) (y : Spacetime4) {z : ℂ} (hz : 0 < z.re) :
    ‖along hL y z‖ ≤ 1 :=
  norm_evo_le (damp_nonneg hL y) (norm_damp_le hL y) hz.le

lemma along_add (hL : OSSpaceTimeLaws D U) (y : Spacetime4) {z w : ℂ} (hz : 0 < z.re)
    (hw : 0 < w.re) : along hL y (z + w) = along hL y z * along hL y w :=
  evo_add (damp_nonneg hL y) (norm_damp_le hL y) hz.le hw.le

lemma along_star (hL : OSSpaceTimeLaws D U) (y : Spacetime4) {z : ℂ} (hz : 0 < z.re) :
    star (along hL y z) = along hL y (conj z) :=
  evo_star (damp_nonneg hL y) (norm_damp_le hL y) hz.le

lemma along_vacuum (hL : OSSpaceTimeLaws D U) (y : Spacetime4) {z : ℂ} (hz : 0 < z.re) :
    along hL y z (osVacuumC D) = osVacuumC D :=
  evo_apply_eq_of_fixed (damp_nonneg hL y) (norm_damp_le hL y)
    (fun t ht ↦ by rw [damp_eq_hpow hL y ht, damp_vacuum]) hz.le

/-! ## 4. Two lines on which the spectrum is not negative -/

/-- **The quadratic form of two evolutions**, along two lines on which the form of Minkowski is not
    negative on the spectrum. -/
theorem inner_along_along (hL : OSSpaceTimeLaws D U) {y₁ y₂ : Spacetime4}
    (h1 : ∀ v : OSHilbertC D, ∀ᵐ q ∂(momentumMeasure hL v), 0 ≤ minkowskiInner4 q y₁)
    (h2 : ∀ v : OSHilbertC D, ∀ᵐ q ∂(momentumMeasure hL v), 0 ≤ minkowskiInner4 q y₂)
    (v : OSHilbertC D) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    inner ℂ v (along hL y₁ a (along hL y₂ b v))
      = ∫ q, Complex.exp (-(a * (minkowskiInner4 q y₁ : ℂ)))
        * Complex.exp (-(b * (minkowskiInner4 q y₂ : ℂ))) ∂(momentumMeasure hL v) := by
  have m1 := measurable_form y₁
  have m2 := measurable_form y₂
  have real : ∀ s t : ℝ, 0 < s → 0 < t → inner ℂ v (along hL y₁ (s : ℂ) (along hL y₂ (t : ℂ) v))
      = ∫ q, Complex.exp (-((s : ℂ) * (minkowskiInner4 q y₁ : ℂ)))
        * Complex.exp (-((t : ℂ) * (minkowskiInner4 q y₂ : ℂ))) ∂(momentumMeasure hL v) := by
    intro s t hs ht
    rw [along_ofReal hL y₁ hs, along_ofReal hL y₂ ht, inner_damp_damp]
    refine integral_congr_ae ?_
    filter_upwards [h1 v, h2 v] with q hq1 hq2
    rw [OSPoincareAndTube4D.minkowskiInner4_smul_right,
      OSPoincareAndTube4D.minkowskiInner4_smul_right, abs_of_nonneg (mul_nonneg hs.le hq1),
      abs_of_nonneg (mul_nonneg ht.le hq2)]
    push_cast
    rfl
  have one_le : ∀ {c : ℂ} {y : Spacetime4}, 0 < c.re →
      (∀ᵐ q ∂(momentumMeasure hL v), 0 ≤ minkowskiInner4 q y) →
      ∀ᵐ q ∂(momentumMeasure hL v), ‖Complex.exp (-(c * (minkowskiInner4 q y : ℂ)))‖ ≤ 1 := by
    intro c y hc hy
    filter_upwards [hy] with q hq
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hq))
  have half : ∀ {t : ℝ}, 0 < t → ∀ {a : ℂ}, 0 < a.re →
      inner ℂ v (along hL y₁ a (along hL y₂ (t : ℂ) v))
        = ∫ q, Complex.exp (-(a * (minkowskiInner4 q y₁ : ℂ)))
          * Complex.exp (-((t : ℂ) * (minkowskiInner4 q y₂ : ℂ))) ∂(momentumMeasure hL v) := by
    intro t ht a ha
    refine eq_of_eq_ofReal_of_differentiableOn
      (F := fun a ↦ inner ℂ v (along hL y₁ a (along hL y₂ (t : ℂ) v)))
      (G := fun a ↦ ∫ q, Complex.exp (-(a * (minkowskiInner4 q y₁ : ℂ)))
        * Complex.exp (-((t : ℂ) * (minkowskiInner4 q y₂ : ℂ))) ∂(momentumMeasure hL v))
      ?_ ?_ (fun s hs ↦ real s t hs ht) ha
    · exact (innerSL ℂ v).differentiable.comp_differentiableOn
        ((differentiableOn_along hL y₁).clm_apply (differentiableOn_const _))
    · exact differentiableOn_laplace m1 (h1 v) (by fun_prop)
        (one_le (by rwa [Complex.ofReal_re]) (h2 v))
  refine eq_of_eq_ofReal_of_differentiableOn
    (F := fun b ↦ inner ℂ v (along hL y₁ a (along hL y₂ b v)))
    (G := fun b ↦ ∫ q, Complex.exp (-(a * (minkowskiInner4 q y₁ : ℂ)))
      * Complex.exp (-(b * (minkowskiInner4 q y₂ : ℂ))) ∂(momentumMeasure hL v))
    ?_ ?_ (fun t ht ↦ half ht ha) hb
  · exact (innerSL ℂ v).differentiable.comp_differentiableOn
      ((along hL y₁ a).differentiable.comp_differentiableOn
        ((differentiableOn_along hL y₂).clm_apply (differentiableOn_const _)))
  · have h3 := differentiableOn_laplace m2 (h2 v)
      (h := fun q ↦ Complex.exp (-(a * (minkowskiInner4 q y₁ : ℂ)))) (by fun_prop)
      (one_le ha (h1 v))
    refine h3.congr fun b _ ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    exact mul_comm _ _

/-- Two such evolutions commute. -/
theorem along_comm (hL : OSSpaceTimeLaws D U) {y₁ y₂ : Spacetime4}
    (h1 : ∀ v : OSHilbertC D, ∀ᵐ q ∂(momentumMeasure hL v), 0 ≤ minkowskiInner4 q y₁)
    (h2 : ∀ v : OSHilbertC D, ∀ᵐ q ∂(momentumMeasure hL v), 0 ≤ minkowskiInner4 q y₂) {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) :
    along hL y₂ b * along hL y₁ a = along hL y₁ a * along hL y₂ b := by
  refine OSPoincareAndTube4D.clm_eq_of_inner_self_eq fun v ↦ ?_
  change inner ℂ v (along hL y₂ b (along hL y₁ a v)) = inner ℂ v (along hL y₁ a (along hL y₂ b v))
  rw [inner_along_along hL h2 h1 v hb ha, inner_along_along hL h1 h2 v ha hb]
  exact integral_congr_ae (Eventually.of_forall fun q ↦ mul_comm _ _)

/-! ## 5. The two light rays -/

/-- the direction of the first light ray: `m(q, ray₁) = q 0 - q 1` -/
def ray₁ : Spacetime4 := ![1, 1, 0, 0]

/-- the direction of the second light ray: `m(q, ray₂) = q 0 + q 1` -/
def ray₂ : Spacetime4 := ![1, -1, 0, 0]

/-- the translation by `x` along the first axis of the space -/
def alongAxis (x : ℝ) : Spacetime4 := ![0, x, 0, 0]

lemma form_ray₁ (q : Spacetime4) : minkowskiInner4 q ray₁ = q 0 - q 1 := by
  simp [minkowskiInner4, ray₁]

lemma form_ray₂ (q : Spacetime4) : minkowskiInner4 q ray₂ = q 0 + q 1 := by
  simp [minkowskiInner4, ray₂]

lemma form_alongAxis (q : Spacetime4) (x : ℝ) : minkowskiInner4 q (alongAxis x) = -(q 1 * x) := by
  simp [minkowskiInner4, alongAxis]

lemma nonneg_ray₁ (hL : OSSpaceTimeLaws D U)
    (hcone : ∀ v : OSHilbertC D, ∀ᵐ q ∂(momentumMeasure hL v), |q 1| ≤ q 0) (v : OSHilbertC D) :
    ∀ᵐ q ∂(momentumMeasure hL v), 0 ≤ minkowskiInner4 q ray₁ := by
  filter_upwards [hcone v] with q hq
  rw [form_ray₁]
  linarith [(abs_le.mp hq).2]

lemma nonneg_ray₂ (hL : OSSpaceTimeLaws D U)
    (hcone : ∀ v : OSHilbertC D, ∀ᵐ q ∂(momentumMeasure hL v), |q 1| ≤ q 0) (v : OSHilbertC D) :
    ∀ᵐ q ∂(momentumMeasure hL v), 0 ≤ minkowskiInner4 q ray₂ := by
  filter_upwards [hcone v] with q hq
  rw [form_ray₂]
  linarith [(abs_le.mp hq).1]

/-- **THE TWO LIGHT RAYS TOGETHER ARE THE TIME AND THE SPACE**: if the spectrum of every vector lies
    in the cone `|q 1| ≤ q 0`, the product of the evolutions along the two light rays at
    `(t - x i) / 2` and `(t + x i) / 2` is the evolution by the time `t` with the translation by `x`
    along the first axis of the space. -/
theorem along_light (hL : OSSpaceTimeLaws D U)
    (h0 : ∀ w : OSHilbertC D, energyMeasure D w {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    (hcone : ∀ v : OSHilbertC D, ∀ᵐ q ∂(momentumMeasure hL v), |q 1| ≤ q 0) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    along hL ray₁ (((t : ℂ) - x * Complex.I) / 2) * along hL ray₂ (((t : ℂ) + x * Complex.I) / 2)
      = Cx.map (osSemigroup D t) * stOp U (alongAxis x) := by
  have r1 : (((t : ℂ) - x * Complex.I) / 2).re = t / 2 := by
    have e : ((t : ℂ) - x * Complex.I) / 2
        = ((t / 2 : ℝ) : ℂ) + ((-x / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e]
    simp
  have r2 : (((t : ℂ) + x * Complex.I) / 2).re = t / 2 := by
    have e : ((t : ℂ) + x * Complex.I) / 2 = ((t / 2 : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e]
    simp
  refine OSPoincareAndTube4D.clm_eq_of_inner_self_eq fun v ↦ ?_
  change inner ℂ v (along hL ray₁ _ (along hL ray₂ _ v))
    = inner ℂ v (Cx.map (osSemigroup D t) (stOp U (alongAxis x) v))
  rw [inner_along_along hL (nonneg_ray₁ hL hcone) (nonneg_ray₂ hL hcone) v
      (by rw [r1]; linarith) (by rw [r2]; linarith),
    inner_semigroup_stOp_eq_integral hL h0 v ht (alongAxis x)]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  change Complex.exp (-(((t : ℂ) - x * Complex.I) / 2 * (minkowskiInner4 q ray₁ : ℂ)))
      * Complex.exp (-(((t : ℂ) + x * Complex.I) / 2 * (minkowskiInner4 q ray₂ : ℂ)))
    = ((Real.exp (-(t * q 0)) : ℝ) : ℂ)
      * Complex.exp (Complex.I * (minkowskiInner4 q (alongAxis x) : ℂ))
  rw [form_ray₁, form_ray₂, form_alongAxis, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

end Laws

end

end Aperanton.LightRayEvolutions4D
