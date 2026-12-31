/-
  RhombusMomentProbe.lean -- known answers K47 for rows D1, D2, D5 and C4 of the Clay spec page's
  section 55 and row C3' of its section 51.4 (modules ConjugateSlotPolar, RectExpMoment,
  RhombusExpMoment, OffDiagBoostMoment4D), and the axioms of their statements.

    (a) D2 on the real segment at numbers: `τ = 3`, `u = 4`: `ρ = 5` and `cos θ = 3/5`
        (the triangle 3, 4, 5; the cosine from Mathlib's `Complex.cos_arg`, not from the module).
    (b) D2 on the imaginary segment at numbers: `τ = 5`, `s = 3`: `ρ = 4` and `θ = i ln 2`.
    (c) D1 at a function with a known derivative: `y ↦ ⟪conj(y) a, y c⟫ = y² ⟪a, c⟫` has the
        derivative `2 y₀ ⟪a, c⟫`; D1's formula at this function is that number.
    (d) C3' is attained: the unit mass at `p = 1`, `b = 1`, `ε = 2`; the extension is bounded by `e`
        on the rectangle and the moment is `e`.
    (e) D5 at the unit mass at `X = 1`, `τ = 2`, `T = 1`, `s = 1`: the moment is `e`, and `g(i) = e`.
    (f) C4 at the vacuum (55.3, known answer (a)): for `x.P = vac` the left side of C4, taken from
        the measure of `v = (∫ k) Ω`, and its right side, taken from row C5 and the fixed vector,
        are both `(∫ k)²`.
    (g) the live side (55.3, (b)): for the wave of section 44's control, a family with the four
        properties and without the invariance under `O(4)`, `∫ e^{-τ q₀ + s q₁} dμ = ‖v‖² cosh s`,
        which is more than `‖v‖²` at `τ = 2`, `s = 1`: the corollary `≤ ‖v‖²` of C4 is false for it.
  Expected: every `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.OffDiagBoostMoment4D
import Aperanton.OffDiagMomentumControl4D

open MeasureTheory
open scoped ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet Aperanton.OffDiagBoostCurves
open Aperanton.PolarPoint Aperanton.StripMoment

/-- **K47 (a).** -/
theorem k47_a :
    rhoC 3 ((4 : ℝ) : ℂ) = ((5 : ℝ) : ℂ) ∧ Real.cos (thetaC 3 ((4 : ℝ) : ℂ)).re = 3 / 5 := by
  have hre : (zp 3 ((4 : ℝ) : ℂ)).re = 3 := by simp [zp]
  have him : (zp 3 ((4 : ℝ) : ℂ)).im = 4 := by simp [zp]
  have hn : ‖zp 3 ((4 : ℝ) : ℂ)‖ = 5 := by
    have h : ‖zp 3 ((4 : ℝ) : ℂ)‖ ^ 2 = 5 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      norm_num
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp h
  have hne : zp 3 ((4 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    norm_num at hn
  refine ⟨?_, ?_⟩
  · rw [rhoC_ofReal (by norm_num : (0 : ℝ) < 3) 4, hn]
  · rw [thetaC_ofReal (by norm_num : (0 : ℝ) < 3) 4, Complex.ofReal_re, Complex.cos_arg hne,
      hre, hn]

/-- **K47 (b).** -/
theorem k47_b :
    rhoC 5 (((3 : ℝ) : ℂ) * Complex.I) = ((4 : ℝ) : ℂ) ∧
      thetaC 5 (((3 : ℝ) : ℂ) * Complex.I) = Complex.I * ((Real.log 2 : ℝ) : ℂ) := by
  have hs : |(3 : ℝ)| < 5 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have h1 : rhoR 5 3 = 4 := by
    unfold rhoR
    rw [show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h2 : chiR 5 3 = Real.log 2 := by
    unfold chiR
    rw [show (5 : ℝ) + 3 = 2 ^ 3 by norm_num, show (5 : ℝ) - 3 = 2 by norm_num, Real.log_pow]
    push_cast
    ring
  exact ⟨by rw [rhoC_mul_I hs, h1], by rw [thetaC_mul_I hs, h2]⟩

/-- **K47 (c).** -/
theorem k47_c {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (a c : K) (y₀ : ℂ) :
    HasDerivAt (fun y : ℂ ↦ inner ℂ ((conj y) • a) (y • c))
        (inner ℂ a (y₀ • c) + inner ℂ ((conj y₀) • a) c) y₀ ∧
      inner ℂ a (y₀ • c) + inner ℂ ((conj y₀) • a) c = 2 * y₀ * inner ℂ a c ∧
      HasDerivAt (fun y : ℂ ↦ inner ℂ ((conj y) • a) (y • c)) (2 * y₀ * inner ℂ a c) y₀ := by
  have hF : HasDerivAt (fun z : ℂ ↦ z • a) a (conj y₀) := by
    simpa using (hasDerivAt_id (conj y₀)).smul_const a
  have hb : HasDerivAt (fun y : ℂ ↦ y • c) c y₀ := by
    simpa using (hasDerivAt_id y₀).smul_const c
  have hval : inner ℂ a (y₀ • c) + inner ℂ ((conj y₀) • a) c = 2 * y₀ * inner ℂ a c := by
    rw [inner_smul_right, inner_smul_left, Complex.conj_conj]
    ring
  have hdirect : HasDerivAt (fun y : ℂ ↦ inner ℂ ((conj y) • a) (y • c))
      (2 * y₀ * inner ℂ a c) y₀ := by
    have e : (fun y : ℂ ↦ inner ℂ ((conj y) • a) (y • c)) =
        fun y : ℂ ↦ y ^ 2 * inner ℂ a c := by
      funext y
      rw [inner_smul_right, inner_smul_left, Complex.conj_conj]
      ring
    rw [e]
    exact ((hasDerivAt_pow 2 y₀).mul_const (inner ℂ a c)).congr_deriv (by norm_num)
  exact ⟨hasDerivAt_inner_conj hF hb, hval, hdirect⟩

/-- **K47 (d).** -/
theorem k47_d :
    (∫ p : ℝ, Real.exp (1 * p) ∂(Measure.dirac (1 : ℝ))) = Real.exp 1 ∧
      (∫ p : ℝ, Real.exp (1 * p) ∂(Measure.dirac (1 : ℝ))) ≤ Real.exp 1 := by
  refine ⟨by rw [integral_dirac, mul_one], ?_⟩
  have hg : ∀ z : ℂ, |z.re| ≤ 2 → 0 ≤ z.im → z.im ≤ 1 →
      DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (-(Complex.I * z))) z :=
    fun z _ _ _ ↦ (((differentiableAt_const Complex.I).mul differentiableAt_id).neg).cexp
  have hC : ∀ z : ℂ, |z.re| ≤ 2 → 0 ≤ z.im → z.im ≤ 1 →
      ‖Complex.exp (-(Complex.I * z))‖ ≤ Real.exp 1 := by
    intro z _ _ h1
    have e : (-(Complex.I * z)).re = z.im := by simp
    rw [Complex.norm_exp, e]
    exact Real.exp_le_exp.mpr h1
  have hreal : ∀ y : ℝ, |y| ≤ 2 → Complex.exp (-(Complex.I * (y : ℂ))) =
      ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂(Measure.dirac (1 : ℝ)) := by
    intro y _
    rw [integral_dirac, Complex.ofReal_one, mul_one]
  exact (rect_exp_moment (Measure.dirac (1 : ℝ)) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) (fun z : ℂ ↦ Complex.exp (-(Complex.I * z))) hg hC hreal).2

/-- **K47 (e).** -/
theorem k47_e :
    ((∫ ω : ℝ, Real.exp (1 * ω) ∂(Measure.dirac (1 : ℝ)) : ℝ) : ℂ) =
        Complex.exp (-(Complex.I * (((1 : ℝ) : ℂ) * Complex.I))) ∧
      (∫ ω : ℝ, Real.exp (1 * ω) ∂(Measure.dirac (1 : ℝ))) = Real.exp 1 ∧
      Complex.exp (-(Complex.I * (((1 : ℝ) : ℂ) * Complex.I))) = ((Real.exp 1 : ℝ) : ℂ) := by
  have hg : ∀ y ∈ rhombus 2 1,
      DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (-(Complex.I * z))) y :=
    fun y _ ↦ (((differentiableAt_const Complex.I).mul differentiableAt_id).neg).cexp
  have hC : ∀ y ∈ rhombus 2 1, ‖Complex.exp (-(Complex.I * y))‖ ≤ Real.exp 2 := by
    intro y hy
    have e : (-(Complex.I * y)).re = y.im := by simp
    rw [Complex.norm_exp, e]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hy.1.le)
  have hreal : ∀ u : ℝ, (u : ℂ) ∈ rhombus 2 1 → Complex.exp (-(Complex.I * (u : ℂ))) =
      ∫ ω : ℝ, Complex.exp (-(Complex.I * ((id ω : ℝ) : ℂ) * (u : ℂ)))
        ∂(Measure.dirac (1 : ℝ)) := by
    intro u _
    rw [integral_dirac]
    simp
  have hs : |(1 : ℝ)| < 2 := by
    rw [abs_one]
    norm_num
  have h := (rhombus_exp_moment (μ := Measure.dirac (1 : ℝ)) (X := id) measurable_id
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) hg hC hreal hs).2
  refine ⟨h, by rw [integral_dirac, mul_one], ?_⟩
  have e : -(Complex.I * (((1 : ℝ) : ℂ) * Complex.I)) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one, one_mul, Complex.I_mul_I, neg_neg]
  rw [e, Complex.ofReal_exp]

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **K47 (f).** -/
theorem k47_f (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) (hx : x.P = vac) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < x.δ)
    {τ s : ℝ} (hs : |s| < τ) :
    (∫ q : Spacetime4, Real.exp (-(τ * q 0)) * Real.exp (s * q 1)
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))) = (∫ u, k u) ^ 2 ∧
      inner ℂ (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))
        (hpow (osGen (osDataOfOffDiag hS)) ((rhoR τ s : ℝ) : ℂ)
          (jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s)
            (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))) =
        (((∫ u, k u) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ u, k u := ⟨_, rfl⟩
  rw [← hc]
  have hΩ : chainVec hS vac = osVacuumC (osDataOfOffDiag hS) := rfl
  have hv : mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0 =
      (c : ℂ) • osVacuumC (osDataOfOffDiag hS) := by
    rw [mol_vac hS x hx hk (by rw [abs_zero, add_zero]; exact hr.le), ← hc, hΩ,
      Complex.coe_smul]
  have hint := (moment_eq hS ho4 x hk hr hs).1
  rw [hv] at hint
  have hperp : perpC ((c : ℂ) • osVacuumC (osDataOfOffDiag hS)) = 0 := by
    unfold perpC
    rw [inner_smul_right, inner_vac_vac, mul_one, sub_self]
  have hzero : momentumMeasure (offDiag_spaceTimeLaws hS)
      (0 : OSHilbertC (osDataOfOffDiag hS)) = 0 := by
    have h := momentumMeasure_real_univ (offDiag_spaceTimeLaws hS)
      (0 : OSHilbertC (osDataOfOffDiag hS))
    rw [norm_zero, zero_pow two_ne_zero] at h
    exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h)
  have hG : jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) (-chiR τ s)
      ((c : ℂ) • osVacuumC (osDataOfOffDiag hS)) =
      (c : ℂ) • osVacuumC (osDataOfOffDiag hS) := by
    rw [map_smul]
    congr 1
    exact boost_fixes_vacuum hS ho4 (-chiR τ s)
  have hP : hpow (osGen (osDataOfOffDiag hS)) ((rhoR τ s : ℝ) : ℂ)
      ((c : ℂ) • osVacuumC (osDataOfOffDiag hS)) =
      (c : ℂ) • osVacuumC (osDataOfOffDiag hS) := by
    rw [hpow_osGen_ofReal (osDataOfOffDiag hS) (rhoR_pos hs), map_smul]
    congr 1
    show Cx.map (osSemigroup (osDataOfOffDiag hS) (rhoR τ s))
      (Cx.ofReal (osVacuum (osDataOfOffDiag hS))) = Cx.ofReal (osVacuum (osDataOfOffDiag hS))
    rw [Cx.map_ofReal, osSemigroup_vacuum (osDataOfOffDiag hS) (rhoR_pos hs).le]
  refine ⟨?_, ?_⟩
  · rw [hv, (integral_perp_add (offDiag_spaceTimeLaws hS) _ hint).2, hperp, hzero,
      integral_zero_measure, zero_add, inner_smul_right, inner_vac_vac, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    show c ^ 2 * (Real.exp (-(τ * (0 : Spacetime4) 0)) * Real.exp (s * (0 : Spacetime4) 1)) =
      c ^ 2
    rw [Pi.zero_apply, Pi.zero_apply, mul_zero, mul_zero, neg_zero, Real.exp_zero, mul_one,
      mul_one]
  · rw [hv, hG, hP, inner_smul_left, inner_smul_right, inner_vac_vac, Complex.conj_ofReal]
    push_cast
    ring

/-- **K47 (g).** -/
theorem k47_g :
    (∫ q : Spacetime4, Real.exp (-(2 * q 0)) * Real.exp (1 * q 1)
        ∂(momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1)) vW)) =
        ‖vW‖ ^ 2 * Real.cosh 1 ∧
      ‖vW‖ ^ 2 < ∫ q : Spacetime4, Real.exp (-(2 * q 0)) * Real.exp (1 * q 1)
        ∂(momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1)) vW) := by
  have hc : (0 : ℝ) ≤ ‖vW‖ ^ 2 / 2 := by positivity
  have hval : (∫ q : Spacetime4, Real.exp (-(2 * q 0)) * Real.exp (1 * q 1)
      ∂(momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1)) vW)) =
      ‖vW‖ ^ 2 * Real.cosh 1 := by
    rw [wave_momentumMeasure, integral_smul_measure,
      integral_add_measure (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top),
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul,
      waveMom_zero, waveMom_zero, waveMom_one, waveMom_one, Real.cosh_eq]
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one, mul_neg]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have h1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  nlinarith [mul_pos norm_sq_vW_pos (sub_pos.mpr h1)]

#print axioms k47_a
#print axioms k47_b
#print axioms k47_c
#print axioms k47_d
#print axioms k47_e
#print axioms k47_f
#print axioms k47_g
