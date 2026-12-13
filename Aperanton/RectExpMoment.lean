/-
  Aperanton/RectExpMoment.lean -- THE STRIP LEMMA ON A RECTANGLE: A CHARACTERISTIC FUNCTION WITH A
  BOUNDED DIFFERENTIABLE EXTENSION TO A RECTANGLE WIDER THAN IT IS TALL HAS THE EXPONENTIAL MOMENT
  AT THE HEIGHT OF THE RECTANGLE, BOUNDED BY THE BOUND OF THE EXTENSION.  NO DATUM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51.4
  (staked alone, before any line of this file), row C3', with the constant of section 55.4
  (`f801a968ee`).  No datum, no family and no field theory in this file.

  What is proved.
   C3'  `rect_exp_moment`: `ν` a finite measure on `ℝ`, `0 < b < ε`, `g : ℂ → ℂ` differentiable at
        every point `x + i s` with `|x| ≤ ε`, `0 ≤ s ≤ b`, `‖g‖ ≤ C` there, and
        `g(y) = ∫ e^{-ipy} dν(p)` at every real `|y| ≤ ε`.  Then `p ↦ e^{bp}` is integrable for `ν`
        and `∫ e^{bp} dν ≤ C`.
        `rect_exp_moment_map`: the same for a real measurable function on a finite measure space.
   Its steps: `rect_cauchy` (Cauchy's theorem on the rectangle of corners `-ε`, `ε + ib` for the
   kernel `e^{-a(z - ib)²}` times `g`); `norm_top_rect_le`, `norm_vertical_rect_le` (the three
   edges); `gauss_rect_le`:
       `N ∫ e^{bp - p²/(4a)} dν ≤ N C + 2 e^{-a(ε² - b²)} C b + 2 ν(ℝ) N e^{-a(ε² - b²)}`,
   `N = ∫ e^{-ay²} dy`; `one_le_gauss_mul` (`1 ≤ N (1 + a)`); then `a → ∞`.

  Classical (the extension of a characteristic function; Lukacs).  The kernel and its transform
  are those of `StripExpMoment` (section 45's S1).
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.StripExpMoment

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical

namespace Aperanton.StripMoment

noncomputable section

section Rect

variable {a b ε C : ℝ} {g : ℂ → ℂ}

lemma const_nonneg_rect (hb : 0 < b) (hε : 0 < ε)
    (hC : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C) : 0 ≤ C :=
  (norm_nonneg (g 0)).trans (hC 0 (by rw [Complex.zero_re, abs_zero]; exact hε.le)
    (by rw [Complex.zero_im]) (by rw [Complex.zero_im]; exact hb.le))

lemma norm_gh_rect_le (hC : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C) {x s : ℝ}
    (hx : |x| ≤ ε) (hs0 : 0 ≤ s) (hsb : s ≤ b) :
    ‖gh a b g ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ Real.exp (-a * (x ^ 2 - (s - b) ^ 2)) * C := by
  unfold gh
  rw [norm_mul, norm_gK, line_re, line_im]
  exact mul_le_mul_of_nonneg_left
    (hC _ (by rw [line_re]; exact hx) (by rw [line_im]; exact hs0) (by rw [line_im]; exact hsb))
    (Real.exp_pos _).le

/-- The vertical sides of the rectangle. -/
lemma norm_vertical_rect_le (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (hC : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C) {r : ℝ} (hr : |r| = ε) :
    ‖∫ y : ℝ in (0 : ℝ)..b, gh a b g ((r : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (-a * (ε ^ 2 - b ^ 2)) * C * |b - 0| := by
  have hC0 : 0 ≤ C := const_nonneg_rect hb hε hC
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
  rw [Set.uIoc_of_le hb.le] at hy
  refine (norm_gh_rect_le hC hr.le hy.1.le hy.2).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hC0
  have h1 : (y - b) ^ 2 ≤ b ^ 2 := by
    nlinarith [mul_nonneg hy.1.le (sub_nonneg.mpr hy.2), mul_nonneg hy.1.le hb.le]
  have h2 : r ^ 2 = ε ^ 2 := by rw [← hr, sq_abs]
  rw [h2]
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h1)]

/-- The upper side of the rectangle. -/
lemma norm_top_rect_le (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (hC : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C) :
    ‖∫ x : ℝ in (-ε)..ε, gh a b g ((x : ℂ) + (b : ℂ) * Complex.I)‖ ≤
      (∫ y : ℝ, Real.exp (-a * y ^ 2)) * C := by
  have hC0 : 0 ≤ C := const_nonneg_rect hb hε hC
  have hle : -ε ≤ ε := by linarith
  have hGi : Integrable fun x : ℝ ↦ Real.exp (-a * x ^ 2) * C :=
    (integrable_exp_neg_mul_sq ha).mul_const C
  have h1 : ‖∫ x : ℝ in (-ε)..ε, gh a b g ((x : ℂ) + (b : ℂ) * Complex.I)‖ ≤
      ∫ x : ℝ in (-ε)..ε, Real.exp (-a * x ^ 2) * C := by
    refine intervalIntegral.norm_integral_le_of_norm_le hle
      (Eventually.of_forall fun x hx ↦ ?_) hGi.intervalIntegrable
    have hxε : |x| ≤ ε := abs_le.mpr ⟨hx.1.le, hx.2⟩
    have h := norm_gh_rect_le (a := a) hC hxε hb.le le_rfl
    rw [sub_self, zero_pow two_ne_zero, sub_zero] at h
    exact h
  refine h1.trans ?_
  rw [intervalIntegral.integral_of_le hle, ← integral_mul_const]
  exact setIntegral_le_integral hGi
    (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le hC0)

/-- **CAUCHY'S THEOREM ON THE RECTANGLE** of corners `-ε`, `ε + i b`. -/
lemma rect_cauchy (hb : 0 < b) (hε : 0 < ε)
    (hg : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z) :
    (∫ x : ℝ in (-ε)..ε, gh a b g (x : ℂ))
        - (∫ x : ℝ in (-ε)..ε, gh a b g ((x : ℂ) + (b : ℂ) * Complex.I))
        + Complex.I • (∫ y : ℝ in (0 : ℝ)..b, gh a b g (((ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        - Complex.I • (∫ y : ℝ in (0 : ℝ)..b,
            gh a b g (((-ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (gh a b g)
    ((-ε : ℝ) : ℂ) (⟨ε, b⟩ : ℂ) (by
      intro z hz
      have hz1 : z.re ∈ Set.uIcc (-ε) ε := (Complex.mem_reProdIm.mp hz).1
      have hz2 : z.im ∈ Set.uIcc (0 : ℝ) b := (Complex.mem_reProdIm.mp hz).2
      rw [Set.uIcc_of_le (by linarith)] at hz1
      rw [Set.uIcc_of_le hb.le] at hz2
      have hd : DifferentiableAt ℂ (fun w : ℂ ↦ gK a b w * g w) z :=
        ((differentiable_gK a b) z).mul (hg z (abs_le.mpr ⟨hz1.1, hz1.2⟩) hz2.1 hz2.2)
      exact hd.differentiableWithinAt)
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul, add_zero]
    at hrect
  exact hrect

/-- `1 ≤ N (1 + a)` for `N = ∫ e^{-a y²} dy = √(π/a)`. -/
lemma one_le_gauss_mul (ha : 0 < a) : 1 ≤ (∫ y : ℝ, Real.exp (-a * y ^ 2)) * (1 + a) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ y : ℝ, Real.exp (-a * y ^ 2) := ⟨_, rfl⟩
  rw [← hN]
  have hNpos : 0 < N := by
    rw [hN, integral_gaussian]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)
  have hN2 : N * N = Real.pi / a := by
    rw [hN, integral_gaussian]
    exact Real.mul_self_sqrt (div_pos Real.pi_pos ha).le
  have hx2 : 1 ≤ (N * (1 + a)) * (N * (1 + a)) := by
    have e : (N * (1 + a)) * (N * (1 + a)) = (N * N) * (1 + a) ^ 2 := by ring
    rw [e, hN2, div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg (1 + a)), sq_nonneg a]
  by_contra hlt
  have hlt' : N * (1 + a) < 1 := not_le.mp hlt
  have hpos' : 0 < N * (1 + a) := mul_pos hNpos (by linarith)
  have h3 := mul_lt_mul_of_pos_left hlt' hpos'
  linarith

/-- **THE GAUSSIAN MOMENT ON THE RECTANGLE.** -/
theorem gauss_rect_le (ν : Measure ℝ) [IsFiniteMeasure ν] (ha : 0 < a) (hb : 0 < b) (hbε : b < ε)
    (hg : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z)
    (hC : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C)
    (hreal : ∀ y : ℝ, |y| ≤ ε → g (y : ℂ) =
      ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν) :
    (∫ y : ℝ, Real.exp (-a * y ^ 2)) * (∫ p : ℝ, Real.exp (b * p - p ^ 2 / (4 * a)) ∂ν) ≤
      (∫ y : ℝ, Real.exp (-a * y ^ 2)) * C
        + 2 * (Real.exp (-a * (ε ^ 2 - b ^ 2)) * C * b)
        + 2 * (ν.real Set.univ * (∫ y : ℝ, Real.exp (-a * y ^ 2)) *
            Real.exp (-a * (ε ^ 2 - b ^ 2))) := by
  have hε : 0 < ε := lt_trans hb hbε
  have hle : -ε ≤ ε := by linarith
  have hC0 : 0 ≤ C := const_nonneg_rect hb hε hC
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ y : ℝ, Real.exp (-a * y ^ 2) := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hN, integral_gaussian]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = ν.real Set.univ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hm_def]
    exact measureReal_nonneg
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-a * (ε ^ 2 - b ^ 2)) := ⟨_, rfl⟩
  have hEpos : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  rw [← hN, ← hm_def, ← hE]
  -- Fubini, as in section 45's S1
  have hprod : Integrable (Function.uncurry fun (p y : ℝ) ↦
      gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ)))) (ν.prod volume) := by
    have c1 : Continuous fun z : ℝ × ℝ ↦ gK a b (z.2 : ℂ) :=
      (differentiable_gK a b).continuous.comp (Complex.continuous_ofReal.comp continuous_snd)
    have c2 : Continuous fun z : ℝ × ℝ ↦
        Complex.exp (-(Complex.I * (z.1 : ℂ) * (z.2 : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp continuous_snd)).neg
    have hcont : Continuous (Function.uncurry fun (p y : ℝ) ↦
        gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ)))) := c1.mul c2
    refine Integrable.mono' ((integrable_norm_gK ha b).comp_snd ν) hcont.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    show ‖gK a b (z.2 : ℂ) * Complex.exp (-(Complex.I * (z.1 : ℂ) * (z.2 : ℂ)))‖ ≤
      ‖gK a b (z.2 : ℂ)‖
    rw [norm_mul, norm_phase, mul_one]
  have hswap : ∫ p : ℝ, (∫ y : ℝ,
        gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ)))) ∂ν =
      ∫ y : ℝ, (∫ p : ℝ,
        gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν) :=
    integral_integral_swap hprod
  have hL : ∫ p : ℝ, (∫ y : ℝ,
        gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ)))) ∂ν =
      (N : ℂ) * ((∫ p : ℝ, Real.exp (b * p - p ^ 2 / (4 * a)) ∂ν : ℝ) : ℂ) := by
    have h1 : ∀ p : ℝ, ∫ y : ℝ,
        gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) =
        (N : ℂ) * ((Real.exp (b * p - p ^ 2 / (4 * a)) : ℝ) : ℂ) := fun p ↦ by
      rw [hN]
      exact integral_gK_phase ha b p
    rw [integral_congr_ae (Eventually.of_forall h1), integral_const_mul, integral_complex_ofReal]
  -- the function of the real line
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun y : ℝ ↦ ∫ p : ℝ,
      gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν := ⟨_, rfl⟩
  have hfi : Integrable f := by
    rw [hf]
    exact hprod.integral_prod_right
  have hf_eq : ∀ y : ℝ, f y = gK a b (y : ℂ) *
      ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν := fun y ↦ by
    rw [hf]
    exact integral_const_mul _ _
  have hmb : ∀ y : ℝ,
      ‖∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν‖ ≤ m := by
    intro y
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    have e : (fun p : ℝ ↦ ‖Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ)))‖) =
        fun _ ↦ (1 : ℝ) := funext fun p ↦ norm_phase p y
    rw [e, integral_const, smul_eq_mul, mul_one, hm_def]
  have hwhole : (N : ℂ) * ((∫ p : ℝ, Real.exp (b * p - p ^ 2 / (4 * a)) ∂ν : ℝ) : ℂ) =
      ∫ y : ℝ, f y := by
    rw [← hL, hswap, hf]
  have hsplit : ∫ y : ℝ, f y =
      (∫ y in Set.Ioc (-ε) ε, f y) + ∫ y in (Set.Ioc (-ε) ε)ᶜ, f y :=
    (integral_add_compl measurableSet_Ioc hfi).symm
  have hin : ∫ y in Set.Ioc (-ε) ε, f y = ∫ x : ℝ in (-ε)..ε, gh a b g (x : ℂ) := by
    rw [intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    show f y = gK a b (y : ℂ) * g (y : ℂ)
    rw [hf_eq, hreal y (abs_le.mpr ⟨hy.1.le, hy.2⟩)]
  -- the part outside the segment
  have hout : ‖∫ y in (Set.Ioc (-ε) ε)ᶜ, f y‖ ≤ 2 * (m * N * E) := by
    obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun y : ℝ ↦
        m * (E * (Real.exp (-a * (y - ε) ^ 2) + Real.exp (-a * (y + ε) ^ 2))) := ⟨_, rfl⟩
    have hH1 : Integrable fun y : ℝ ↦ Real.exp (-a * (y - ε) ^ 2) :=
      (integrable_exp_neg_mul_sq ha).comp_sub_right ε
    have hH2 : Integrable fun y : ℝ ↦ Real.exp (-a * (y + ε) ^ 2) :=
      (integrable_exp_neg_mul_sq ha).comp_add_right ε
    have hHi : Integrable H := by
      rw [hH]
      exact ((hH1.add hH2).const_mul E).const_mul m
    have hH0 : ∀ y : ℝ, 0 ≤ H y := fun y ↦ by
      rw [hH]
      exact mul_nonneg hm0 (mul_nonneg hEpos.le
        (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    have hHint : ∫ y : ℝ, H y = 2 * (m * N * E) := by
      have e1 : ∫ y : ℝ, Real.exp (-a * (y - ε) ^ 2) = N := by
        rw [hN]
        exact integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-a * y ^ 2)) ε
      have e2 : ∫ y : ℝ, Real.exp (-a * (y + ε) ^ 2) = N := by
        rw [hN]
        exact integral_add_right_eq_self (fun y : ℝ ↦ Real.exp (-a * y ^ 2)) ε
      rw [hH]
      show ∫ y : ℝ, m * (E * (Real.exp (-a * (y - ε) ^ 2) + Real.exp (-a * (y + ε) ^ 2))) =
        2 * (m * N * E)
      rw [integral_const_mul, integral_const_mul, integral_add hH1 hH2, e1, e2]
      ring
    have hpt : ∀ y ∈ (Set.Ioc (-ε) ε)ᶜ, ‖f y‖ ≤ H y := by
      intro y hy
      have hy' : ¬(-ε < y ∧ y ≤ ε) := hy
      have hexp : Real.exp (-a * (y ^ 2 - (0 - b) ^ 2)) ≤
          E * (Real.exp (-a * (y - ε) ^ 2) + Real.exp (-a * (y + ε) ^ 2)) := by
        rw [hE]
        rcases lt_or_ge ε y with h | h
        · have h1 : Real.exp (-a * (y ^ 2 - (0 - b) ^ 2)) ≤
              Real.exp (-a * (ε ^ 2 - b ^ 2)) * Real.exp (-a * (y - ε) ^ 2) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            nlinarith [mul_nonneg ha.le (mul_nonneg hε.le (sub_nonneg.mpr h.le))]
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
          linarith [Real.exp_pos (-a * (y + ε) ^ 2)]
        · have hyε : y ≤ -ε := by
            by_contra hc
            exact hy' ⟨not_le.mp hc, h⟩
          have h1 : Real.exp (-a * (y ^ 2 - (0 - b) ^ 2)) ≤
              Real.exp (-a * (ε ^ 2 - b ^ 2)) * Real.exp (-a * (y + ε) ^ 2) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            nlinarith [mul_nonneg ha.le (mul_nonneg hε.le (sub_nonneg.mpr hyε))]
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
          linarith [Real.exp_pos (-a * (y - ε) ^ 2)]
      rw [hf_eq, norm_mul, norm_gK, Complex.ofReal_re, Complex.ofReal_im, hH]
      calc Real.exp (-a * (y ^ 2 - (0 - b) ^ 2)) *
            ‖∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν‖
          ≤ (E * (Real.exp (-a * (y - ε) ^ 2) + Real.exp (-a * (y + ε) ^ 2))) * m :=
            mul_le_mul hexp (hmb y) (norm_nonneg _)
              (mul_nonneg hEpos.le (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        _ = m * (E * (Real.exp (-a * (y - ε) ^ 2) + Real.exp (-a * (y + ε) ^ 2))) := by ring
    calc ‖∫ y in (Set.Ioc (-ε) ε)ᶜ, f y‖
        ≤ ∫ y in (Set.Ioc (-ε) ε)ᶜ, ‖f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in (Set.Ioc (-ε) ε)ᶜ, H y :=
          setIntegral_mono_on hfi.norm.integrableOn hHi.integrableOn measurableSet_Ioc.compl hpt
      _ ≤ ∫ y : ℝ, H y := setIntegral_le_integral hHi (Eventually.of_forall hH0)
      _ = 2 * (m * N * E) := hHint
  -- the three edges
  have hcau := rect_cauchy (a := a) hb hε hg
  have htop := norm_top_rect_le ha hb hε hC
  rw [← hN] at htop
  have hRt := norm_vertical_rect_le ha hb hε hC (r := ε) (abs_of_pos hε)
  have hLf := norm_vertical_rect_le ha hb hε hC (r := -ε) (by rw [abs_neg, abs_of_pos hε])
  rw [← hE, sub_zero, abs_of_pos hb] at hRt hLf
  simp only [smul_eq_mul] at hcau
  have hmain : (N : ℂ) * ((∫ p : ℝ, Real.exp (b * p - p ^ 2 / (4 * a)) ∂ν : ℝ) : ℂ) =
      (∫ x : ℝ in (-ε)..ε, gh a b g ((x : ℂ) + (b : ℂ) * Complex.I))
        - Complex.I * (∫ y : ℝ in (0 : ℝ)..b, gh a b g (((ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        + Complex.I * (∫ y : ℝ in (0 : ℝ)..b,
            gh a b g (((-ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        + ∫ y in (Set.Ioc (-ε) ε)ᶜ, f y := by
    rw [hwhole, hsplit, hin]
    linear_combination hcau
  have hI0 : 0 ≤ ∫ p : ℝ, Real.exp (b * p - p ^ 2 / (4 * a)) ∂ν :=
    integral_nonneg fun p ↦ (Real.exp_pos _).le
  have hnorm : N * (∫ p : ℝ, Real.exp (b * p - p ^ 2 / (4 * a)) ∂ν) =
      ‖(N : ℂ) * ((∫ p : ℝ, Real.exp (b * p - p ^ 2 / (4 * a)) ∂ν : ℝ) : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hNpos, abs_of_nonneg hI0]
  have hI1 : ∀ w : ℂ, ‖Complex.I * w‖ = ‖w‖ := fun w ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [hnorm, hmain]
  obtain ⟨Tp, hTp⟩ : ∃ Tp : ℂ,
      Tp = ∫ x : ℝ in (-ε)..ε, gh a b g ((x : ℂ) + (b : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨Rt, hRtd⟩ : ∃ Rt : ℂ, Rt = ∫ y : ℝ in (0 : ℝ)..b,
      gh a b g (((ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨Lt, hLtd⟩ : ∃ Lt : ℂ, Lt = ∫ y : ℝ in (0 : ℝ)..b,
      gh a b g (((-ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨Ot, hOtd⟩ : ∃ Ot : ℂ, Ot = ∫ y in (Set.Ioc (-ε) ε)ᶜ, f y := ⟨_, rfl⟩
  rw [← hTp] at htop
  rw [← hRtd] at hRt
  rw [← hLtd] at hLf
  rw [← hOtd] at hout
  rw [← hTp, ← hRtd, ← hLtd, ← hOtd]
  have t1 : ‖Tp - Complex.I * Rt + Complex.I * Lt + Ot‖ ≤
      ‖Tp - Complex.I * Rt + Complex.I * Lt‖ + ‖Ot‖ := norm_add_le _ _
  have t2 : ‖Tp - Complex.I * Rt + Complex.I * Lt‖ ≤
      ‖Tp - Complex.I * Rt‖ + ‖Complex.I * Lt‖ := norm_add_le _ _
  have t3 : ‖Tp - Complex.I * Rt‖ ≤ ‖Tp‖ + ‖Complex.I * Rt‖ := norm_sub_le _ _
  have t4 := hI1 Rt
  have t5 := hI1 Lt
  linarith

end Rect

/-! ## C3'. The rectangle -/

/-- **C3': THE STRIP LEMMA ON A RECTANGLE.**  `ν` a finite measure on `ℝ`, `0 < b < ε`, `g`
differentiable at every point `x + i s` with `|x| ≤ ε`, `0 ≤ s ≤ b`, `‖g‖ ≤ C` there, and
`g(y) = ∫ e^{-ipy} dν(p)` at every real `|y| ≤ ε`.  Then `p ↦ e^{bp}` is integrable for `ν` and
`∫ e^{bp} dν ≤ C`. -/
theorem rect_exp_moment (ν : Measure ℝ) [IsFiniteMeasure ν] {b ε C : ℝ} (hb : 0 < b)
    (hbε : b < ε) (g : ℂ → ℂ)
    (hg : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z)
    (hC : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C)
    (hreal : ∀ y : ℝ, |y| ≤ ε → g (y : ℂ) =
      ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν) :
    Integrable (fun p : ℝ ↦ Real.exp (b * p)) ν ∧ ∫ p : ℝ, Real.exp (b * p) ∂ν ≤ C := by
  have hε : 0 < ε := lt_trans hb hbε
  have hC0 : 0 ≤ C := const_nonneg_rect hb hε hC
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ε ^ 2 - b ^ 2 := ⟨_, rfl⟩
  have hcpos0 : 0 < c := by
    rw [hc]
    nlinarith
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = ν.real Set.univ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hm_def]
    exact measureReal_nonneg
  have hcpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  have hr0 : ∀ p : ℝ, 0 ≤ Real.exp (b * p) := fun p ↦ (Real.exp_pos _).le
  have hrc : Continuous fun p : ℝ ↦ Real.exp (b * p) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hfe : ∀ (n : ℕ) (p : ℝ), Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2) * Real.exp (b * p) =
      Real.exp (b * p - p ^ 2 / (4 * (((n : ℝ) + 1) / 4))) := by
    intro n p
    have h4 : 4 * (((n : ℝ) + 1) / 4) = (n : ℝ) + 1 := by ring
    rw [← Real.exp_add, h4, div_eq_inv_mul]
    congr 1
    ring
  have hInt : ∀ n : ℕ, Integrable
      (fun p : ℝ ↦ Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2) * Real.exp (b * p)) ν := by
    intro n
    have hm := hcpos n
    have hcont : Continuous fun p : ℝ ↦
        Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2) * Real.exp (b * p) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul hrc
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (Real.exp (((n : ℝ) + 1) * b ^ 2 / 4)) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmm : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ hm.ne'
    have hsq : 0 ≤ ((n : ℝ) + 1)⁻¹ * (p - ((n : ℝ) + 1) * b / 2) ^ 2 :=
      mul_nonneg (inv_pos.mpr hm).le (sq_nonneg _)
    have key : ((n : ℝ) + 1)⁻¹ * (p - ((n : ℝ) + 1) * b / 2) ^ 2 =
        ((n : ℝ) + 1)⁻¹ * p ^ 2 - (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)) * (b * p)
          + (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)) * (((n : ℝ) + 1) * b ^ 2 / 4) := by ring
    rw [hmm, one_mul, one_mul] at key
    linarith [hsq, key]
  -- the error of the rectangle at the parameter `(n + 1)/4`
  have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hcpos0.ne'
  obtain ⟨err, herr⟩ : ∃ err : ℕ → ℝ, err = fun n : ℕ ↦
      (2 * C * b + 2 * m) * Real.exp (-((((n : ℝ) + 1) / 4) * c))
        + (2 * C * b * c⁻¹) * (((((n : ℝ) + 1) / 4) * c) ^ 1 *
            Real.exp (-((((n : ℝ) + 1) / 4) * c))) := ⟨_, rfl⟩
  have hle : ∀ n : ℕ,
      ∫ p : ℝ, Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2) * Real.exp (b * p) ∂ν ≤ C + err n := by
    intro n
    obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = ((n : ℝ) + 1) / 4 := ⟨_, rfl⟩
    have hpos : (0 : ℝ) < a := by
      rw [ha_def]
      exact div_pos (hcpos n) (by norm_num)
    rw [integral_congr_ae (Eventually.of_forall (hfe n)), ← ha_def]
    have h := gauss_rect_le ν hpos hb hbε hg hC hreal
    have h1 := one_le_gauss_mul hpos
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ y : ℝ, Real.exp (-a * y ^ 2) := ⟨_, rfl⟩
    rw [← hN, ← hm_def, ← hc] at h
    rw [← hN] at h1
    have hNpos : 0 < N := by
      rw [hN, integral_gaussian]
      exact Real.sqrt_pos.mpr (div_pos Real.pi_pos hpos)
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-a * c) := ⟨_, rfl⟩
    have hEpos : 0 < E := by
      rw [hE]
      exact Real.exp_pos _
    rw [← hE] at h
    have hECb : 0 ≤ E * C * b := mul_nonneg (mul_nonneg hEpos.le hC0) hb.le
    have h2 : E * C * b ≤ E * C * b * (N * (1 + a)) := le_mul_of_one_le_right hECb h1
    have herr_n : err n = (2 * C * b * (1 + a) + 2 * m) * E := by
      rw [herr]
      show (2 * C * b + 2 * m) * Real.exp (-((((n : ℝ) + 1) / 4) * c))
        + (2 * C * b * c⁻¹) * (((((n : ℝ) + 1) / 4) * c) ^ 1 *
            Real.exp (-((((n : ℝ) + 1) / 4) * c))) = (2 * C * b * (1 + a) + 2 * m) * E
      rw [← ha_def, hE, neg_mul, pow_one]
      linear_combination (2 * C * b * a * Real.exp (-(a * c))) * hcc
    rw [herr_n]
    refine le_of_mul_le_mul_left (h.trans ?_) hNpos
    nlinarith [h2]
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have hx : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / 4) * c) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
        (by norm_num : (0 : ℝ) < 4)).atTop_mul_const hcpos0
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hx
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
    have h3 := (h1.const_mul (2 * C * b + 2 * m)).add (h2.const_mul (2 * C * b * c⁻¹))
    rw [mul_zero, mul_zero, add_zero] at h3
    rw [herr]
    exact h3
  have hmono : ∀ p : ℝ, Monotone fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2) * Real.exp (b * p)) := by
    intro p m' n hmn
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hr0 p))
    refine Real.exp_le_exp.mpr ?_
    have hle' : (m' : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m' : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m' : ℝ) + 1)⁻¹ := inv_anti₀ (hcpos m') hle'
    exact mul_le_mul_of_nonneg_right (neg_le_neg hinv) (sq_nonneg _)
  have hcn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend : ∀ p : ℝ, Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2) * Real.exp (b * p))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (b * p)))) := by
    intro p
    have hz : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹ * p ^ 2) atTop (𝓝 0) := by
      have h' := ((tendsto_inv_atTop_zero.comp hcn).neg).mul_const (p ^ 2)
      rw [neg_zero, zero_mul] at h'
      exact h'
    have he : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2)) atTop (𝓝 1) := by
      have h' := (Real.continuous_exp.tendsto 0).comp hz
      rw [Real.exp_zero] at h'
      exact h'
    have hm := he.mul_const (Real.exp (b * p))
    rw [one_mul] at hm
    exact (ENNReal.continuous_ofReal.tendsto _).comp hm
  have hL := lintegral_tendsto_of_tendsto_of_monotone (μ := ν)
    (f := fun (n : ℕ) (p : ℝ) ↦
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2) * Real.exp (b * p)))
    (F := fun p : ℝ ↦ ENNReal.ofReal (Real.exp (b * p)))
    (fun n ↦ (hInt n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall hmono) (Eventually.of_forall htend)
  have hbd : ∀ n : ℕ, ∫⁻ p : ℝ,
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2) * Real.exp (b * p)) ∂ν ≤
      ENNReal.ofReal (C + err n) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt n) (Eventually.of_forall fun p ↦
      mul_nonneg (Real.exp_pos _).le (hr0 p))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hE_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C + err n)) atTop
      (𝓝 (ENNReal.ofReal C)) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ C) atTop (𝓝 C)).add herr_lim
    rw [add_zero] at h
    exact (ENNReal.continuous_ofReal.tendsto C).comp h
  have hlim : ∫⁻ p : ℝ, ENNReal.ofReal (Real.exp (b * p)) ∂ν ≤ ENNReal.ofReal C :=
    le_of_tendsto_of_tendsto' hL hE_lim hbd
  have hfi : HasFiniteIntegral (fun p : ℝ ↦ Real.exp (b * p)) ν := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hr0)]
    exact lt_of_le_of_lt hlim ENNReal.ofReal_lt_top
  refine ⟨⟨hrc.aestronglyMeasurable, hfi⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hr0) hrc.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC0 hlim

/-- **C3', FOR A REAL MEASURABLE FUNCTION ON A FINITE MEASURE SPACE.** -/
theorem rect_exp_moment_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {b ε C : ℝ} (hb : 0 < b) (hbε : b < ε) (g : ℂ → ℂ)
    (hg : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z)
    (hC : ∀ z : ℂ, |z.re| ≤ ε → 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C)
    (hreal : ∀ y : ℝ, |y| ≤ ε → g (y : ℂ) =
      ∫ ω : Ω, Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * (y : ℂ))) ∂μ) :
    Integrable (fun ω : Ω ↦ Real.exp (b * X ω)) μ ∧ ∫ ω : Ω, Real.exp (b * X ω) ∂μ ≤ C := by
  have hfin : IsFiniteMeasure (μ.map X) := Measure.isFiniteMeasure_map μ X
  have hreal' : ∀ y : ℝ, |y| ≤ ε → g (y : ℂ) =
      ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂(μ.map X) := by
    intro y hy
    have hc : Continuous fun p : ℝ ↦ Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg
    have hmap : ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂(μ.map X) =
        ∫ ω : Ω, Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * (y : ℂ))) ∂μ :=
      integral_map hX.aemeasurable hc.aestronglyMeasurable
    rw [hmap]
    exact hreal y hy
  obtain ⟨hi, hle⟩ := rect_exp_moment (μ.map X) hb hbε g hg hC hreal'
  have hrc : Continuous fun p : ℝ ↦ Real.exp (b * p) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hmap2 : ∫ p : ℝ, Real.exp (b * p) ∂(μ.map X) = ∫ ω : Ω, Real.exp (b * X ω) ∂μ :=
    integral_map hX.aemeasurable hrc.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · exact (integrable_map_measure hrc.aestronglyMeasurable hX.aemeasurable).mp hi
  · rw [← hmap2]
    exact hle

end

end Aperanton.StripMoment

#print axioms Aperanton.StripMoment.rect_cauchy
#print axioms Aperanton.StripMoment.gauss_rect_le
#print axioms Aperanton.StripMoment.rect_exp_moment
#print axioms Aperanton.StripMoment.rect_exp_moment_map
