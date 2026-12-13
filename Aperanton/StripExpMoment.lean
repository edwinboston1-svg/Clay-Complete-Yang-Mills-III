/-
  Aperanton/StripExpMoment.lean -- A CHARACTERISTIC FUNCTION WITH A BOUNDED DIFFERENTIABLE
  EXTENSION TO A STRIP HAS AN EXPONENTIAL MOMENT, BOUNDED BY THE BOUND OF THE EXTENSION.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 45
  (staked alone, `12a2c435a0`, before any line of this file), row S1.  No datum, no family and no
  field theory in this file.

  What is proved.
   S1  `strip_exp_moment`: `ν` a finite measure on `ℝ`, `b > 0`, `g : ℂ → ℂ` differentiable at
       every point of the closed strip `0 ≤ Im z ≤ b`, `‖g z‖ ≤ C` there, and
       `g(y) = ∫ e^{-ipy} dν(p)` at every real `y`.  Then `p ↦ e^{bp}` is integrable for `ν` and
       `∫ e^{bp} dν ≤ C`.
       `strip_exp_moment_map`: the same for a real measurable function on any finite measure
       space, in place of the coordinate on `ℝ`.
   Its steps: `integral_gK_phase` (the transform of the Gaussian kernel `e^{-a(y - ib)²}`),
   `contour_shift` (Cauchy's theorem on the rectangles of corners `-R`, `R + ib`),
   `gauss_moment_le` (`∫ e^{bp - p²/(4a)} dν ≤ C` for every `a > 0`), then monotone convergence.
   A known answer, not a row of the stake: `strip_exp_moment_dirac`, the unit mass at `p₀ ≥ 0`
   has the hypotheses with `C = e^{b p₀}` and the bound is attained.

  Classical (the extension of a characteristic function to a strip; Lukacs).  Neither a moment of
  `ν` nor an equality on the strip is used.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.BochnerUnitaryGroup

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

/-! ## The Gaussian kernel of the strip -/

/-- The kernel `e^{-a (z - i b)²}`. -/
def gK (a b : ℝ) (z : ℂ) : ℂ := Complex.exp (-(a : ℂ) * (z - (b : ℂ) * Complex.I) ^ 2)

lemma strip_re (b : ℝ) (z : ℂ) : (z - (b : ℂ) * Complex.I).re = z.re := by
  rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

lemma strip_im (b : ℝ) (z : ℂ) : (z - (b : ℂ) * Complex.I).im = z.im - b := by
  rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

lemma sq_re (w : ℂ) : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
  rw [pow_two, Complex.mul_re]
  ring

lemma norm_gK (a b : ℝ) (z : ℂ) :
    ‖gK a b z‖ = Real.exp (-a * (z.re ^ 2 - (z.im - b) ^ 2)) := by
  unfold gK
  rw [Complex.norm_exp, ← Complex.ofReal_neg, Complex.re_ofReal_mul, sq_re, strip_re, strip_im]

lemma differentiable_gK (a b : ℝ) : Differentiable ℂ (gK a b) := by
  show Differentiable ℂ fun z : ℂ ↦ Complex.exp (-(a : ℂ) * (z - (b : ℂ) * Complex.I) ^ 2)
  exact ((differentiable_const _).mul
    ((differentiable_id.sub (differentiable_const _)).pow 2)).cexp

/-- The product of the kernel and the function of the strip. -/
def gh (a b : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := gK a b z * g z

lemma norm_phase (p y : ℝ) : ‖Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ)))‖ = 1 := by
  have e : -(Complex.I * (p : ℂ) * (y : ℂ)) = ((-(p * y) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e]
  exact Complex.norm_exp_ofReal_mul_I _

/-- On the real line the kernel times a phase is the exponential of a quadratic polynomial. -/
lemma gK_mul_phase (a b p y : ℝ) :
    gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) =
      Complex.exp (-(a : ℂ) * (y : ℂ) ^ 2
        + Complex.I * (2 * (a : ℂ) * (b : ℂ) - (p : ℂ)) * (y : ℂ) + (a : ℂ) * (b : ℂ) ^ 2) := by
  unfold gK
  rw [← Complex.exp_add]
  congr 1
  linear_combination (-(a : ℂ) * (b : ℂ) ^ 2) * Complex.I_sq

lemma gauss_exponent {a : ℝ} (ha : 0 < a) (b p : ℝ) :
    (a : ℂ) * (b : ℂ) ^ 2
        - (Complex.I * (2 * (a : ℂ) * (b : ℂ) - (p : ℂ))) ^ 2 / (4 * -(a : ℂ)) =
      ((b * p - p ^ 2 / (4 * a) : ℝ) : ℂ) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hI : (Complex.I * (2 * (a : ℂ) * (b : ℂ) - (p : ℂ))) ^ 2 =
      -(2 * (a : ℂ) * (b : ℂ) - (p : ℂ)) ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hI]
  push_cast
  field_simp
  ring

/-- **THE TRANSFORM OF THE KERNEL**: `∫ e^{-a(y - ib)²} e^{-ipy} dy = (∫ e^{-ay²} dy)·e^{bp - p²/(4a)}`. -/
lemma integral_gK_phase {a : ℝ} (ha : 0 < a) (b p : ℝ) :
    ∫ y : ℝ, gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) =
      ((∫ y : ℝ, Real.exp (-a * y ^ 2) : ℝ) : ℂ) *
        ((Real.exp (b * p - p ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  have hB : (-(a : ℂ)).re < 0 := by
    rw [Complex.neg_re, Complex.ofReal_re]
    linarith
  have hq := integral_cexp_quadratic hB (Complex.I * (2 * (a : ℂ) * (b : ℂ) - (p : ℂ)))
    ((a : ℂ) * (b : ℂ) ^ 2)
  have hgC := integral_gaussian_complex (b := (a : ℂ)) (by
    rw [Complex.ofReal_re]
    exact ha)
  have hN : ∫ y : ℝ, Complex.exp (-(a : ℂ) * (y : ℂ) ^ 2) =
      ((∫ y : ℝ, Real.exp (-a * y ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    show Complex.exp (-(a : ℂ) * (y : ℂ) ^ 2) = ((Real.exp (-a * y ^ 2) : ℝ) : ℂ)
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [gauss_exponent ha b p, neg_neg, ← hgC, hN] at hq
  rw [Complex.ofReal_exp, ← hq]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ gK_mul_phase a b p y)

lemma integrable_norm_gK {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable fun y : ℝ ↦ ‖gK a b (y : ℂ)‖ := by
  have e : (fun y : ℝ ↦ ‖gK a b (y : ℂ)‖) =
      fun y ↦ Real.exp (a * b ^ 2) * Real.exp (-a * y ^ 2) := by
    funext y
    rw [norm_gK, Complex.ofReal_re, Complex.ofReal_im, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  exact (integrable_exp_neg_mul_sq ha).const_mul _

/-! ## The lines of the strip -/

lemma line_re (x s : ℝ) : ((x : ℂ) + (s : ℂ) * Complex.I).re = x := by simp

lemma line_im (x s : ℝ) : ((x : ℂ) + (s : ℂ) * Complex.I).im = s := by simp

section Strip

variable {a b C : ℝ} {g : ℂ → ℂ}

lemma continuous_line (hg : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z) {s : ℝ}
    (hs0 : 0 ≤ s) (hsb : s ≤ b) :
    Continuous fun x : ℝ ↦ gh a b g ((x : ℂ) + (s : ℂ) * Complex.I) := by
  have cl : Continuous fun x : ℝ ↦ (x : ℂ) + (s : ℂ) * Complex.I :=
    Complex.continuous_ofReal.add continuous_const
  have c1 : Continuous fun x : ℝ ↦ gK a b ((x : ℂ) + (s : ℂ) * Complex.I) :=
    (differentiable_gK a b).continuous.comp cl
  have c2 : Continuous fun x : ℝ ↦ g ((x : ℂ) + (s : ℂ) * Complex.I) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hd := hg ((x : ℂ) + (s : ℂ) * Complex.I) (by rw [line_im]; exact hs0)
      (by rw [line_im]; exact hsb)
    exact ContinuousAt.comp (f := fun x : ℝ ↦ (x : ℂ) + (s : ℂ) * Complex.I) hd.continuousAt
      cl.continuousAt
  exact c1.mul c2

lemma norm_gh_line_le (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C) {s : ℝ} (hs0 : 0 ≤ s)
    (hsb : s ≤ b) (x : ℝ) :
    ‖gh a b g ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ Real.exp (-a * (x ^ 2 - (s - b) ^ 2)) * C := by
  unfold gh
  rw [norm_mul, norm_gK, line_re, line_im]
  exact mul_le_mul_of_nonneg_left
    (hC _ (by rw [line_im]; exact hs0) (by rw [line_im]; exact hsb)) (Real.exp_pos _).le

lemma integrable_line (ha : 0 < a)
    (hg : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z)
    (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C) {s : ℝ} (hs0 : 0 ≤ s) (hsb : s ≤ b) :
    Integrable fun x : ℝ ↦ gh a b g ((x : ℂ) + (s : ℂ) * Complex.I) := by
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq ha).const_mul (Real.exp (a * (s - b) ^ 2) * C))
    (continuous_line hg hs0 hsb).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  refine (norm_gh_line_le hC hs0 hsb x).trans (le_of_eq ?_)
  have e : Real.exp (-a * (x ^ 2 - (s - b) ^ 2)) =
      Real.exp (a * (s - b) ^ 2) * Real.exp (-a * x ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  ring

lemma const_nonneg (hb : 0 < b) (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C) : 0 ≤ C :=
  (norm_nonneg (g 0)).trans (hC 0 (by rw [Complex.zero_im]) (by rw [Complex.zero_im]; exact hb.le))

/-- The vertical sides of the rectangle. -/
lemma norm_vertical_le (ha : 0 < a) (hb : 0 < b)
    (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C) (r : ℝ) :
    ‖∫ y : ℝ in (0 : ℝ)..b, gh a b g ((r : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (-a * (r ^ 2 - b ^ 2)) * C * |b - 0| := by
  have hC0 : 0 ≤ C := const_nonneg hb hC
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
  rw [Set.uIoc_of_le hb.le] at hy
  refine (norm_gh_line_le hC hy.1.le hy.2 r).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hC0
  have h1 : (y - b) ^ 2 ≤ b ^ 2 := by
    nlinarith [mul_nonneg hy.1.le (sub_nonneg.mpr hy.2), mul_nonneg hy.1.le hb.le]
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h1)]

lemma tendsto_exp_sq (ha : 0 < a) (b : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-a * ((n : ℝ) ^ 2 - b ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 + -b ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ ↦ -a * ((n : ℝ) ^ 2 + -b ^ 2)) atTop atBot :=
    h1.const_mul_atTop_of_neg (neg_neg_of_pos ha)
  have h3 := Real.tendsto_exp_atBot.comp h2
  refine h3.congr fun n ↦ ?_
  show Real.exp (-a * ((n : ℝ) ^ 2 + -b ^ 2)) = Real.exp (-a * ((n : ℝ) ^ 2 - b ^ 2))
  rw [sub_eq_add_neg]

/-- **THE LINE OF INTEGRATION MOVES FROM `Im z = 0` TO `Im z = b`.** -/
theorem contour_shift (ha : 0 < a) (hb : 0 < b)
    (hg : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z)
    (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C) :
    ∫ x : ℝ, gh a b g (x : ℂ) = ∫ x : ℝ, gh a b g ((x : ℂ) + (b : ℂ) * Complex.I) := by
  have hdiff : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ (gh a b g) z := by
    intro z h0 h1
    show DifferentiableAt ℂ (fun w : ℂ ↦ gK a b w * g w) z
    exact ((differentiable_gK a b) z).mul (hg z h0 h1)
  have key : ∀ n : ℕ,
      (∫ x : ℝ in (-(n : ℝ))..(n : ℝ), gh a b g (x : ℂ))
        - (∫ x : ℝ in (-(n : ℝ))..(n : ℝ), gh a b g ((x : ℂ) + (b : ℂ) * Complex.I))
        + Complex.I • (∫ y : ℝ in (0 : ℝ)..b, gh a b g (((n : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        - Complex.I • (∫ y : ℝ in (0 : ℝ)..b,
            gh a b g (((-(n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro n
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (gh a b g)
      ((-(n : ℝ) : ℝ) : ℂ) (⟨(n : ℝ), b⟩ : ℂ) (by
        intro z hz
        have hz2 : z.im ∈ Set.uIcc (0 : ℝ) b := (Complex.mem_reProdIm.mp hz).2
        rw [Set.uIcc_of_le hb.le] at hz2
        exact (hdiff z hz2.1 hz2.2).differentiableWithinAt)
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul, add_zero]
      at hrect
    exact hrect
  have hi0 : Integrable fun x : ℝ ↦ gh a b g (x : ℂ) := by
    have h := integrable_line (a := a) (b := b) (g := g) (C := C) ha hg hC (s := 0) le_rfl hb.le
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    show gh a b g ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = gh a b g (x : ℂ)
    rw [Complex.ofReal_zero, zero_mul, add_zero]
  have hib : Integrable fun x : ℝ ↦ gh a b g ((x : ℂ) + (b : ℂ) * Complex.I) :=
    integrable_line ha hg hC hb.le le_rfl
  have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have t0 := intervalIntegral_tendsto_integral hi0 hneg tendsto_natCast_atTop_atTop
  have tb := intervalIntegral_tendsto_integral hib hneg tendsto_natCast_atTop_atTop
  have hbd : Tendsto (fun n : ℕ ↦ Real.exp (-a * ((n : ℝ) ^ 2 - b ^ 2)) * C * |b - 0|) atTop
      (𝓝 0) := by
    have h := ((tendsto_exp_sq ha b).mul_const C).mul_const |b - 0|
    rw [zero_mul, zero_mul] at h
    exact h
  have tp : Tendsto (fun n : ℕ ↦ ∫ y : ℝ in (0 : ℝ)..b,
      gh a b g (((n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ norm_vertical_le ha hb hC (n : ℝ)) hbd
  have tm : Tendsto (fun n : ℕ ↦ ∫ y : ℝ in (0 : ℝ)..b,
      gh a b g (((-(n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hbd
    have h := norm_vertical_le ha hb hC (-(n : ℝ))
    rw [neg_sq] at h
    exact h
  have hlim := ((t0.sub tb).add (tp.const_smul Complex.I)).sub (tm.const_smul Complex.I)
  have hconst : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop
      (𝓝 ((∫ x : ℝ, gh a b g (x : ℂ)) - (∫ x : ℝ, gh a b g ((x : ℂ) + (b : ℂ) * Complex.I))
        + Complex.I • (0 : ℂ) - Complex.I • (0 : ℂ))) :=
    hlim.congr fun n ↦ key n
  have e := tendsto_nhds_unique hconst tendsto_const_nhds
  rw [smul_zero, add_zero, sub_zero] at e
  exact sub_eq_zero.mp e

/-- **THE GAUSSIAN MOMENT**: `∫ e^{bp - p²/(4a)} dν ≤ C` for every `a > 0`. -/
theorem gauss_moment_le (ν : Measure ℝ) [IsFiniteMeasure ν] (ha : 0 < a) (hb : 0 < b)
    (hg : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z)
    (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C)
    (hreal : ∀ y : ℝ, g (y : ℂ) =
      ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν) :
    ∫ p : ℝ, Real.exp (b * p - p ^ 2 / (4 * a)) ∂ν ≤ C := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ y : ℝ, Real.exp (-a * y ^ 2) := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hN, integral_gaussian]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)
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
  have hR : ∫ y : ℝ, (∫ p : ℝ,
        gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν) =
      ∫ y : ℝ, gh a b g (y : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    show ∫ p : ℝ, gK a b (y : ℂ) * Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν =
      gK a b (y : ℂ) * g (y : ℂ)
    rw [integral_const_mul, hreal y]
  have heq : (N : ℂ) * ((∫ p : ℝ, Real.exp (b * p - p ^ 2 / (4 * a)) ∂ν : ℝ) : ℂ) =
      ∫ x : ℝ, gh a b g ((x : ℂ) + (b : ℂ) * Complex.I) := by
    rw [← hL, hswap, hR, contour_shift ha hb hg hC]
  have hbound : ‖∫ x : ℝ, gh a b g ((x : ℂ) + (b : ℂ) * Complex.I)‖ ≤ N * C := by
    calc ‖∫ x : ℝ, gh a b g ((x : ℂ) + (b : ℂ) * Complex.I)‖
        ≤ ∫ x : ℝ, ‖gh a b g ((x : ℂ) + (b : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, Real.exp (-a * x ^ 2) * C := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ norm_nonneg _)
            ((integrable_exp_neg_mul_sq ha).mul_const C) (Eventually.of_forall fun x ↦ ?_)
          have h := norm_gh_line_le (a := a) hC hb.le le_rfl x
          rw [sub_self, zero_pow two_ne_zero, sub_zero] at h
          exact h
      _ = N * C := by rw [integral_mul_const, hN]
  have hI0 : 0 ≤ ∫ p : ℝ, Real.exp (b * p - p ^ 2 / (4 * a)) ∂ν :=
    integral_nonneg fun p ↦ (Real.exp_pos _).le
  rw [← heq, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hNpos, abs_of_nonneg hI0] at hbound
  exact le_of_mul_le_mul_left hbound hNpos

end Strip

/-! ## S1. The strip -/

/-- **S1: THE STRIP.**  `ν` a finite measure on `ℝ`, `b > 0`, `g : ℂ → ℂ` differentiable at every
point of the closed strip `0 ≤ Im z ≤ b`, `‖g z‖ ≤ C` there, and `g(y) = ∫ e^{-ipy} dν(p)` at every
real `y`.  Then `p ↦ e^{bp}` is integrable for `ν` and `∫ e^{bp} dν ≤ C`. -/
theorem strip_exp_moment (ν : Measure ℝ) [IsFiniteMeasure ν] {b C : ℝ} (hb : 0 < b) (g : ℂ → ℂ)
    (hg : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z)
    (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C)
    (hreal : ∀ y : ℝ, g (y : ℂ) =
      ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν) :
    Integrable (fun p : ℝ ↦ Real.exp (b * p)) ν ∧ ∫ p : ℝ, Real.exp (b * p) ∂ν ≤ C := by
  have hC0 : 0 ≤ C := const_nonneg hb hC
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
  have hle : ∀ n : ℕ,
      ∫ p : ℝ, Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2) * Real.exp (b * p) ∂ν ≤ C := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) / 4 := div_pos (hcpos n) (by norm_num)
    rw [integral_congr_ae (Eventually.of_forall (hfe n))]
    exact gauss_moment_le ν hpos hb hg hC hreal
  have hcn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmono : ∀ p : ℝ, Monotone fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)⁻¹ * p ^ 2) * Real.exp (b * p)) := by
    intro p m n hmn
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hr0 p))
    refine Real.exp_le_exp.mpr ?_
    have hle' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ (hcpos m) hle'
    exact mul_le_mul_of_nonneg_right (neg_le_neg hinv) (sq_nonneg _)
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
      ENNReal.ofReal C := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt n) (Eventually.of_forall fun p ↦
      mul_nonneg (Real.exp_pos _).le (hr0 p))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hlim : ∫⁻ p : ℝ, ENNReal.ofReal (Real.exp (b * p)) ∂ν ≤ ENNReal.ofReal C :=
    le_of_tendsto' hL hbd
  have hfi : HasFiniteIntegral (fun p : ℝ ↦ Real.exp (b * p)) ν := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hr0)]
    exact lt_of_le_of_lt hlim ENNReal.ofReal_lt_top
  refine ⟨⟨hrc.aestronglyMeasurable, hfi⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hr0) hrc.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC0 hlim

/-- **S1, FOR A REAL MEASURABLE FUNCTION ON A FINITE MEASURE SPACE.** -/
theorem strip_exp_moment_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {b C : ℝ} (hb : 0 < b) (g : ℂ → ℂ)
    (hg : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z)
    (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C)
    (hreal : ∀ y : ℝ, g (y : ℂ) =
      ∫ ω : Ω, Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * (y : ℂ))) ∂μ) :
    Integrable (fun ω : Ω ↦ Real.exp (b * X ω)) μ ∧ ∫ ω : Ω, Real.exp (b * X ω) ∂μ ≤ C := by
  have hfin : IsFiniteMeasure (μ.map X) := Measure.isFiniteMeasure_map μ X
  have hreal' : ∀ y : ℝ, g (y : ℂ) =
      ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂(μ.map X) := by
    intro y
    have hc : Continuous fun p : ℝ ↦ Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg
    have hmap : ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂(μ.map X) =
        ∫ ω : Ω, Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * (y : ℂ))) ∂μ :=
      integral_map hX.aemeasurable hc.aestronglyMeasurable
    rw [hmap]
    exact hreal y
  obtain ⟨hi, hle⟩ := strip_exp_moment (μ.map X) hb g hg hC hreal'
  have hrc : Continuous fun p : ℝ ↦ Real.exp (b * p) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hmap2 : ∫ p : ℝ, Real.exp (b * p) ∂(μ.map X) = ∫ ω : Ω, Real.exp (b * X ω) ∂μ :=
    integral_map hX.aemeasurable hrc.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · exact (integrable_map_measure hrc.aestronglyMeasurable hX.aemeasurable).mp hi
  · rw [← hmap2]
    exact hle

/-! ## A known answer: the bound is attained -/

/-- **THE BOUND OF S1 IS ATTAINED** (a known answer, not a row of the stake): for the unit mass at
`p₀ ≥ 0` the function `g z = e^{-i p₀ z}` has the three hypotheses of S1 with `C = e^{b p₀}`, and
`∫ e^{bp} dν = e^{b p₀}`.  So no constant below `C` can stand in the conclusion. -/
theorem strip_exp_moment_dirac {b p₀ : ℝ} (hb : 0 < b) (hp : 0 ≤ p₀) :
    (∀ z : ℂ, 0 ≤ z.im → z.im ≤ b →
      DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (-(Complex.I * (p₀ : ℂ) * w))) z) ∧
    (∀ z : ℂ, 0 ≤ z.im → z.im ≤ b →
      ‖Complex.exp (-(Complex.I * (p₀ : ℂ) * z))‖ ≤ Real.exp (b * p₀)) ∧
    (∀ y : ℝ, Complex.exp (-(Complex.I * (p₀ : ℂ) * (y : ℂ))) =
      ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂(Measure.dirac p₀)) ∧
    ∫ p : ℝ, Real.exp (b * p) ∂(Measure.dirac p₀) = Real.exp (b * p₀) := by
  refine ⟨fun z _ _ ↦ ?_, fun z h0 h1 ↦ ?_, fun y ↦ ?_, ?_⟩
  · exact (((differentiable_const _).mul differentiable_id).neg.cexp) z
  · have hre : (-(Complex.I * (p₀ : ℂ) * z)).re = p₀ * z.im := by
      rw [Complex.neg_re, Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.norm_exp, hre]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_nonneg hp (sub_nonneg.mpr h1)]
  · rw [integral_dirac]
  · rw [integral_dirac]

end

end Aperanton.StripMoment

#print axioms Aperanton.StripMoment.integral_gK_phase
#print axioms Aperanton.StripMoment.contour_shift
#print axioms Aperanton.StripMoment.gauss_moment_le
#print axioms Aperanton.StripMoment.strip_exp_moment
#print axioms Aperanton.StripMoment.strip_exp_moment_map
#print axioms Aperanton.StripMoment.strip_exp_moment_dirac
