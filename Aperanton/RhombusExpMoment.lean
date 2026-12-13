/-
  Aperanton/RhombusExpMoment.lean -- THE RHOMBUS: A CHARACTERISTIC FUNCTION WITH A BOUNDED
  DIFFERENTIABLE EXTENSION TO A RHOMBUS AROUND A SEGMENT OF THE IMAGINARY AXIS HAS EVERY EXPONENTIAL
  MOMENT OF THE SEGMENT, AND THE MOMENT IS THE VALUE OF THE EXTENSION.  NO DATUM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 55
  (staked alone, `f801a968ee`, before any line of this file), row D5.  No datum, no family and no
  field theory in this file.

  `rhombus τ T = {y : |Im y| < τ, |Re y| < (τ - |Im y|) T}` (`ConjugateSlotPolar`).
  `trF μ X y = ∫ e^{-i y X} dμ`.  `TwoSided μ X s`: `e^{sX}` and `e^{-sX}` are both integrable.

  What is proved, for a finite measure `μ`, a real measurable `X`, `τ, T > 0`, `g` differentiable
  at every point of `rhombus τ T` and bounded there, with `g u = ∫ e^{-i u X} dμ` at every real `u`
  of the rhombus.
   `analyticOnNhd_trF`: with `TwoSided μ X s₁`, the transform is analytic on `|Im y| < s₁`.
   `eqOn_box`: on an open box `|Re y| < a`, `|Im y| < h ≤ s₁` on which `g` is differentiable and
       equal to the transform at the real points, `g` is the transform.
   `rhombus_step`, `rhombus_step_two`: from a height `s'` that is `0` or strictly below a two-sided
       height, the moments at `s' + κ (τ - s')` on both sides, `κ = min(1/2, T/4)` (row C3' on a
       rectangle inside the rhombus, for the measure `e^{s'X} μ`).
   `rhombus_twoSided`: `TwoSided μ X (τ (1 - (1 - κ/2)ⁿ))` for every `n`.
   D5  `rhombus_exp_moment`: for every real `|s| < τ`, `e^{sX}` is integrable and
       `∫ e^{sX} dμ = g (i s)`.

  Classical (a characteristic function analytic along a segment of the imaginary axis; Lukacs).
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.RectExpMoment
import Aperanton.ConjugateSlotPolar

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

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace Aperanton.StripMoment

open Aperanton.PolarPoint

noncomputable section

section Rhombus

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- The transform of `μ` along `X`: `y ↦ ∫ e^{-i y X} dμ`. -/
def trF (μ : Measure Ω) (X : Ω → ℝ) (y : ℂ) : ℂ :=
  ∫ ω, Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * y)) ∂μ

lemma trF_eq_complexMGF (μ : Measure Ω) (X : Ω → ℝ) (y : ℂ) :
    trF μ X y = complexMGF X μ (-(Complex.I * y)) := by
  unfold trF complexMGF
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  show Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * y)) =
    Complex.exp (-(Complex.I * y) * ((X ω : ℝ) : ℂ))
  congr 1
  ring

lemma trF_neg (μ : Measure Ω) (X : Ω → ℝ) (y : ℂ) :
    trF μ (fun ω ↦ -X ω) y = trF μ X (-y) := by
  unfold trF
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  show Complex.exp (-(Complex.I * ((-X ω : ℝ) : ℂ) * y)) =
    Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * -y))
  congr 1
  push_cast
  ring

/-- Both `e^{sX}` and `e^{-sX}` are integrable. -/
def TwoSided (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) : Prop :=
  Integrable (fun ω ↦ Real.exp (s * X ω)) μ ∧ Integrable (fun ω ↦ Real.exp (-s * X ω)) μ

lemma twoSided_neg {s : ℝ} (h : TwoSided μ X s) : TwoSided μ (fun ω ↦ -X ω) s := by
  refine ⟨h.2.congr (Eventually.of_forall fun ω ↦ ?_), h.1.congr (Eventually.of_forall fun ω ↦ ?_)⟩
  · show Real.exp (-s * X ω) = Real.exp (s * -X ω)
    congr 1
    ring
  · show Real.exp (s * X ω) = Real.exp (-s * -X ω)
    congr 1
    ring

lemma twoSided_mono {s t : ℝ} (h : TwoSided μ X s) (ht0 : 0 ≤ t) (hts : t ≤ s) :
    TwoSided μ X t :=
  ⟨integrable_exp_mul_of_le_of_le h.2 h.1 (by linarith) hts,
    integrable_exp_mul_of_le_of_le h.2 h.1 (by linarith) (by linarith)⟩

lemma twoSided_zero [IsFiniteMeasure μ] : TwoSided μ X 0 := by
  refine ⟨?_, ?_⟩
  · simp only [zero_mul, Real.exp_zero]
    exact integrable_const 1
  · simp only [neg_zero, zero_mul, Real.exp_zero]
    exact integrable_const 1

lemma mem_interior_integrableExpSet {s₁ t : ℝ} (hQ : TwoSided μ X s₁) (ht : |t| < s₁) :
    t ∈ interior (integrableExpSet X μ) := by
  have hsub : Set.Ioo (-s₁) s₁ ⊆ integrableExpSet X μ := fun u hu ↦
    integrable_exp_mul_of_le_of_le hQ.2 hQ.1 hu.1.le hu.2.le
  exact interior_maximal hsub isOpen_Ioo (abs_lt.mp ht)

/-- With the moments on both sides at `s₁`, the transform is analytic on `|Im y| < s₁`. -/
lemma analyticOnNhd_trF {s₁ : ℝ} (hQ : TwoSided μ X s₁) :
    AnalyticOnNhd ℂ (trF μ X) {y : ℂ | |y.im| < s₁} := by
  have hopen : IsOpen {y : ℂ | |y.im| < s₁} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have heq : trF μ X = complexMGF X μ ∘ fun y : ℂ ↦ -(Complex.I * y) :=
    funext fun y ↦ trF_eq_complexMGF μ X y
  refine DifferentiableOn.analyticOnNhd (fun y hy ↦ ?_) hopen
  have hre : (-(Complex.I * y)).re = y.im := by
    rw [Complex.neg_re, Complex.I_mul_re, neg_neg]
  have hmem : (-(Complex.I * y)).re ∈ interior (integrableExpSet X μ) := by
    rw [hre]
    exact mem_interior_integrableExpSet hQ hy
  have hd : DifferentiableAt ℂ (complexMGF X μ) (-(Complex.I * y)) :=
    (hasDerivAt_complexMGF hmem).differentiableAt
  have hlin : DifferentiableAt ℂ (fun y : ℂ ↦ -(Complex.I * y)) y :=
    ((differentiableAt_const _).mul differentiableAt_id).neg
  have hcomp : DifferentiableAt ℂ (complexMGF X μ ∘ fun y : ℂ ↦ -(Complex.I * y)) y :=
    DifferentiableAt.comp y hd hlin
  rw [heq]
  exact hcomp.differentiableWithinAt

/-! ## The identity on a box -/

/-- The open box `|Re y| < a`, `|Im y| < h`. -/
def boxS (a h : ℝ) : Set ℂ := {y : ℂ | (y.re < a ∧ -a < y.re) ∧ (y.im < h ∧ -h < y.im)}

lemma isOpen_boxS (a h : ℝ) : IsOpen (boxS a h) := by
  show IsOpen (({y : ℂ | y.re < a} ∩ {y : ℂ | -a < y.re}) ∩
    ({y : ℂ | y.im < h} ∩ {y : ℂ | -h < y.im}))
  exact ((isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_re)).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im))

lemma convex_boxS (a h : ℝ) : Convex ℝ (boxS a h) := by
  show Convex ℝ (({y : ℂ | y.re < a} ∩ {y : ℂ | -a < y.re}) ∩
    ({y : ℂ | y.im < h} ∩ {y : ℂ | -h < y.im}))
  exact ((convex_halfSpace_re_lt a).inter (convex_halfSpace_re_gt (-a))).inter
    ((convex_halfSpace_im_lt h).inter (convex_halfSpace_im_gt (-h)))

lemma mem_boxS {a h : ℝ} {y : ℂ} (h1 : |y.re| < a) (h2 : |y.im| < h) : y ∈ boxS a h := by
  obtain ⟨r1, r2⟩ := abs_lt.mp h1
  obtain ⟨i1, i2⟩ := abs_lt.mp h2
  exact ⟨⟨r2, r1⟩, ⟨i2, i1⟩⟩

lemma abs_of_mem_boxS {a h : ℝ} {y : ℂ} (hy : y ∈ boxS a h) : |y.re| < a ∧ |y.im| < h :=
  ⟨abs_lt.mpr ⟨hy.1.2, hy.1.1⟩, abs_lt.mpr ⟨hy.2.2, hy.2.1⟩⟩

/-- Real points that tend to `0` and are not `0`. -/
lemma tendsto_small_seq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (((a / 2) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : Tendsto (fun n : ℕ ↦ (a / 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((a / 2) * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (a / 2)
    rw [mul_zero] at h1
    have h2 : Tendsto (fun n : ℕ ↦ (((a / 2) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop
        (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1
    rwa [Complex.ofReal_zero] at h2
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    show (((a / 2) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) ≠ 0
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact Complex.ofReal_ne_zero.mpr (mul_pos (half_pos ha) hn).ne'

/-- **THE IDENTITY ON A BOX.**  A function differentiable on the box `|Re y| < a`, `|Im y| < h`,
equal to the transform at the real points of the box, is the transform on the box, when the
moments on both sides exist at some `s₁ ≥ h`. -/
lemma eqOn_box {g : ℂ → ℂ} {a h s₁ : ℝ} (ha : 0 < a) (hh : 0 < h) (hhs : h ≤ s₁)
    (hQ : TwoSided μ X s₁) (hg : ∀ y ∈ boxS a h, DifferentiableAt ℂ g y)
    (hreal : ∀ u : ℝ, |u| < a → g (u : ℂ) = trF μ X (u : ℂ)) :
    ∀ y ∈ boxS a h, g y = trF μ X y := by
  have hU := isOpen_boxS a h
  have hgA : AnalyticOnNhd ℂ g (boxS a h) :=
    DifferentiableOn.analyticOnNhd (fun y hy ↦ (hg y hy).differentiableWithinAt) hU
  have hLA : AnalyticOnNhd ℂ (trF μ X) (boxS a h) :=
    (analyticOnNhd_trF hQ).mono fun y hy ↦ by
      show |y.im| < s₁
      exact lt_of_lt_of_le (abs_of_mem_boxS hy).2 hhs
  have h0 : (0 : ℂ) ∈ boxS a h :=
    mem_boxS (by rw [Complex.zero_re, abs_zero]; exact ha)
      (by rw [Complex.zero_im, abs_zero]; exact hh)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = trF μ X z := by
    refine (tendsto_small_seq ha).frequently
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦ ?_))
    refine hreal _ ?_
    have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hn1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    have h3 := mul_le_mul_of_nonneg_left hn1 (half_pos ha).le
    rw [abs_of_pos (mul_pos (half_pos ha) hn0)]
    linarith
  have hEq := hgA.eqOn_of_preconnected_of_frequently_eq hLA (convex_boxS a h).isPreconnected
    h0 hfreq
  exact fun y hy ↦ hEq hy

/-! ## The step -/

section Step

variable [IsFiniteMeasure μ] {τ T C : ℝ} {g : ℂ → ℂ}

/-- **THE STEP, ON ONE SIDE.**  From a height `s'` that is `0` or strictly below a two-sided
height, the moment at `s' + κ (τ - s')`, `κ = min(1/2, T/4)`. -/
lemma rhombus_step (hX : Measurable X) (hτ : 0 < τ) (hT : 0 < T)
    (hg : ∀ y ∈ rhombus τ T, DifferentiableAt ℂ g y) (hC : ∀ y ∈ rhombus τ T, ‖g y‖ ≤ C)
    (hreal : ∀ u : ℝ, (u : ℂ) ∈ rhombus τ T → g (u : ℂ) = trF μ X (u : ℂ))
    {s' : ℝ} (hs0 : 0 ≤ s') (hsτ : s' < τ)
    (hQ : s' = 0 ∨ ∃ s₁ : ℝ, s' < s₁ ∧ TwoSided μ X s₁) :
    Integrable (fun ω ↦ Real.exp ((s' + min (1 / 2) (T / 4) * (τ - s')) * X ω)) μ := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (T / 4) := ⟨_, rfl⟩
  rw [← hκ]
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact lt_min (by norm_num) (by linarith)
  have hκ1 : κ ≤ 1 / 2 := by
    rw [hκ]
    exact min_le_left _ _
  have hκ2 : κ ≤ T / 4 := by
    rw [hκ]
    exact min_le_right _ _
  obtain ⟨mm, hmm⟩ : ∃ mm : ℝ, mm = τ - s' := ⟨_, rfl⟩
  have hmpos : 0 < mm := by
    rw [hmm]
    linarith
  have hmT : 0 < mm * T := mul_pos hmpos hT
  have hmτ : mm * T ≤ τ * T := mul_le_mul_of_nonneg_right (by rw [hmm]; linarith) hT.le
  have hτT : 0 < τ * T := mul_pos hτ hT
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = mm * T / 3 := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = κ * mm := ⟨_, rfl⟩
  have hb'pos : 0 < b' := by
    rw [hb']
    exact mul_pos hκ0 hmpos
  have hb'half : b' ≤ mm / 2 := by
    rw [hb']
    have h := mul_le_mul_of_nonneg_right hκ1 hmpos.le
    linarith
  have hb'ε : b' < ε' := by
    rw [hb', hε']
    have h := mul_le_mul_of_nonneg_right hκ2 hmpos.le
    have e : T / 4 * mm = mm * T / 4 := by ring
    rw [e] at h
    linarith
  -- `e^{s'X}` is integrable
  have hs'int : Integrable (fun ω ↦ Real.exp (s' * X ω)) μ := by
    rcases hQ with h0 | ⟨s₁, hs₁, hQ₁⟩
    · rw [h0]
      exact (twoSided_zero (μ := μ) (X := X)).1
    · exact integrable_exp_mul_of_le_of_le hQ₁.2 hQ₁.1 (by linarith) hs₁.le
  -- the identity at the height `s'`
  have hid : ∀ x : ℝ, |x| ≤ ε' →
      g ((x : ℂ) + (s' : ℂ) * Complex.I) = trF μ X ((x : ℂ) + (s' : ℂ) * Complex.I) := by
    intro x hx
    rw [hε'] at hx
    rcases hQ with h0 | ⟨s₁, hs₁, hQ₁⟩
    · have hmem : (x : ℂ) ∈ rhombus τ T := ofReal_mem_rhombus hτ (by linarith)
      have h := hreal x hmem
      rw [h0, Complex.ofReal_zero, zero_mul, add_zero]
      exact h
    · obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = min s₁ (s' + mm / 2) := ⟨_, rfl⟩
      have hh1 : s' < h := by
        rw [hh_def]
        exact lt_min hs₁ (by linarith)
      have hh2 : h ≤ s₁ := by
        rw [hh_def]
        exact min_le_left _ _
      have hh3 : h ≤ s' + mm / 2 := by
        rw [hh_def]
        exact min_le_right _ _
      have hapos : 0 < mm * T * (5 / 12) := by linarith
      have hsub : ∀ y ∈ boxS (mm * T * (5 / 12)) h, y ∈ rhombus τ T := by
        intro y hy
        obtain ⟨y1, y2⟩ := abs_of_mem_boxS hy
        have h4 : mm / 2 < τ - |y.im| := by
          rw [hmm] at hh3 ⊢
          linarith
        have h5 := mul_lt_mul_of_pos_right h4 hT
        exact ⟨by rw [hmm] at hh3; linarith, by linarith⟩
      have hbox := eqOn_box (a := mm * T * (5 / 12)) (h := h) hapos (by linarith) hh2 hQ₁
        (fun y hy ↦ hg y (hsub y hy))
        (fun u hu ↦ hreal u (ofReal_mem_rhombus hτ (by linarith)))
      refine hbox _ (mem_boxS ?_ ?_)
      · rw [line_re]
        linarith
      · rw [line_im, abs_of_nonneg hs0]
        exact hh1
  -- the rectangle is in the rhombus
  have hrect : ∀ z : ℂ, |z.re| ≤ ε' → 0 ≤ z.im → z.im ≤ b' →
      z + (s' : ℂ) * Complex.I ∈ rhombus τ T := by
    intro z h1 h2 h3
    have him : (z + (s' : ℂ) * Complex.I).im = z.im + s' := by
      rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    have hre : (z + (s' : ℂ) * Complex.I).re = z.re := by
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    have habs : |z.im + s'| = z.im + s' := abs_of_nonneg (by linarith)
    have h4 : mm / 2 ≤ τ - (z.im + s') := by
      rw [hmm] at hb'half ⊢
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hT.le
    rw [hε'] at h1
    refine ⟨?_, ?_⟩
    · rw [him, habs]
      rw [hmm] at hb'half
      linarith
    · rw [hre, him, habs]
      linarith
  -- the measure `e^{s'X} μ`
  have hdm : Measurable fun ω ↦ ENNReal.ofReal (Real.exp (s' * X ω)) :=
    (Real.measurable_exp.comp (hX.const_mul s')).ennreal_ofReal
  have hfin : IsFiniteMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (s' * X ω))) :=
    isFiniteMeasure_withDensity_ofReal hs'int.2
  have hlt : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (s' * X ω)) < ⊤ :=
    Eventually.of_forall fun ω ↦ ENNReal.ofReal_lt_top
  have htr : ∀ ω : Ω, (ENNReal.ofReal (Real.exp (s' * X ω))).toReal = Real.exp (s' * X ω) :=
    fun ω ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hreal' : ∀ y : ℝ, |y| ≤ ε' → (fun z : ℂ ↦ g (z + (s' : ℂ) * Complex.I)) (y : ℂ) =
      ∫ ω, Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * (y : ℂ)))
        ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (s' * X ω))) := by
    intro y hy
    show g ((y : ℂ) + (s' : ℂ) * Complex.I) = _
    rw [hid y hy, integral_withDensity_eq_integral_toReal_smul hdm hlt]
    unfold trF
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    show Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * ((y : ℂ) + (s' : ℂ) * Complex.I))) =
      (ENNReal.ofReal (Real.exp (s' * X ω))).toReal •
        Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * (y : ℂ)))
    rw [htr, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(((X ω : ℝ) : ℂ) * (s' : ℂ))) * Complex.I_sq
  have hg' : ∀ z : ℂ, |z.re| ≤ ε' → 0 ≤ z.im → z.im ≤ b' →
      DifferentiableAt ℂ (fun z : ℂ ↦ g (z + (s' : ℂ) * Complex.I)) z := by
    intro z h1 h2 h3
    have hadd : DifferentiableAt ℂ (fun z : ℂ ↦ z + (s' : ℂ) * Complex.I) z :=
      differentiableAt_id.add (differentiableAt_const _)
    exact DifferentiableAt.fun_comp' z (g := g) (f := fun z : ℂ ↦ z + (s' : ℂ) * Complex.I)
      (hg _ (hrect z h1 h2 h3)) hadd
  have hC' : ∀ z : ℂ, |z.re| ≤ ε' → 0 ≤ z.im → z.im ≤ b' →
      ‖(fun z : ℂ ↦ g (z + (s' : ℂ) * Complex.I)) z‖ ≤ C :=
    fun z h1 h2 h3 ↦ hC _ (hrect z h1 h2 h3)
  obtain ⟨hi, -⟩ := rect_exp_moment_map
    (μ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (s' * X ω))) hX hb'pos hb'ε
    (fun z : ℂ ↦ g (z + (s' : ℂ) * Complex.I)) hg' hC' hreal'
  have hi' := (integrable_withDensity_iff_integrable_smul' hdm hlt).mp hi
  rw [← hmm, ← hb']
  refine hi'.congr (Eventually.of_forall fun ω ↦ ?_)
  show (ENNReal.ofReal (Real.exp (s' * X ω))).toReal • Real.exp (b' * X ω) =
    Real.exp ((s' + b') * X ω)
  rw [htr, smul_eq_mul, ← Real.exp_add]
  congr 1
  ring

/-- **THE STEP, ON BOTH SIDES.** -/
lemma rhombus_step_two (hX : Measurable X) (hτ : 0 < τ) (hT : 0 < T)
    (hg : ∀ y ∈ rhombus τ T, DifferentiableAt ℂ g y) (hC : ∀ y ∈ rhombus τ T, ‖g y‖ ≤ C)
    (hreal : ∀ u : ℝ, (u : ℂ) ∈ rhombus τ T → g (u : ℂ) = trF μ X (u : ℂ))
    {s' : ℝ} (hs0 : 0 ≤ s') (hsτ : s' < τ)
    (hQ : s' = 0 ∨ ∃ s₁ : ℝ, s' < s₁ ∧ TwoSided μ X s₁) :
    TwoSided μ X (s' + min (1 / 2) (T / 4) * (τ - s')) := by
  refine ⟨rhombus_step hX hτ hT hg hC hreal hs0 hsτ hQ, ?_⟩
  have hg' : ∀ y ∈ rhombus τ T, DifferentiableAt ℂ (fun y : ℂ ↦ g (-y)) y := fun y hy ↦
    DifferentiableAt.fun_comp' y (g := g) (f := fun y : ℂ ↦ -y) (hg _ (rhombus_neg hy))
      differentiableAt_id.neg
  have hC' : ∀ y ∈ rhombus τ T, ‖(fun y : ℂ ↦ g (-y)) y‖ ≤ C :=
    fun y hy ↦ hC _ (rhombus_neg hy)
  have hreal' : ∀ u : ℝ, (u : ℂ) ∈ rhombus τ T →
      (fun y : ℂ ↦ g (-y)) (u : ℂ) = trF μ (fun ω ↦ -X ω) (u : ℂ) := by
    intro u hu
    show g (-(u : ℂ)) = trF μ (fun ω ↦ -X ω) (u : ℂ)
    rw [trF_neg]
    have h := hreal (-u) (by rw [Complex.ofReal_neg]; exact rhombus_neg hu)
    rw [Complex.ofReal_neg] at h
    exact h
  have hQ' : s' = 0 ∨ ∃ s₁ : ℝ, s' < s₁ ∧ TwoSided μ (fun ω ↦ -X ω) s₁ := by
    rcases hQ with h | ⟨s₁, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨s₁, h1, twoSided_neg h2⟩
  have h := rhombus_step (μ := μ) (X := fun ω ↦ -X ω) hX.neg hτ hT hg' hC' hreal' hs0 hsτ hQ'
  refine h.congr (Eventually.of_forall fun ω ↦ ?_)
  show Real.exp ((s' + min (1 / 2) (T / 4) * (τ - s')) * -X ω) =
    Real.exp (-(s' + min (1 / 2) (T / 4) * (τ - s')) * X ω)
  congr 1
  ring

/-- **THE MOMENTS CLIMB TO `τ`.** -/
theorem rhombus_twoSided (hX : Measurable X) (hτ : 0 < τ) (hT : 0 < T)
    (hg : ∀ y ∈ rhombus τ T, DifferentiableAt ℂ g y) (hC : ∀ y ∈ rhombus τ T, ‖g y‖ ≤ C)
    (hreal : ∀ u : ℝ, (u : ℂ) ∈ rhombus τ T → g (u : ℂ) = trF μ X (u : ℂ)) (n : ℕ) :
    TwoSided μ X (τ * (1 - (1 - min (1 / 2) (T / 4) / 2) ^ n)) := by
  have hstep := fun (s' : ℝ) (h1 : 0 ≤ s') (h2 : s' < τ)
      (h3 : s' = 0 ∨ ∃ s₁ : ℝ, s' < s₁ ∧ TwoSided μ X s₁) ↦
    rhombus_step_two hX hτ hT hg hC hreal h1 h2 h3
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (T / 4) := ⟨_, rfl⟩
  rw [← hκ] at hstep ⊢
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact lt_min (by norm_num) (by linarith)
  have hκ1 : κ ≤ 1 / 2 := by
    rw [hκ]
    exact min_le_left _ _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - κ / 2 := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 < r := by
    rw [hr]
    linarith
  have hr1 : r < 1 := by
    rw [hr]
    linarith
  induction n with
  | zero =>
    rw [pow_zero, sub_self, mul_zero]
    exact twoSided_zero
  | succ n ih =>
    obtain ⟨sn, hsn⟩ : ∃ sn : ℝ, sn = τ * (1 - r ^ n) := ⟨_, rfl⟩
    rw [← hsn] at ih
    have hrn0 : 0 < r ^ n := pow_pos hr0 n
    have hrn1 : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hsn0 : 0 ≤ sn := by
      rw [hsn]
      exact mul_nonneg hτ.le (by linarith)
    have hsnτ : sn < τ := by
      rw [hsn]
      nlinarith [mul_pos hτ hrn0]
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = min sn (κ / 2 * (τ - sn)) := ⟨_, rfl⟩
    have he1 : e ≤ sn := by
      rw [he]
      exact min_le_left _ _
    have he2 : e ≤ κ / 2 * (τ - sn) := by
      rw [he]
      exact min_le_right _ _
    have hgap : 0 < κ / 2 * (τ - sn) := mul_pos (by linarith) (by linarith)
    have he0 : 0 ≤ e := by
      rw [he]
      exact le_min hsn0 hgap.le
    obtain ⟨s', hs'⟩ : ∃ s' : ℝ, s' = sn - e := ⟨_, rfl⟩
    have hs'0 : 0 ≤ s' := by
      rw [hs']
      linarith
    have hs'τ : s' < τ := by
      rw [hs']
      linarith
    have hQ : s' = 0 ∨ ∃ s₁ : ℝ, s' < s₁ ∧ TwoSided μ X s₁ := by
      rcases hs'0.eq_or_lt with h | h
      · exact Or.inl h.symm
      · have hsnpos : 0 < sn := by
          rw [hs'] at h
          linarith
        have hepos : 0 < e := by
          rw [he]
          exact lt_min hsnpos hgap
        exact Or.inr ⟨sn, by rw [hs']; linarith, ih⟩
    have h2s := hstep s' hs'0 hs'τ hQ
    have e1 : τ * (1 - r ^ (n + 1)) = sn + κ / 2 * (τ - sn) := by
      rw [hsn, pow_succ, hr]
      ring
    have htarget : τ * (1 - r ^ (n + 1)) ≤ s' + κ * (τ - s') := by
      rw [e1, hs']
      nlinarith [mul_nonneg hκ0.le he0, he2]
    have htarget0 : 0 ≤ τ * (1 - r ^ (n + 1)) := by
      rw [e1]
      linarith
    exact twoSided_mono h2s htarget0 htarget

/-! ## D5. The rhombus -/

/-- **D5: THE RHOMBUS.**  `μ` a finite measure, `X` a real measurable function, `τ, T > 0`, `g`
differentiable at every point of `rhombus τ T` and bounded there, `g u = ∫ e^{-i u X} dμ` at every
real `u` of the rhombus.  Then for every real `|s| < τ`: `e^{sX}` is integrable and
`∫ e^{sX} dμ = g (i s)`. -/
theorem rhombus_exp_moment (hX : Measurable X) (hτ : 0 < τ) (hT : 0 < T)
    (hg : ∀ y ∈ rhombus τ T, DifferentiableAt ℂ g y) (hC : ∀ y ∈ rhombus τ T, ‖g y‖ ≤ C)
    (hreal : ∀ u : ℝ, (u : ℂ) ∈ rhombus τ T → g (u : ℂ) =
      ∫ ω, Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * (u : ℂ))) ∂μ)
    {s : ℝ} (hs : |s| < τ) :
    Integrable (fun ω ↦ Real.exp (s * X ω)) μ ∧
      ((∫ ω, Real.exp (s * X ω) ∂μ : ℝ) : ℂ) = g ((s : ℂ) * Complex.I) := by
  have hreal' : ∀ u : ℝ, (u : ℂ) ∈ rhombus τ T → g (u : ℂ) = trF μ X (u : ℂ) :=
    fun u hu ↦ hreal u hu
  have hall := rhombus_twoSided hX hτ hT hg hC hreal'
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (T / 4) := ⟨_, rfl⟩
  rw [← hκ] at hall
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact lt_min (by norm_num) (by linarith)
  have hκ1 : κ ≤ 1 / 2 := by
    rw [hκ]
    exact min_le_left _ _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - κ / 2 := ⟨_, rfl⟩
  rw [← hr] at hall
  have hr1 : r < 1 := by
    rw [hr]
    linarith
  have hgap : 0 < τ - |s| := sub_pos.mpr hs
  have hfrac : 0 < (τ - |s|) / τ := div_pos hgap hτ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hfrac hr1
  have hQ := hall n
  obtain ⟨sn, hsn⟩ : ∃ sn : ℝ, sn = τ * (1 - r ^ n) := ⟨_, rfl⟩
  rw [← hsn] at hQ
  have hssn : |s| < sn := by
    have h1 := (lt_div_iff₀ hτ).mp hn
    rw [hsn]
    linarith
  have hsnτ : sn ≤ τ := by
    rw [hsn]
    have h0 : 0 ≤ r ^ n := pow_nonneg (by rw [hr]; linarith) n
    nlinarith [mul_nonneg hτ.le h0]
  obtain ⟨s1, s2⟩ := abs_lt.mp hssn
  have hint : Integrable (fun ω ↦ Real.exp (s * X ω)) μ :=
    integrable_exp_mul_of_le_of_le hQ.2 hQ.1 s1.le s2.le
  refine ⟨hint, ?_⟩
  -- the identity at `i s`, on a box below the height `sn`
  obtain ⟨hh, hh_def⟩ : ∃ hh : ℝ, hh = (|s| + sn) / 2 := ⟨_, rfl⟩
  have hh1 : |s| < hh := by
    rw [hh_def]
    linarith
  have hh2 : hh < sn := by
    rw [hh_def]
    linarith
  have hhpos : 0 < hh := lt_of_le_of_lt (abs_nonneg s) hh1
  have hapos : 0 < (τ - hh) * T / 2 := by
    have h := mul_pos (show 0 < τ - hh by linarith) hT
    linarith
  have hsub : ∀ y ∈ boxS ((τ - hh) * T / 2) hh, y ∈ rhombus τ T := by
    intro y hy
    obtain ⟨y1, y2⟩ := abs_of_mem_boxS hy
    have h4 : τ - hh < τ - |y.im| := by linarith
    have h5 := mul_lt_mul_of_pos_right h4 hT
    have h6 := mul_pos (show 0 < τ - hh by linarith) hT
    exact ⟨by linarith, by linarith⟩
  have hbox := eqOn_box (a := (τ - hh) * T / 2) (h := hh) hapos hhpos hh2.le hQ
    (fun y hy ↦ hg y (hsub y hy))
    (fun u hu ↦ hreal' u (hsub _ (mem_boxS (by rw [Complex.ofReal_re]; exact hu)
      (by rw [Complex.ofReal_im, abs_zero]; exact hhpos))))
  have him : ((s : ℂ) * Complex.I).im = s := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre : ((s : ℂ) * Complex.I).re = 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hpt := hbox ((s : ℂ) * Complex.I)
    (mem_boxS (by rw [hre, abs_zero]; exact hapos) (by rw [him]; exact hh1))
  rw [hpt]
  unfold trF
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  show ((Real.exp (s * X ω) : ℝ) : ℂ) =
    Complex.exp (-(Complex.I * ((X ω : ℝ) : ℂ) * ((s : ℂ) * Complex.I)))
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((((X ω : ℝ) : ℂ) * (s : ℂ))) * Complex.I_sq

end Step

end Rhombus

end

end Aperanton.StripMoment

#print axioms Aperanton.StripMoment.eqOn_box
#print axioms Aperanton.StripMoment.rhombus_step
#print axioms Aperanton.StripMoment.rhombus_twoSided
#print axioms Aperanton.StripMoment.rhombus_exp_moment
