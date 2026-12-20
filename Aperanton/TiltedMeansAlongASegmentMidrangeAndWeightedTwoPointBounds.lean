/-
  Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
  Exponentially tilted means on a probability space. The difference of the tilted means of a
  test function at the two ends of a segment of tilts is at most a bound of its covariance
  with the direction of the segment; a covariance with a weight is at most the half
  oscillation of one function times the bound of the other; a tilted mean changes by at most
  `|r₁ - r₂| D B` with the strength of the tilt; two weighted two-point comparisons by
  iterated integrals.
-/
import Mathlib

set_option linter.style.header false

/-!
# Tilted means along a segment, the midrange bound and weighted two-point bounds

## What it binds
Mathlib alone: the Bochner integral on a probability space, differentiation under the
integral sign, the mean value inequality on `[0, 1]`, the product of two integrals as an
integral over the product measure.

## The statement it supplies
`tilt_mean_sub_le` carries a bound of a covariance at every tilt of a segment to a bound of
the difference of two tilted means: it is the last step of `tiltKR_holds` in
`Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D`.
`tilt_change_le` bounds the transverse part of the class average in
`Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D`;
`weighted_two_point_le` and `weight_transfer_two_point` are the two comparisons of
`Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D`; the class `BM`
and `cov_le_of_midrange` are used throughout.

## What it proves
* `integrable_of_bdd`, `tilt_le`, `tilt_ge`, `integrable_tilt`, `integrable_weight`,
  `weight_integral_pos`, `hasDerivAt_integral_tilt`: for bounded measurable `f`, `h`, `ψ` the
  integral `∫ ψ exp (f + τ h)` is differentiable in `τ` with derivative `∫ ψ h exp (f + τ h)`,
  and `∫ exp (f + τ h)` is positive.
* `tilt_mean_sub_le`: if for every `τ ∈ [0, 1]` the covariance
  `∫ ψ h e_τ · ∫ e_τ - ∫ ψ e_τ · ∫ h e_τ`, `e_τ = exp (f + τ h)`, is at most `M (∫ e_τ)²`, then
  the tilted mean of `ψ` at `τ = 1` less its tilted mean at `τ = 0` is at most `M`.
* `exists_midrange`: a bounded function with `F x - F y ≤ D` for all `x`, `y` is within `D / 2`
  of a constant.
* `BM` with `BM.integrable`, `BM.const`, `BM.add`, `BM.sub`, `BM.mul`, `BM.neg`,
  `BM.const_mul`, `BM.abs`, `BM.exp`, `BM.comp`, `BM.ite`: the class of bounded measurable
  functions and its closure properties.
* `integral_lin4`, `integral_lin8`: linearity of the integral for four and for eight terms.
* `avg_le_of_le`: for `e ≥ 0`, `∫ G e ≤ d ∫ e` when `G ≤ d`.
* `cov_le_of_midrange`: for a weight `e ≥ 0` of positive integral, `|F - c| ≤ D` and
  `|β| ≤ B`: `∫ e · ∫ F β e - ∫ F e · ∫ β e ≤ D B (∫ e)²`.
* `tilt_change_le`: for `|F - c| ≤ D` and `|β| ≤ B`, the tilted means
  `∫ F exp (r β) / ∫ exp (r β)` at `r₁` and `r₂` differ by at most `|r₁ - r₂| D B`.
* `weighted_two_point_le`: if
  `(F x - F y) (A x B y - A y B x) ≤ c (F x - F y) (S x - S y)` for all `x`, `y`, then for a
  weight `e ≥ 0`, `∫ F A e · ∫ B e - ∫ F B e · ∫ A e ≤ c (∫ F S e · ∫ e - ∫ F e · ∫ S e)`.
* `weight_transfer_two_point`: if the weight `e ≥ 0` is removed at the cost of a factor
  `W ≥ 0` from the two nonnegative families named in the statement, then
  `∫ F S e · ∫ e - ∫ F e · ∫ S e ≤ W² (∫ F S - ∫ F · ∫ S)`.

## From which hypotheses
As named in each statement. The functions are bounded and measurable; a weight is nonnegative.

## The domain of the theorems
Every probability measure on a measurable space.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma integrable_of_bdd {F : Ω → ℝ} (hF : Measurable F) {C : ℝ}
    (hb : ∀ x, |F x| ≤ C) : Integrable F μ :=
  (integrable_const C).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)

omit [MeasurableSpace Ω] in
lemma tilt_le {f h : Ω → ℝ} {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf)
    (hhb : ∀ x, |h x| ≤ Ch) (τ : ℝ) (x : Ω) :
    Real.exp (f x + τ * h x) ≤ Real.exp (Cf + |τ| * Ch) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : f x ≤ Cf := le_trans (le_abs_self _) (hfb x)
  have h2 : τ * h x ≤ |τ| * Ch := by
    calc τ * h x ≤ |τ * h x| := le_abs_self _
      _ = |τ| * |h x| := abs_mul _ _
      _ ≤ |τ| * Ch := mul_le_mul_of_nonneg_left (hhb x) (abs_nonneg _)
  linarith

omit [MeasurableSpace Ω] in
lemma tilt_ge {f h : Ω → ℝ} {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf)
    (hhb : ∀ x, |h x| ≤ Ch) (τ : ℝ) (x : Ω) :
    Real.exp (-(Cf + |τ| * Ch)) ≤ Real.exp (f x + τ * h x) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : -Cf ≤ f x := (abs_le.mp (hfb x)).1
  have h3 : |τ * h x| ≤ |τ| * Ch := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hhb x) (abs_nonneg _)
  have h2 : -(|τ| * Ch) ≤ τ * h x := by linarith [neg_abs_le (τ * h x)]
  linarith

lemma integrable_tilt {f h ψ : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hψ : Measurable ψ) {Cf Ch Cψ : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch)
    (hψb : ∀ x, |ψ x| ≤ Cψ) (τ : ℝ) :
    Integrable (fun x ↦ ψ x * Real.exp (f x + τ * h x)) μ := by
  refine integrable_of_bdd (hψ.mul (hf.add (hh.const_mul τ)).exp)
    (C := |Cψ| * Real.exp (Cf + |τ| * Ch)) fun x ↦ ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (le_trans (hψb x) (le_abs_self _)) (tilt_le hfb hhb τ x) (Real.exp_pos _).le
    (abs_nonneg _)

lemma integrable_weight {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch) (τ : ℝ) :
    Integrable (fun x ↦ Real.exp (f x + τ * h x)) μ := by
  have h1 := integrable_tilt (μ := μ) hf hh (measurable_const (a := (1 : ℝ))) hfb hhb
    (Cψ := 1) (fun _ ↦ by norm_num) τ
  simpa only [one_mul] using h1

lemma weight_integral_pos {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch) (τ : ℝ) :
    0 < ∫ x, Real.exp (f x + τ * h x) ∂μ := by
  have hmono := integral_mono (integrable_const (μ := μ) (Real.exp (-(Cf + |τ| * Ch))))
    (integrable_weight (μ := μ) hf hh hfb hhb τ) (fun x ↦ tilt_ge hfb hhb τ x)
  simp only [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

lemma hasDerivAt_integral_tilt {f h ψ : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hψ : Measurable ψ) {Cf Ch Cψ : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch)
    (hψb : ∀ x, |ψ x| ≤ Cψ) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ x, ψ x * Real.exp (f x + τ * h x) ∂μ)
      (∫ x, ψ x * h x * Real.exp (f x + τ₀ * h x) ∂μ) τ₀ := by
  have hmeasF : ∀ τ : ℝ, Measurable fun x ↦ ψ x * Real.exp (f x + τ * h x) := fun τ ↦
    hψ.mul (hf.add (hh.const_mul τ)).exp
  have hmeasF' : Measurable fun x ↦ ψ x * h x * Real.exp (f x + τ₀ * h x) :=
    (hψ.mul hh).mul (hf.add (hh.const_mul τ₀)).exp
  have hbound : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball τ₀ 1,
      ‖ψ x * h x * Real.exp (f x + τ * h x)‖ ≤
        |Cψ| * |Ch| * Real.exp (Cf + (|τ₀| + 1) * Ch) := by
    refine Filter.Eventually.of_forall fun x τ hτ ↦ ?_
    have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hhb x)
    have hτ' : |τ| ≤ |τ₀| + 1 := by
      have h1 : |τ - τ₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hτ
      have h2 : |τ| ≤ |τ - τ₀| + |τ₀| := by
        have h3 := abs_add_le (τ - τ₀) τ₀
        rwa [sub_add_cancel] at h3
      linarith
    have hexp : Real.exp (f x + τ * h x) ≤ Real.exp (Cf + (|τ₀| + 1) * Ch) := by
      refine le_trans (tilt_le hfb hhb τ x) (Real.exp_le_exp.mpr ?_)
      have h4 := mul_le_mul_of_nonneg_right hτ' hCh
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul (le_trans (hψb x) (le_abs_self _))
      (le_trans (hhb x) (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)) hexp
      (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hdiff : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball τ₀ 1,
      HasDerivAt (fun τ : ℝ ↦ ψ x * Real.exp (f x + τ * h x))
        (ψ x * h x * Real.exp (f x + τ * h x)) τ := by
    refine Filter.Eventually.of_forall fun x τ _ ↦ ?_
    have h0 : HasDerivAt (fun y : ℝ ↦ f x + y * h x) (h x) τ :=
      (hasDerivAt_mul_const (h x)).const_add (f x)
    have h1 := (h0.exp).const_mul (ψ x)
    convert h1 using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (τ : ℝ) (x : Ω) ↦ ψ x * Real.exp (f x + τ * h x))
    (F' := fun (τ : ℝ) (x : Ω) ↦ ψ x * h x * Real.exp (f x + τ * h x))
    (x₀ := τ₀) (s := Metric.ball τ₀ 1)
    (bound := fun _ ↦ |Cψ| * |Ch| * Real.exp (Cf + (|τ₀| + 1) * Ch)) (μ := μ)
    (Metric.ball_mem_nhds τ₀ one_pos)
    (Filter.Eventually.of_forall fun τ ↦ (hmeasF τ).aestronglyMeasurable)
    (integrable_tilt hf hh hψ hfb hhb hψb τ₀) hmeasF'.aestronglyMeasurable hbound
    (integrable_const _) hdiff).2

/-- **The segment lemma.**  If along the segment of tilts `f + τ h`, `τ ∈ [0, 1]`, the covariance
of `ψ` with `h` is at most `M` (in integrals, with no division), then the tilted mean of `ψ`
grows by at most `M` from `τ = 0` to `τ = 1`. -/
theorem tilt_mean_sub_le {f h ψ : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hψ : Measurable ψ) {Cf Ch Cψ : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch)
    (hψb : ∀ x, |ψ x| ≤ Cψ) {M : ℝ}
    (hcov : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∫ x, ψ x * h x * Real.exp (f x + τ * h x) ∂μ) * (∫ x, Real.exp (f x + τ * h x) ∂μ) -
          (∫ x, ψ x * Real.exp (f x + τ * h x) ∂μ) *
            (∫ x, h x * Real.exp (f x + τ * h x) ∂μ) ≤
        M * (∫ x, Real.exp (f x + τ * h x) ∂μ) ^ 2) :
    (∫ x, ψ x * Real.exp (f x + h x) ∂μ) / (∫ x, Real.exp (f x + h x) ∂μ) -
        (∫ x, ψ x * Real.exp (f x) ∂μ) / (∫ x, Real.exp (f x) ∂μ) ≤ M := by
  have hZpos := fun τ : ℝ ↦ weight_integral_pos (μ := μ) hf hh hfb hhb τ
  have hN : ∀ τ₀ : ℝ, HasDerivAt (fun τ : ℝ ↦ ∫ x, ψ x * Real.exp (f x + τ * h x) ∂μ)
      (∫ x, ψ x * h x * Real.exp (f x + τ₀ * h x) ∂μ) τ₀ := fun τ₀ ↦
    hasDerivAt_integral_tilt hf hh hψ hfb hhb hψb τ₀
  have hZd : ∀ τ₀ : ℝ, HasDerivAt (fun τ : ℝ ↦ ∫ x, Real.exp (f x + τ * h x) ∂μ)
      (∫ x, h x * Real.exp (f x + τ₀ * h x) ∂μ) τ₀ := fun τ₀ ↦ by
    have h1 := hasDerivAt_integral_tilt (μ := μ) hf hh (measurable_const (a := (1 : ℝ)))
      hfb hhb (Cψ := 1) (fun _ ↦ by norm_num) τ₀
    simpa only [one_mul] using h1
  have hΨ : ∀ τ₀ : ℝ, HasDerivAt
      (fun τ : ℝ ↦ (∫ x, ψ x * Real.exp (f x + τ * h x) ∂μ) /
        ∫ x, Real.exp (f x + τ * h x) ∂μ)
      (((∫ x, ψ x * h x * Real.exp (f x + τ₀ * h x) ∂μ) *
            (∫ x, Real.exp (f x + τ₀ * h x) ∂μ) -
          (∫ x, ψ x * Real.exp (f x + τ₀ * h x) ∂μ) *
            (∫ x, h x * Real.exp (f x + τ₀ * h x) ∂μ)) /
        (∫ x, Real.exp (f x + τ₀ * h x) ∂μ) ^ 2) τ₀ := fun τ₀ ↦
    (hN τ₀).div (hZd τ₀) (hZpos τ₀).ne'
  have hderiv : ∀ τ ∈ interior (Set.Icc (0 : ℝ) 1),
      deriv (fun τ : ℝ ↦ (∫ x, ψ x * Real.exp (f x + τ * h x) ∂μ) /
        ∫ x, Real.exp (f x + τ * h x) ∂μ) τ ≤ M := fun τ hτ ↦ by
    rw [(hΨ τ).deriv, div_le_iff₀ (pow_pos (hZpos τ) 2)]
    exact hcov τ (interior_subset hτ)
  have hmvt := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (f := fun τ : ℝ ↦ (∫ x, ψ x * Real.exp (f x + τ * h x) ∂μ) /
      ∫ x, Real.exp (f x + τ * h x) ∂μ)
    (fun τ _ ↦ (hΨ τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hΨ τ).differentiableAt.differentiableWithinAt) hderiv
    0 (Set.left_mem_Icc.mpr zero_le_one) 1 (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [zero_mul, add_zero, one_mul, sub_zero, mul_one] using hmvt

omit [MeasurableSpace Ω] in
/-- A bounded function of oscillation at most `D` is within `D / 2` of a constant. -/
lemma exists_midrange [Nonempty Ω] {F : Ω → ℝ} {C D : ℝ} (hb : ∀ x, |F x| ≤ C)
    (hosc : ∀ x y, F x - F y ≤ D) : ∃ c : ℝ, ∀ x, |F x - c| ≤ D / 2 := by
  have hne : (Set.range F).Nonempty := Set.range_nonempty F
  have hba : BddAbove (Set.range F) := ⟨C, by
    rintro _ ⟨x, rfl⟩
    exact le_trans (le_abs_self _) (hb x)⟩
  have hbb : BddBelow (Set.range F) := ⟨-C, by
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (hb x)).1⟩
  refine ⟨(sSup (Set.range F) + sInf (Set.range F)) / 2, fun x ↦ ?_⟩
  have h1 : F x ≤ sSup (Set.range F) := le_csSup hba ⟨x, rfl⟩
  have h2 : sInf (Set.range F) ≤ F x := csInf_le hbb ⟨x, rfl⟩
  have h3 : sSup (Set.range F) - D ≤ sInf (Set.range F) := by
    refine le_csInf hne ?_
    rintro _ ⟨y, rfl⟩
    have h4 : sSup (Set.range F) ≤ F y + D := by
      refine csSup_le hne ?_
      rintro _ ⟨z, rfl⟩
      linarith [hosc z y]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-! ### Bounded measurable functions -/

/-- Bounded and measurable. -/
def BM (F : Ω → ℝ) : Prop := Measurable F ∧ ∃ C : ℝ, ∀ x, |F x| ≤ C

lemma BM.integrable {F : Ω → ℝ} (h : BM F) : Integrable F μ := by
  obtain ⟨hm, C, hb⟩ := h
  exact integrable_of_bdd hm hb

lemma BM.const (c : ℝ) : BM (fun _ : Ω ↦ c) := ⟨measurable_const, |c|, fun _ ↦ le_rfl⟩

lemma BM.add {F G : Ω → ℝ} (hF : BM F) (hG : BM G) : BM (fun x ↦ F x + G x) := by
  obtain ⟨hFm, CF, hFb⟩ := hF
  obtain ⟨hGm, CG, hGb⟩ := hG
  exact ⟨hFm.add hGm, CF + CG, fun x ↦ (abs_add_le _ _).trans (add_le_add (hFb x) (hGb x))⟩

lemma BM.sub {F G : Ω → ℝ} (hF : BM F) (hG : BM G) : BM (fun x ↦ F x - G x) := by
  obtain ⟨hFm, CF, hFb⟩ := hF
  obtain ⟨hGm, CG, hGb⟩ := hG
  exact ⟨hFm.sub hGm, CF + CG, fun x ↦ (abs_sub _ _).trans (add_le_add (hFb x) (hGb x))⟩

lemma BM.mul {F G : Ω → ℝ} (hF : BM F) (hG : BM G) : BM (fun x ↦ F x * G x) := by
  obtain ⟨hFm, CF, hFb⟩ := hF
  obtain ⟨hGm, CG, hGb⟩ := hG
  refine ⟨hFm.mul hGm, |CF| * |CG|, fun x ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hFb x).trans (le_abs_self _)) ((hGb x).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)

lemma BM.neg {F : Ω → ℝ} (hF : BM F) : BM (fun x ↦ -F x) := by
  obtain ⟨hFm, CF, hFb⟩ := hF
  exact ⟨hFm.neg, CF, fun x ↦ by rw [abs_neg]; exact hFb x⟩

lemma BM.const_mul {F : Ω → ℝ} (c : ℝ) (hF : BM F) : BM (fun x ↦ c * F x) :=
  (BM.const c).mul hF

lemma BM.abs {F : Ω → ℝ} (hF : BM F) : BM (fun x ↦ |F x|) := by
  obtain ⟨hFm, CF, hFb⟩ := hF
  exact ⟨continuous_abs.measurable.comp hFm, CF, fun x ↦ by rw [abs_abs]; exact hFb x⟩

lemma BM.exp {F : Ω → ℝ} (hF : BM F) : BM (fun x ↦ Real.exp (F x)) := by
  obtain ⟨hFm, CF, hFb⟩ := hF
  refine ⟨hFm.exp, Real.exp CF, fun x ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hFb x))

lemma BM.comp {F : Ω → ℝ} (hF : BM F) {R : Ω → Ω} (hR : Measurable R) :
    BM (fun x ↦ F (R x)) := by
  obtain ⟨hFm, CF, hFb⟩ := hF
  exact ⟨hFm.comp hR, CF, fun x ↦ hFb (R x)⟩

lemma BM.ite {F G : Ω → ℝ} (hF : BM F) (hG : BM G) {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) : BM (fun x ↦ if p x then F x else G x) := by
  obtain ⟨hFm, CF, hFb⟩ := hF
  obtain ⟨hGm, CG, hGb⟩ := hG
  refine ⟨Measurable.ite hp hFm hGm, max CF CG, fun x ↦ ?_⟩
  change |if p x then F x else G x| ≤ max CF CG
  split_ifs
  · exact (hFb x).trans (le_max_left _ _)
  · exact (hGb x).trans (le_max_right _ _)

omit [IsProbabilityMeasure μ] in
/-- The integral of a combination of four integrable functions. -/
lemma integral_lin4 {f1 f2 f3 f4 : Ω → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) (a1 a2 a3 a4 : ℝ) :
    ∫ x, a1 * f1 x + a2 * f2 x + a3 * f3 x + a4 * f4 x ∂μ =
      a1 * ∫ x, f1 x ∂μ + a2 * ∫ x, f2 x ∂μ + a3 * ∫ x, f3 x ∂μ + a4 * ∫ x, f4 x ∂μ := by
  have i12 : Integrable (fun x ↦ a1 * f1 x + a2 * f2 x) μ :=
    (h1.const_mul a1).add (h2.const_mul a2)
  have i123 : Integrable (fun x ↦ a1 * f1 x + a2 * f2 x + a3 * f3 x) μ :=
    i12.add (h3.const_mul a3)
  rw [integral_add i123 (h4.const_mul a4), integral_add i12 (h3.const_mul a3),
    integral_add (h1.const_mul a1) (h2.const_mul a2), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- A weighted mean of a function bounded above by `d` is at most `d`, with no division. -/
lemma avg_le_of_le {G e : Ω → ℝ} (hG : BM G) (he : BM e) (he0 : ∀ x, 0 ≤ e x) {d : ℝ}
    (hd : ∀ x, G x ≤ d) : ∫ x, G x * e x ∂μ ≤ d * ∫ x, e x ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono (hG.mul he).integrable ((he.integrable).const_mul d)
    (fun x ↦ mul_le_mul_of_nonneg_right (hd x) (he0 x))

/-- A covariance with a positive weight, in integrals with no division: if `F` is within `D` of a
constant and `|β| ≤ B`, then `N ∫ F β e − ∫ F e ∫ β e ≤ D B N²`, `N = ∫ e`. -/
theorem cov_le_of_midrange [Nonempty Ω] {F β e : Ω → ℝ} (hF : BM F) (hβ : BM β) (he : BM e)
    {D B c : ℝ} (he0 : ∀ x, 0 ≤ e x) (hNpos : 0 < ∫ x, e x ∂μ) (hmid : ∀ x, |F x - c| ≤ D)
    (hβb : ∀ x, |β x| ≤ B) :
    (∫ x, e x ∂μ) * (∫ x, F x * β x * e x ∂μ) - (∫ x, F x * e x ∂μ) * (∫ x, β x * e x ∂μ) ≤
      D * B * (∫ x, e x ∂μ) ^ 2 := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hβb (Classical.arbitrary Ω))
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hmid (Classical.arbitrary Ω))
  rcases hB0.eq_or_lt with hBz | hBpos
  · have hβ0 : ∀ x, β x = 0 := fun x ↦
      abs_nonpos_iff.mp (le_of_le_of_eq (hβb x) hBz.symm)
    have e1 : (fun x ↦ F x * β x * e x) = fun _ ↦ (0 : ℝ) := by
      funext x
      rw [hβ0 x]
      ring
    have e2 : (fun x ↦ β x * e x) = fun _ ↦ (0 : ℝ) := by
      funext x
      rw [hβ0 x]
      ring
    rw [e1, e2, ← hBz]
    simp
  have ie : Integrable e μ := he.integrable
  have iβe : Integrable (fun x ↦ β x * e x) μ := (hβ.mul he).integrable
  have iFe : Integrable (fun x ↦ F x * e x) μ := (hF.mul he).integrable
  have iFβe : Integrable (fun x ↦ F x * β x * e x) μ := ((hF.mul hβ).mul he).integrable
  have iββe : Integrable (fun x ↦ β x * β x * e x) μ := ((hβ.mul hβ).mul he).integrable
  set N : ℝ := ∫ x, e x ∂μ with hN
  set b : ℝ := ∫ x, β x * e x ∂μ with hb
  have i1 : Integrable (fun x ↦ (F x - c) * ((N * β x - b) * e x)) μ :=
    ((hF.sub (BM.const c)).mul (((hβ.const_mul N).sub (BM.const b)).mul he)).integrable
  have iy2 : Integrable (fun x ↦ (N * β x - b) ^ 2 * e x) μ := by
    have h := ((((hβ.const_mul N).sub (BM.const b)).mul ((hβ.const_mul N).sub (BM.const b))).mul
      he).integrable (μ := μ)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [pow_two]
  have hrew : N * (∫ x, F x * β x * e x ∂μ) - (∫ x, F x * e x ∂μ) * b =
      ∫ x, (F x - c) * ((N * β x - b) * e x) ∂μ := by
    have h1 : (fun x ↦ (F x - c) * ((N * β x - b) * e x)) = fun x ↦
        N * (F x * β x * e x) + (-b) * (F x * e x) + (-(c * N)) * (β x * e x) +
          (c * b) * e x := by
      funext x
      ring
    rw [h1, integral_lin4 iFβe iFe iβe ie, ← hN, ← hb]
    ring
  have hpt : ∀ x, 2 * B * N * ((F x - c) * ((N * β x - b) * e x)) ≤
      D * ((N * β x - b) ^ 2 * e x) + D * B ^ 2 * N ^ 2 * e x := by
    intro x
    have hBN : 0 ≤ B * N := mul_nonneg hB0 hNpos.le
    have hy : 2 * (B * N) * |N * β x - b| ≤ (N * β x - b) ^ 2 + (B * N) ^ 2 := by
      have h1 := sq_nonneg (|N * β x - b| - B * N)
      have h2 := sq_abs (N * β x - b)
      nlinarith
    have hFy : (F x - c) * (N * β x - b) ≤ D * |N * β x - b| := by
      calc (F x - c) * (N * β x - b) ≤ |(F x - c) * (N * β x - b)| := le_abs_self _
        _ = |F x - c| * |N * β x - b| := abs_mul _ _
        _ ≤ D * |N * β x - b| := mul_le_mul_of_nonneg_right (hmid x) (abs_nonneg _)
    have h3 : 2 * (B * N) * ((F x - c) * (N * β x - b)) ≤
        D * ((N * β x - b) ^ 2 + (B * N) ^ 2) := by
      calc 2 * (B * N) * ((F x - c) * (N * β x - b)) ≤ 2 * (B * N) * (D * |N * β x - b|) :=
            mul_le_mul_of_nonneg_left hFy (mul_nonneg (by norm_num) hBN)
        _ = D * (2 * (B * N) * |N * β x - b|) := by ring
        _ ≤ D * ((N * β x - b) ^ 2 + (B * N) ^ 2) := mul_le_mul_of_nonneg_left hy hD0
    have h4 := mul_le_mul_of_nonneg_right h3 (he0 x)
    have h5 : 2 * B * N * ((F x - c) * ((N * β x - b) * e x)) =
        2 * (B * N) * ((F x - c) * (N * β x - b)) * e x := by ring
    have h6 : D * ((N * β x - b) ^ 2 * e x) + D * B ^ 2 * N ^ 2 * e x =
        D * ((N * β x - b) ^ 2 + (B * N) ^ 2) * e x := by ring
    rw [h5, h6]
    exact h4
  have i2 : Integrable (fun x ↦ D * ((N * β x - b) ^ 2 * e x) + D * B ^ 2 * N ^ 2 * e x) μ :=
    (iy2.const_mul D).add (ie.const_mul _)
  have hint : ∫ x, 2 * B * N * ((F x - c) * ((N * β x - b) * e x)) ∂μ ≤
      ∫ x, D * ((N * β x - b) ^ 2 * e x) + D * B ^ 2 * N ^ 2 * e x ∂μ :=
    integral_mono (i1.const_mul _) i2 hpt
  rw [integral_const_mul, integral_add (iy2.const_mul D) (ie.const_mul _), integral_const_mul,
    integral_const_mul, ← hN] at hint
  have hq : ∫ x, β x * β x * e x ∂μ ≤ B ^ 2 * N := by
    have h := integral_mono (μ := μ) iββe (ie.const_mul (B ^ 2)) (fun x ↦ by
      have h2 : β x ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.mp (hβb x)).1 (abs_le.mp (hβb x)).2
      have h3 : β x * β x ≤ B ^ 2 := by
        rw [← pow_two]
        exact h2
      exact mul_le_mul_of_nonneg_right h3 (he0 x))
    rwa [integral_const_mul, ← hN] at h
  have hy2 : ∫ x, (N * β x - b) ^ 2 * e x ∂μ ≤ B ^ 2 * N ^ 3 := by
    have h1 : (fun x ↦ (N * β x - b) ^ 2 * e x) = fun x ↦
        N ^ 2 * (β x * β x * e x) + (-(2 * N * b)) * (β x * e x) + b ^ 2 * e x + 0 * e x := by
      funext x
      ring
    rw [h1, integral_lin4 iββe iβe ie ie, ← hN, ← hb]
    nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg N), mul_nonneg hNpos.le (sq_nonneg b)]
  have hfin : 2 * B * N * (∫ x, (F x - c) * ((N * β x - b) * e x) ∂μ) ≤
      2 * B * N * (D * B * N ^ 2) := by
    have h7 := mul_le_mul_of_nonneg_left hy2 hD0
    calc 2 * B * N * (∫ x, (F x - c) * ((N * β x - b) * e x) ∂μ)
        ≤ D * (∫ x, (N * β x - b) ^ 2 * e x ∂μ) + D * B ^ 2 * N ^ 2 * N := hint
      _ ≤ D * (B ^ 2 * N ^ 3) + D * B ^ 2 * N ^ 2 * N := by linarith
      _ = 2 * B * N * (D * B * N ^ 2) := by ring
  rw [hrew]
  exact le_of_mul_le_mul_left hfin (mul_pos (mul_pos (by norm_num) hBpos) hNpos)

theorem tilt_change_le [Nonempty Ω] {F β : Ω → ℝ} (hF : BM F) (hβ : BM β) {D B c : ℝ}
    (hmid : ∀ x, |F x - c| ≤ D) (hβb : ∀ x, |β x| ≤ B) (r₁ r₂ : ℝ) :
    (∫ x, F x * Real.exp (r₁ * β x) ∂μ) / (∫ x, Real.exp (r₁ * β x) ∂μ) -
        (∫ x, F x * Real.exp (r₂ * β x) ∂μ) / (∫ x, Real.exp (r₂ * β x) ∂μ) ≤
      |r₁ - r₂| * D * B := by
  obtain ⟨hFm, CF, hFb⟩ := hF
  have hFbm : BM F := ⟨hFm, CF, hFb⟩
  have hfm : Measurable fun x ↦ r₂ * β x := hβ.1.const_mul r₂
  have hhm : Measurable fun x ↦ (r₁ - r₂) * β x := hβ.1.const_mul (r₁ - r₂)
  have hfb : ∀ x, |r₂ * β x| ≤ |r₂| * B := fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hβb x) (abs_nonneg _)
  have hhb : ∀ x, |(r₁ - r₂) * β x| ≤ |r₁ - r₂| * B := fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hβb x) (abs_nonneg _)
  have hcov : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∫ x, F x * ((r₁ - r₂) * β x) * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ) *
          (∫ x, Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ) -
        (∫ x, F x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ) *
          (∫ x, (r₁ - r₂) * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ) ≤
      |r₁ - r₂| * D * B * (∫ x, Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ) ^ 2 := by
    intro τ _
    have hebm : BM (fun x ↦ Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x))) :=
      ((hβ.const_mul r₂).add ((hβ.const_mul (r₁ - r₂)).const_mul τ)).exp
    have he0 : ∀ x, 0 ≤ Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) := fun x ↦
      (Real.exp_pos _).le
    have hNpos : 0 < ∫ x, Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ :=
      weight_integral_pos (μ := μ) hfm hhm hfb hhb τ
    have hC1 := cov_le_of_midrange (μ := μ) hFbm hβ hebm he0 hNpos hmid hβb
    have hmid' : ∀ x, |(-F x) - (-c)| ≤ D := fun x ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact hmid x
    have hC2 := cov_le_of_midrange (μ := μ) hFbm.neg hβ hebm he0 hNpos hmid' hβb
    have i1 : ∫ x, -F x * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ =
        -∫ x, F x * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := by
      rw [← integral_neg]
      congr 1
      funext x
      ring
    have i2 : ∫ x, -F x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ =
        -∫ x, F x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := by
      rw [← integral_neg]
      congr 1
      funext x
      ring
    rw [i1, i2] at hC2
    have j1 : ∫ x, F x * ((r₁ - r₂) * β x) *
          Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ =
        (r₁ - r₂) * ∫ x, F x * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := by
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    have j2 : ∫ x, (r₁ - r₂) * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ =
        (r₁ - r₂) * ∫ x, β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := by
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    rw [j1, j2]
    set N : ℝ := ∫ x, Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ
    set A : ℝ := ∫ x, F x * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ
    set Fe : ℝ := ∫ x, F x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ
    set b : ℝ := ∫ x, β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ
    have hC : |N * A - Fe * b| ≤ D * B * N ^ 2 := abs_le.mpr ⟨by linarith, hC1⟩
    calc (r₁ - r₂) * A * N - Fe * ((r₁ - r₂) * b) = (r₁ - r₂) * (N * A - Fe * b) := by ring
      _ ≤ |(r₁ - r₂) * (N * A - Fe * b)| := le_abs_self _
      _ = |r₁ - r₂| * |N * A - Fe * b| := abs_mul _ _
      _ ≤ |r₁ - r₂| * (D * B * N ^ 2) := mul_le_mul_of_nonneg_left hC (abs_nonneg _)
      _ = |r₁ - r₂| * D * B * N ^ 2 := by ring
  have hT := tilt_mean_sub_le (μ := μ) hfm hhm hFm hfb hhb hFb hcov
  have e1 : ∀ x, r₂ * β x + (r₁ - r₂) * β x = r₁ * β x := fun x ↦ by ring
  simp only [e1] at hT
  exact hT

omit [IsProbabilityMeasure μ] in
lemma integral_lin8 {f1 f2 f3 f4 f5 f6 f7 f8 : Ω → ℝ} (h1 : Integrable f1 μ)
    (h2 : Integrable f2 μ) (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) (h5 : Integrable f5 μ)
    (h6 : Integrable f6 μ) (h7 : Integrable f7 μ) (h8 : Integrable f8 μ)
    (a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
    ∫ x, (a1 * f1 x + a2 * f2 x + a3 * f3 x + a4 * f4 x) +
        (a5 * f5 x + a6 * f6 x + a7 * f7 x + a8 * f8 x) ∂μ =
      (a1 * ∫ x, f1 x ∂μ + a2 * ∫ x, f2 x ∂μ + a3 * ∫ x, f3 x ∂μ + a4 * ∫ x, f4 x ∂μ) +
        (a5 * ∫ x, f5 x ∂μ + a6 * ∫ x, f6 x ∂μ + a7 * ∫ x, f7 x ∂μ + a8 * ∫ x, f8 x ∂μ) := by
  have i12 : Integrable (fun x ↦ a1 * f1 x + a2 * f2 x) μ :=
    (h1.const_mul a1).add (h2.const_mul a2)
  have i123 : Integrable (fun x ↦ a1 * f1 x + a2 * f2 x + a3 * f3 x) μ :=
    i12.add (h3.const_mul a3)
  have i1234 : Integrable (fun x ↦ a1 * f1 x + a2 * f2 x + a3 * f3 x + a4 * f4 x) μ :=
    i123.add (h4.const_mul a4)
  have j12 : Integrable (fun x ↦ a5 * f5 x + a6 * f6 x) μ :=
    (h5.const_mul a5).add (h6.const_mul a6)
  have j123 : Integrable (fun x ↦ a5 * f5 x + a6 * f6 x + a7 * f7 x) μ :=
    j12.add (h7.const_mul a7)
  have j1234 : Integrable (fun x ↦ a5 * f5 x + a6 * f6 x + a7 * f7 x + a8 * f8 x) μ :=
    j123.add (h8.const_mul a8)
  rw [integral_add i1234 j1234, integral_lin4 h1 h2 h3 h4, integral_lin4 h5 h6 h7 h8]

/-- **A weighted two-point comparison.** -/
theorem weighted_two_point_le {F A B S e : Ω → ℝ} (hF : BM F) (hA : BM A) (hB : BM B)
    (hS : BM S) (he : BM e) (he0 : ∀ x, 0 ≤ e x) {c : ℝ}
    (hpt : ∀ x y, (F x - F y) * (A x * B y - A y * B x) ≤
      c * ((F x - F y) * (S x - S y))) :
    (∫ x, F x * A x * e x ∂μ) * (∫ x, B x * e x ∂μ) -
        (∫ x, F x * B x * e x ∂μ) * (∫ x, A x * e x ∂μ) ≤
      c * ((∫ x, F x * S x * e x ∂μ) * (∫ x, e x ∂μ) -
        (∫ x, F x * e x ∂μ) * (∫ x, S x * e x ∂μ)) := by
  have ie : Integrable e μ := he.integrable
  have iSe : Integrable (fun x ↦ S x * e x) μ := (hS.mul he).integrable
  have iFe : Integrable (fun x ↦ F x * e x) μ := (hF.mul he).integrable
  have iFSe : Integrable (fun x ↦ F x * S x * e x) μ := ((hF.mul hS).mul he).integrable
  have iBe : Integrable (fun x ↦ B x * e x) μ := (hB.mul he).integrable
  have iAe : Integrable (fun x ↦ A x * e x) μ := (hA.mul he).integrable
  have iFBe : Integrable (fun x ↦ F x * B x * e x) μ := ((hF.mul hB).mul he).integrable
  have iFAe : Integrable (fun x ↦ F x * A x * e x) μ := ((hF.mul hA).mul he).integrable
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = ∫ x, e x ∂μ := ⟨_, rfl⟩
  obtain ⟨ES, hES⟩ : ∃ ES : ℝ, ES = ∫ x, S x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨EF, hEF⟩ : ∃ EF : ℝ, EF = ∫ x, F x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨EFS, hEFS⟩ : ∃ EFS : ℝ, EFS = ∫ x, F x * S x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨EB, hEB⟩ : ∃ EB : ℝ, EB = ∫ x, B x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨EA, hEA⟩ : ∃ EA : ℝ, EA = ∫ x, A x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨EFB, hEFB⟩ : ∃ EFB : ℝ, EFB = ∫ x, F x * B x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨EFA, hEFA⟩ : ∃ EFA : ℝ, EFA = ∫ x, F x * A x * e x ∂μ := ⟨_, rfl⟩
  rw [← hE0, ← hES, ← hEF, ← hEFS, ← hEB, ← hEA, ← hEFB, ← hEFA]
  have hI : ∀ x, 0 ≤ (c * (F x * S x) * E0 + (-(c * F x)) * ES + (-(c * S x)) * EF + c * EFS) +
      ((-(F x * A x)) * EB + (F x * B x) * EA + A x * EFB + (-(B x)) * EFA) := by
    intro x
    have h0 : 0 ≤ ∫ y, (c * ((F x - F y) * (S x - S y)) -
        (F x - F y) * (A x * B y - A y * B x)) * e y ∂μ :=
      integral_nonneg fun y ↦ mul_nonneg (sub_nonneg.mpr (hpt x y)) (he0 y)
    have h1 : (fun y ↦ (c * ((F x - F y) * (S x - S y)) -
        (F x - F y) * (A x * B y - A y * B x)) * e y) = fun y ↦
        ((c * (F x * S x)) * e y + (-(c * F x)) * (S y * e y) + (-(c * S x)) * (F y * e y) +
          c * (F y * S y * e y)) +
        ((-(F x * A x)) * (B y * e y) + (F x * B x) * (A y * e y) + A x * (F y * B y * e y) +
          (-(B x)) * (F y * A y * e y)) := by
      funext y
      ring
    rw [h1, integral_lin8 ie iSe iFe iFSe iBe iAe iFBe iFAe, ← hE0, ← hES, ← hEF, ← hEFS,
      ← hEB, ← hEA, ← hEFB, ← hEFA] at h0
    linarith
  have hJ : 0 ≤ ∫ x, ((c * E0) * (F x * S x * e x) + (-(c * ES)) * (F x * e x) +
        (-(c * EF)) * (S x * e x) + (c * EFS) * e x) +
      ((-EB) * (F x * A x * e x) + EA * (F x * B x * e x) + EFB * (A x * e x) +
        (-EFA) * (B x * e x)) ∂μ := by
    refine integral_nonneg fun x ↦ ?_
    change (0 : ℝ) ≤ ((c * E0) * (F x * S x * e x) + (-(c * ES)) * (F x * e x) +
        (-(c * EF)) * (S x * e x) + (c * EFS) * e x) +
      ((-EB) * (F x * A x * e x) + EA * (F x * B x * e x) + EFB * (A x * e x) +
        (-EFA) * (B x * e x))
    have h := mul_nonneg (hI x) (he0 x)
    linarith
  rw [integral_lin8 iFSe iFe iSe ie iFAe iFBe iAe iBe, ← hE0, ← hES, ← hEF, ← hEFS,
    ← hEB, ← hEA, ← hEFB, ← hEFA] at hJ
  linarith

/-- **Removing a weight from a two-point form.**  `mF, mS, mFS` are the integrals of `F`, `S`,
`F S` against `μ`; the two hypotheses say that the weight `e` costs at most the factor `W` on the
two families of functions that occur. -/
theorem weight_transfer_two_point {F S e : Ω → ℝ} (hF : BM F) (hS : BM S) (he : BM e)
    (he0 : ∀ x, 0 ≤ e x) {W : ℝ} (hW : 0 ≤ W)
    (hT1 : ∀ x, ∫ y, (F x - F y) * (S x - S y) * e y ∂μ ≤
      W * ∫ y, (F x - F y) * (S x - S y) ∂μ)
    (hT2 : ∫ x, (F x * S x - F x * (∫ y, S y ∂μ) - S x * (∫ y, F y ∂μ) +
        ∫ y, F y * S y ∂μ) * e x ∂μ ≤
      W * ∫ x, (F x * S x - F x * (∫ y, S y ∂μ) - S x * (∫ y, F y ∂μ) +
        ∫ y, F y * S y ∂μ) ∂μ) :
    (∫ x, F x * S x * e x ∂μ) * (∫ x, e x ∂μ) - (∫ x, F x * e x ∂μ) * (∫ x, S x * e x ∂μ) ≤
      W ^ 2 * ((∫ x, F x * S x ∂μ) - (∫ x, F x ∂μ) * (∫ x, S x ∂μ)) := by
  have ie : Integrable e μ := he.integrable
  have iSe : Integrable (fun x ↦ S x * e x) μ := (hS.mul he).integrable
  have iFe : Integrable (fun x ↦ F x * e x) μ := (hF.mul he).integrable
  have iFSe : Integrable (fun x ↦ F x * S x * e x) μ := ((hF.mul hS).mul he).integrable
  have iF : Integrable F μ := hF.integrable
  have iS : Integrable S μ := hS.integrable
  have iFS : Integrable (fun x ↦ F x * S x) μ := (hF.mul hS).integrable
  have i1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = ∫ x, e x ∂μ := ⟨_, rfl⟩
  obtain ⟨ES, hES⟩ : ∃ ES : ℝ, ES = ∫ x, S x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨EF, hEF⟩ : ∃ EF : ℝ, EF = ∫ x, F x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨EFS, hEFS⟩ : ∃ EFS : ℝ, EFS = ∫ x, F x * S x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨mS, hmS⟩ : ∃ mS : ℝ, mS = ∫ x, S x ∂μ := ⟨_, rfl⟩
  obtain ⟨mF, hmF⟩ : ∃ mF : ℝ, mF = ∫ x, F x ∂μ := ⟨_, rfl⟩
  obtain ⟨mFS, hmFS⟩ : ∃ mFS : ℝ, mFS = ∫ x, F x * S x ∂μ := ⟨_, rfl⟩
  have h1c : ∫ _x : Ω, (1 : ℝ) ∂μ = 1 := by simp
  rw [← hE0, ← hES, ← hEF, ← hEFS, ← hmS, ← hmF, ← hmFS]
  rw [← hmS, ← hmF, ← hmFS] at hT2
  -- the inner integrals
  have hin : ∀ x, (F x * S x) * E0 + (-(F x)) * ES + (-(S x)) * EF + 1 * EFS ≤
      W * (F x * S x - F x * mS - S x * mF + mFS) := by
    intro x
    have h := hT1 x
    have e1 : (fun y ↦ (F x - F y) * (S x - S y) * e y) = fun y ↦
        (F x * S x) * e y + (-(F x)) * (S y * e y) + (-(S x)) * (F y * e y) +
          1 * (F y * S y * e y) := by
      funext y
      ring
    have e2 : (fun y ↦ (F x - F y) * (S x - S y)) = fun y ↦
        (F x * S x) * (1 : ℝ) + (-(F x)) * S y + (-(S x)) * F y + 1 * (F y * S y) := by
      funext y
      ring
    rw [e1, e2, integral_lin4 ie iSe iFe iFSe, integral_lin4 i1 iS iF iFS, h1c, ← hE0, ← hES,
      ← hEF, ← hEFS, ← hmS, ← hmF, ← hmFS] at h
    linarith
  -- integrate against the weight
  have iI3 : Integrable (fun x ↦ (F x * S x - F x * mS - S x * mF + mFS) * e x) μ :=
    ((((hF.mul hS).sub (hF.mul (BM.const mS))).sub (hS.mul (BM.const mF))).add
      (BM.const mFS)).mul he |>.integrable
  have iL : Integrable (fun x ↦ E0 * (F x * S x * e x) + (-ES) * (F x * e x) +
      (-EF) * (S x * e x) + EFS * e x) μ :=
    (((iFSe.const_mul E0).add (iFe.const_mul (-ES))).add (iSe.const_mul (-EF))).add
      (ie.const_mul EFS)
  have hout : ∫ x, E0 * (F x * S x * e x) + (-ES) * (F x * e x) + (-EF) * (S x * e x) +
      EFS * e x ∂μ ≤ ∫ x, W * ((F x * S x - F x * mS - S x * mF + mFS) * e x) ∂μ := by
    refine integral_mono iL (iI3.const_mul W) fun x ↦ ?_
    change E0 * (F x * S x * e x) + (-ES) * (F x * e x) + (-EF) * (S x * e x) + EFS * e x ≤
      W * ((F x * S x - F x * mS - S x * mF + mFS) * e x)
    have h := mul_le_mul_of_nonneg_right (hin x) (he0 x)
    linarith
  rw [integral_lin4 iFSe iFe iSe ie, integral_const_mul, ← hE0, ← hES, ← hEF, ← hEFS] at hout
  have h2 := mul_le_mul_of_nonneg_left hT2 hW
  have e3 : (fun x ↦ F x * S x - F x * mS - S x * mF + mFS) = fun x ↦
      1 * (F x * S x) + (-mS) * F x + (-mF) * S x + mFS * (1 : ℝ) := by
    funext x
    ring
  rw [e3, integral_lin4 iFS iF iS i1, h1c, ← hmS, ← hmF, ← hmFS] at h2
  nlinarith [h2, hout]

end Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
