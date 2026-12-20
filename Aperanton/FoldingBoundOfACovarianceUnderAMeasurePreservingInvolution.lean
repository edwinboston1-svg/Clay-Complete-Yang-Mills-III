/-
  Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution
  The folding bound of a covariance on a probability space with a measure-preserving
  involution `R`. For `s` odd under `R`, a weight `exp (κ s) · w` with `w ≥ 0` even and
  `κ ≥ 0`, and a test function `H` with a reflection inequality and a modulus `Λ = s + a` on
  the half `s ≥ 0`, the covariance of `H` with `s` under the weight is at most that of `Λ`
  with `s`.
-/
import Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

set_option linter.style.header false

/-!
# The folding bound of a covariance under a measure-preserving involution

## What it binds
Mathlib, and the class `BM` and `integral_lin4` of
`Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds`.

## The statement it supplies
`fold_cov_le` is applied in
`Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D` with `R` the
reflection `g ↦ -g⁻¹` of SU(2), `s` the coordinate `χ / 2`, `H` the class average of the test
function and `a` the excess of the arc over the chord plus the transverse term.

## What it proves
* `kernel_nonneg`: for `κ ≥ 0` and `|t| ≤ |u|`,
  `u sinh (κ u) cosh (κ t) - t sinh (κ t) cosh (κ u) ≥ 0`.
* `fold_cov_le`: let `R` be measurable with `R (R x) = x` and `μ` invariant under `R`; let `s`,
  `w`, `H`, `a` be bounded measurable with `s (R x) = -s x`, `w (R x) = w x`, `a (R x) = a x`,
  `w ≥ 0`; let `E = exp (κ s) · w` with `κ ≥ 0` and `∫ E > 0`. If
  `H (R x) ≥ H x - 2 s x` where `s x ≥ 0`, if `|H x - H y| ≤ |Λ x - Λ y|` where `s x ≥ 0` and
  `s y ≥ 0`, `Λ = s + a`, and if `a` is comonotone with `s` on `s ≥ 0`, then
  `∫ E · ∫ H s E - ∫ H E · ∫ s E ≤ ∫ E · ∫ Λ s E - ∫ Λ E · ∫ s E`.

## How it is proved
The covariance is symmetrised under `R`; the reflection inequality is used pointwise; the
rest is a two-point integral over the half `s ≥ 0` whose kernel is the expression of
`kernel_nonneg`.

## The domain of the theorems
Every probability measure on a measurable space with a measure-preserving involution.
-/

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

namespace Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution

/-- The kernel of the fold is nonnegative where `|t| ≤ |u|`. -/
lemma kernel_nonneg {κ u t : ℝ} (hκ : 0 ≤ κ) (h : |t| ≤ |u|) :
    0 ≤ u * Real.sinh (κ * u) * Real.cosh (κ * t) -
      t * Real.sinh (κ * t) * Real.cosh (κ * u) := by
  have ev : ∀ z : ℝ, z * Real.sinh (κ * z) = |z| * Real.sinh (κ * |z|) := by
    intro z
    rcases abs_cases z with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.sinh_neg]
      ring
  have evc : ∀ z : ℝ, Real.cosh (κ * z) = Real.cosh (κ * |z|) := by
    intro z
    rcases abs_cases z with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.cosh_neg]
  rw [ev u, ev t, evc u, evc t]
  have hU := abs_nonneg u
  have hV := abs_nonneg t
  have h1 : 0 ≤ Real.sinh (κ * |u|) := Real.sinh_nonneg_iff.mpr (mul_nonneg hκ hU)
  have h2 : 0 ≤ Real.sinh (κ * |u| - κ * |t|) :=
    Real.sinh_nonneg_iff.mpr (by linarith [mul_le_mul_of_nonneg_left h hκ])
  have h3 := Real.sinh_sub (κ * |u|) (κ * |t|)
  have h4 : 0 < Real.cosh (κ * |t|) := Real.cosh_pos _
  have key : |u| * Real.sinh (κ * |u|) * Real.cosh (κ * |t|) -
      |t| * Real.sinh (κ * |t|) * Real.cosh (κ * |u|) =
      (|u| - |t|) * (Real.sinh (κ * |u|) * Real.cosh (κ * |t|)) +
        |t| * Real.sinh (κ * |u| - κ * |t|) := by
    rw [h3]
    ring
  rw [key]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) (mul_nonneg h1 h4.le)) (mul_nonneg hV h2)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The folding lemma.** -/
theorem fold_cov_le {R : Ω → Ω} (hRm : Measurable R) (hmap : Measure.map R μ = μ)
    (hRR : ∀ x, R (R x) = x)
    {s w H a E : Ω → ℝ} (hs : BM s) (hw : BM w) (hH : BM H) (ha : BM a)
    (hsR : ∀ x, s (R x) = -s x) (hwR : ∀ x, w (R x) = w x) (haR : ∀ x, a (R x) = a x)
    (hw0 : ∀ x, 0 ≤ w x) {κ : ℝ} (hκ : 0 ≤ κ) (hE : ∀ x, E x = Real.exp (κ * s x) * w x)
    (hNpos : 0 < ∫ x, E x ∂μ)
    (hrefl : ∀ x, 0 ≤ s x → H x - 2 * s x ≤ H (R x))
    (hmod : ∀ x y, 0 ≤ s x → 0 ≤ s y → |H x - H y| ≤ |(s x + a x) - (s y + a y)|)
    (hcomon : ∀ x y, 0 ≤ s x → 0 ≤ s y → 0 ≤ (a x - a y) * (s x - s y)) :
    (∫ x, E x ∂μ) * (∫ x, H x * s x * E x ∂μ) - (∫ x, H x * E x ∂μ) * (∫ x, s x * E x ∂μ) ≤
      (∫ x, E x ∂μ) * (∫ x, (s x + a x) * s x * E x ∂μ) -
        (∫ x, (s x + a x) * E x ∂μ) * (∫ x, s x * E x ∂μ) := by
  classical
  have hEbm : BM E := by
    have h : E = fun x ↦ Real.exp (κ * s x) * w x := funext hE
    rw [h]
    exact ((hs.const_mul κ).exp).mul hw
  have E0 : ∀ x, 0 ≤ E x := fun x ↦ by
    rw [hE x]
    exact mul_nonneg (Real.exp_pos _).le (hw0 x)
  have ER : ∀ x, E (R x) = Real.exp (-(κ * s x)) * w x := fun x ↦ by
    rw [hE (R x), hsR x, hwR x, mul_neg]
  have hcomp : ∀ {F : Ω → ℝ}, BM F → ∫ x, F (R x) ∂μ = ∫ x, F x ∂μ := by
    intro F hF
    have h := integral_map (μ := μ) hRm.aemeasurable (f := F)
      (by rw [hmap]; exact hF.1.aestronglyMeasurable)
    rw [hmap] at h
    exact h.symm
  have hsE : BM (fun x ↦ s x * E x) := hs.mul hEbm
  -- the mean of `s` is nonnegative
  have hM1 : 0 ≤ ∫ x, s x * E x ∂μ := by
    have h1 : ∫ x, s (R x) * E (R x) ∂μ = ∫ x, s x * E x ∂μ := hcomp hsE
    have h2 : 0 ≤ ∫ x, (s x * E x + s (R x) * E (R x)) ∂μ := by
      refine integral_nonneg fun x ↦ ?_
      change (0 : ℝ) ≤ s x * E x + s (R x) * E (R x)
      rw [ER x, hsR x, hE x]
      have hwx := hw0 x
      have key : s x * (Real.exp (κ * s x) * w x) + -s x * (Real.exp (-(κ * s x)) * w x) =
          (s x * (Real.exp (κ * s x) - Real.exp (-(κ * s x)))) * w x := by ring
      rw [key]
      refine mul_nonneg ?_ hwx
      rcases le_total 0 (s x) with h | h
      · have h3 : Real.exp (-(κ * s x)) ≤ Real.exp (κ * s x) :=
          Real.exp_le_exp.mpr (by linarith [mul_nonneg hκ h])
        exact mul_nonneg h (sub_nonneg.mpr h3)
      · have h3 : Real.exp (κ * s x) ≤ Real.exp (-(κ * s x)) :=
          Real.exp_le_exp.mpr (by linarith [mul_nonneg hκ (neg_nonneg.mpr h)])
        exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr h3)
    rw [integral_add hsE.integrable (hsE.comp hRm).integrable, h1] at h2
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ x, E x ∂μ := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = ∫ x, s x * E x ∂μ := ⟨_, rfl⟩
  rw [← hN] at hNpos
  rw [← hM₁] at hM1
  rw [← hN, ← hM₁]
  -- the auxiliary functions
  obtain ⟨φ, hφ'⟩ : ∃ φ : Ω → ℝ, φ = fun x ↦ N * s x - M₁ := ⟨_, rfl⟩
  have hφ : ∀ x, φ x = N * s x - M₁ := fun x ↦ by rw [hφ']
  have hφbm : BM φ := by
    rw [hφ']
    exact (hs.const_mul N).sub (BM.const M₁)
  obtain ⟨G, hG'⟩ : ∃ G : Ω → ℝ, G = fun x ↦ s x + a x - H x := ⟨_, rfl⟩
  have hG : ∀ x, G x = s x + a x - H x := fun x ↦ by rw [hG']
  have hGbm : BM G := by
    rw [hG']
    exact (hs.add ha).sub hH
  have hφEbm : BM (fun x ↦ φ x * E x) := hφbm.mul hEbm
  obtain ⟨Fn, hFn'⟩ : ∃ Fn : Ω → ℝ, Fn = fun x ↦ G x * (φ x * E x) := ⟨_, rfl⟩
  have hFn : ∀ x, Fn x = G x * (φ x * E x) := fun x ↦ by rw [hFn']
  have hFnbm : BM Fn := by
    rw [hFn']
    exact hGbm.mul hφEbm
  obtain ⟨Q, hQ'⟩ : ∃ Q : Ω → ℝ, Q = fun x ↦ φ x * E x + φ (R x) * E (R x) := ⟨_, rfl⟩
  have hQ : ∀ x, Q x = φ x * E x + φ (R x) * E (R x) := fun x ↦ by rw [hQ']
  have hQbm : BM Q := by
    rw [hQ']
    exact hφEbm.add (hφEbm.comp hRm)
  obtain ⟨c, hc'⟩ : ∃ c : Ω → ℝ, c = fun x ↦ 1 / 2 * (E x + E (R x)) := ⟨_, rfl⟩
  have hc : ∀ x, c x = 1 / 2 * (E x + E (R x)) := fun x ↦ by rw [hc']
  have hcbm : BM c := by
    rw [hc']
    exact (hEbm.add (hEbm.comp hRm)).const_mul _
  obtain ⟨rep, hrep'⟩ : ∃ rep : Ω → Ω, rep = fun x ↦ if 0 ≤ s x then x else R x := ⟨_, rfl⟩
  have hrepm : Measurable rep := by
    rw [hrep']
    exact Measurable.ite (measurableSet_le measurable_const hs.1) measurable_id hRm
  have hrep_pos : ∀ x, 0 ≤ s x → rep x = x := fun x h ↦ by
    simp only [hrep', h, ↓reduceIte]
  have hrep_neg : ∀ x, ¬ 0 ≤ s x → rep x = R x := fun x h ↦ by
    simp only [hrep', h, ↓reduceIte]
  have hrep_s : ∀ x, s (rep x) = |s x| := fun x ↦ by
    by_cases h : 0 ≤ s x
    · rw [hrep_pos x h, abs_of_nonneg h]
    · rw [hrep_neg x h, hsR x, abs_of_neg (not_le.mp h)]
  obtain ⟨Gp, hGp'⟩ : ∃ Gp : Ω → ℝ, Gp = fun x ↦ G (rep x) := ⟨_, rfl⟩
  have hGp : ∀ x, Gp x = G (rep x) := fun x ↦ by rw [hGp']
  have hGpbm : BM Gp := by
    rw [hGp']
    exact hGbm.comp hrepm
  have hGpc : BM (fun x ↦ Gp x * c x) := hGpbm.mul hcbm
  have hGpQ : BM (fun x ↦ Gp x * Q x) := hGpbm.mul hQbm
  -- the two monotonicity facts of `G`
  have g1 : ∀ x, 0 ≤ s x → G (R x) ≤ G x := fun x h ↦ by
    rw [hG (R x), hG x, hsR x, haR x]
    linarith [hrefl x h]
  have g2 : ∀ p q, 0 ≤ s p → 0 ≤ s q → s q < s p → G q ≤ G p := fun p q hp hq hlt ↦ by
    have ha0 : 0 ≤ a p - a q := nonneg_of_mul_nonneg_left (hcomon p q hp hq) (sub_pos.mpr hlt)
    have hpos : 0 ≤ s p + a p - (s q + a q) := by linarith
    have h1 := hmod p q hp hq
    rw [abs_of_nonneg hpos] at h1
    have h2 := le_trans (le_abs_self _) h1
    rw [hG p, hG q]
    linarith
  have hGp_mono : ∀ x y, |s x| < |s y| → Gp x ≤ Gp y := fun x y h ↦ by
    rw [hGp x, hGp y]
    refine g2 (rep y) (rep x) ?_ ?_ ?_
    · rw [hrep_s y]
      exact abs_nonneg _
    · rw [hrep_s x]
      exact abs_nonneg _
    · rw [hrep_s x, hrep_s y]
      exact h
  -- the kernel
  have hQc : ∀ x y, Q x * c y - Q y * c x = 2 * N * (w x * w y) *
      (s x * Real.sinh (κ * s x) * Real.cosh (κ * s y) -
        s y * Real.sinh (κ * s y) * Real.cosh (κ * s x)) := by
    intro x y
    rw [hQ x, hQ y, hc x, hc y, hφ x, hφ y, hφ (R x), hφ (R y), hsR x, hsR y, ER x, ER y, hE x,
      hE y, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
    ring
  have htp : ∀ x y, 0 ≤ (Gp x - Gp y) * (Q x * c y - Q y * c x) := by
    intro x y
    rw [hQc x y]
    have hww : 0 ≤ 2 * N * (w x * w y) :=
      mul_nonneg (mul_nonneg (by norm_num) hNpos.le) (mul_nonneg (hw0 x) (hw0 y))
    rcases lt_trichotomy (|s x|) (|s y|) with h | h | h
    · have hk := kernel_nonneg hκ h.le
      have hg := hGp_mono x y h
      have e : (Gp x - Gp y) * (2 * N * (w x * w y) *
          (s x * Real.sinh (κ * s x) * Real.cosh (κ * s y) -
            s y * Real.sinh (κ * s y) * Real.cosh (κ * s x))) =
          2 * N * (w x * w y) * ((Gp y - Gp x) *
            (s y * Real.sinh (κ * s y) * Real.cosh (κ * s x) -
              s x * Real.sinh (κ * s x) * Real.cosh (κ * s y))) := by ring
      rw [e]
      exact mul_nonneg hww (mul_nonneg (sub_nonneg.mpr hg) hk)
    · have hk1 := kernel_nonneg hκ h.le
      have hk2 := kernel_nonneg hκ h.ge
      have e : s x * Real.sinh (κ * s x) * Real.cosh (κ * s y) -
          s y * Real.sinh (κ * s y) * Real.cosh (κ * s x) = 0 := by linarith
      rw [e]
      simp
    · have hk := kernel_nonneg hκ h.le
      have hg := hGp_mono y x h
      exact mul_nonneg (sub_nonneg.mpr hg) (mul_nonneg hww hk)
  -- the integrals of `φ E`, `Q`, `c`
  have hφE_int : ∫ x, φ x * E x ∂μ = 0 := by
    have h1 : (fun x ↦ φ x * E x) = fun x ↦
        N * (s x * E x) + (-M₁) * E x + 0 * E x + 0 * E x := by
      funext x
      rw [hφ x]
      ring
    rw [h1, integral_lin4 hsE.integrable hEbm.integrable hEbm.integrable hEbm.integrable,
      ← hN, ← hM₁]
    ring
  have hQ_int : ∫ x, Q x ∂μ = 0 := by
    have h2 : ∫ x, φ (R x) * E (R x) ∂μ = ∫ x, φ x * E x ∂μ := hcomp hφEbm
    rw [hQ', integral_add hφEbm.integrable (hφEbm.comp hRm).integrable, h2, hφE_int]
    ring
  have hc_int : ∫ x, c x ∂μ = N := by
    have h2 : ∫ x, E (R x) ∂μ = ∫ x, E x ∂μ := hcomp hEbm
    rw [hc', integral_const_mul, integral_add hEbm.integrable (hEbm.comp hRm).integrable, h2,
      ← hN]
    ring
  obtain ⟨CGc, hCGc⟩ : ∃ CGc : ℝ, CGc = ∫ x, Gp x * c x ∂μ := ⟨_, rfl⟩
  obtain ⟨CGQ, hCGQ⟩ : ∃ CGQ : ℝ, CGQ = ∫ x, Gp x * Q x ∂μ := ⟨_, rfl⟩
  -- the two-point positivity, by an iterated integral
  have hI : ∀ x, 0 ≤ (Gp x * Q x) * N + (-Q x) * CGc + c x * CGQ := by
    intro x
    have h0 : 0 ≤ ∫ y, (Gp x - Gp y) * (Q x * c y - Q y * c x) ∂μ :=
      integral_nonneg fun y ↦ htp x y
    have h1 : (fun y ↦ (Gp x - Gp y) * (Q x * c y - Q y * c x)) = fun y ↦
        (Gp x * Q x) * c y + (-(Gp x * c x)) * Q y + (-Q x) * (Gp y * c y) +
          c x * (Gp y * Q y) := by
      funext y
      ring
    rw [h1, integral_lin4 hcbm.integrable hQbm.integrable hGpc.integrable hGpQ.integrable,
      hc_int, hQ_int, ← hCGc, ← hCGQ] at h0
    linarith
  have hJ : 0 ≤ ∫ x, (N * (Gp x * Q x) + (-CGc) * Q x + CGQ * c x + 0 * c x) ∂μ := by
    refine integral_nonneg fun x ↦ ?_
    change (0 : ℝ) ≤ N * (Gp x * Q x) + (-CGc) * Q x + CGQ * c x + 0 * c x
    linarith [hI x]
  rw [integral_lin4 hGpQ.integrable hQbm.integrable hcbm.integrable hcbm.integrable, hQ_int,
    hc_int, ← hCGQ] at hJ
  have hCGQ0 : 0 ≤ CGQ := by
    have h : 0 ≤ N * CGQ := by linarith
    exact nonneg_of_mul_nonneg_right h hNpos
  -- the reflection step, pointwise
  have hstepB : ∀ x, Gp x * Q x ≤ Fn x + Fn (R x) := by
    intro x
    rw [hQ x, hFn x, hFn (R x), hGp x]
    by_cases h : 0 ≤ s x
    · rw [hrep_pos x h]
      have h1 := g1 x h
      have h2 : φ (R x) * E (R x) ≤ 0 := by
        rw [hφ (R x), hsR x]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonneg hNpos.le h]) (E0 (R x))
      have h3 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) h2
      linarith
    · rw [hrep_neg x h]
      have hneg : s x < 0 := not_le.mp h
      have h1 : G x ≤ G (R x) := by
        have h4 := g1 (R x) (by rw [hsR x]; linarith)
        rwa [hRR x] at h4
      have h2 : φ x * E x ≤ 0 := by
        rw [hφ x]
        exact mul_nonpos_of_nonpos_of_nonneg
          (by linarith [mul_nonneg hNpos.le (neg_nonneg.mpr hneg.le)]) (E0 x)
      have h3 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) h2
      linarith
  have hFnR : ∫ x, Fn (R x) ∂μ = ∫ x, Fn x ∂μ := hcomp hFnbm
  have hB : ∫ x, Gp x * Q x ∂μ ≤ ∫ x, (Fn x + Fn (R x)) ∂μ :=
    integral_mono hGpQ.integrable (hFnbm.add (hFnbm.comp hRm)).integrable hstepB
  rw [integral_add hFnbm.integrable (hFnbm.comp hRm).integrable, hFnR, ← hCGQ] at hB
  have hFn0 : 0 ≤ ∫ x, Fn x ∂μ := by linarith
  have hFn_int : ∫ x, Fn x ∂μ =
      N * (∫ x, (s x + a x) * s x * E x ∂μ) + (-M₁) * (∫ x, (s x + a x) * E x ∂μ) +
        (-N) * (∫ x, H x * s x * E x ∂μ) + M₁ * (∫ x, H x * E x ∂μ) := by
    have h1 : Fn = fun x ↦ N * ((s x + a x) * s x * E x) + (-M₁) * ((s x + a x) * E x) +
        (-N) * (H x * s x * E x) + M₁ * (H x * E x) := by
      funext x
      rw [hFn x, hG x, hφ x]
      ring
    rw [h1, integral_lin4 (((hs.add ha).mul hs).mul hEbm).integrable
      ((hs.add ha).mul hEbm).integrable ((hH.mul hs).mul hEbm).integrable
      (hH.mul hEbm).integrable]
  rw [hFn_int] at hFn0
  linarith

end Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution
