/-
  Aperanton/ConjugateSlotPolar.lean -- THE CONJUGATE SLOT OF AN INNER PRODUCT, AND THE POLAR
  COORDINATES OF A COMPLEX POINT BY TWO LOGARITHMS.  NO DATUM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 55
  (staked alone, `f801a968ee`, before any line of this file), rows D1 and D2.  No datum, no family
  and no field theory in this file.

  What is proved.
   D1  `hasDerivAt_inner_conj`: `K` a complex inner product space, `F` with the derivative `F'` at
       `conj y₀`, `b` with the derivative `b'` at `y₀`.  Then `y ↦ ⟪F (conj y), b y⟫` has the
       derivative `⟪F', b y₀⟫ + ⟪F (conj y₀), b'⟫` at `y₀`.
   D2  For `τ > 0` and `|Im y| < τ`, with `zp τ y = τ + i y`, `zm τ y = τ - i y`,
       `rhoC τ y = exp((log z₊ + log z₋)/2)`, `thetaC τ y = -i (log z₊ - log z₋)/2`:
       `differentiableAt_rhoC`, `differentiableAt_thetaC`; `rhoC_re_pos` (`Re ρ > 0`);
       `abs_thetaC_re_le` (`|Re θ| ≤ |Re y| / (τ - |Im y|)`).
       At a real `u`: `rhoC_ofReal` (`ρ = ‖τ + i u‖`), `thetaC_ofReal` (`θ = arg (τ + i u)`),
       `norm_zp_cos_sin` (`ρ cos θ = τ`, `ρ sin θ = u`), `abs_arg_zp_ofReal_le`.
       At `y = i s`, `|s| < τ`: `rhoC_mul_I` (`ρ = √(τ² - s²)`), `thetaC_mul_I` (`θ = i χ`),
       `thetaC_conj_mul_I` (`θ (conj y) = -i χ`), `χ = chiR τ s = (ln(τ + s) - ln(τ - s))/2`.
       `rhombus τ T = {y : |Im y| < τ, |Re y| < (τ - |Im y|) T}`: `rhombus_conj`,
       `abs_thetaC_re_lt` (`|Re θ| < T` on it), `isOpen_rhombus`.

  Classical.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology
open scoped ComplexConjugate

namespace Aperanton.PolarPoint

noncomputable section

/-! ## D1. The conjugate slot -/

section Slot

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- **D1: THE CONJUGATE SLOT.**  If `F` has the derivative `F'` at `conj y₀` and `b` has the
derivative `b'` at `y₀`, then `y ↦ ⟪F (conj y), b y⟫` has the derivative
`⟪F', b y₀⟫ + ⟪F (conj y₀), b'⟫` at `y₀`. -/
theorem hasDerivAt_inner_conj {F b : ℂ → K} {F' b' : K} {y₀ : ℂ}
    (hF : HasDerivAt F F' (conj y₀)) (hb : HasDerivAt b b' y₀) :
    HasDerivAt (fun y : ℂ ↦ inner ℂ (F (conj y)) (b y))
      (inner ℂ F' (b y₀) + inner ℂ (F (conj y₀)) b') y₀ := by
  have hF1 : HasFDerivAt F
      ((ContinuousLinearMap.toSpanSingleton ℂ F').restrictScalars ℝ) (conj y₀) :=
    hF.hasFDerivAt.restrictScalars ℝ
  have hc : HasFDerivAt (fun y : ℂ ↦ conj y) (Complex.conjCLE : ℂ →L[ℝ] ℂ) y₀ :=
    Complex.conjCLE.hasFDerivAt
  have hFc : HasFDerivAt (fun y : ℂ ↦ F (conj y))
      (((ContinuousLinearMap.toSpanSingleton ℂ F').restrictScalars ℝ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)) y₀ := hF1.comp y₀ hc
  have hb1 : HasFDerivAt b
      ((ContinuousLinearMap.toSpanSingleton ℂ b').restrictScalars ℝ) y₀ :=
    hb.hasFDerivAt.restrictScalars ℝ
  have hin := hFc.inner ℂ hb1
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_restrictScalars ℝ hin ?_
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, fderivInnerCLM_apply, Complex.conjCLE_apply, inner_smul_left,
    inner_smul_right, smul_eq_mul, Complex.conj_conj]
  ring

/-- D1, as differentiability. -/
theorem differentiableAt_inner_conj {F b : ℂ → K} {y₀ : ℂ}
    (hF : DifferentiableAt ℂ F (conj y₀)) (hb : DifferentiableAt ℂ b y₀) :
    DifferentiableAt ℂ (fun y : ℂ ↦ inner ℂ (F (conj y)) (b y)) y₀ :=
  (hasDerivAt_inner_conj hF.hasDerivAt hb.hasDerivAt).differentiableAt

end Slot

/-! ## D2. The two points and their real parts -/

/-- `z₊ = τ + i y`. -/
def zp (τ : ℝ) (y : ℂ) : ℂ := (τ : ℂ) + Complex.I * y

/-- `z₋ = τ - i y`. -/
def zm (τ : ℝ) (y : ℂ) : ℂ := (τ : ℂ) - Complex.I * y

lemma zp_re (τ : ℝ) (y : ℂ) : (zp τ y).re = τ - y.im := by
  unfold zp
  rw [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re]
  ring

lemma zp_im (τ : ℝ) (y : ℂ) : (zp τ y).im = y.re := by
  unfold zp
  rw [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, zero_add]

lemma zm_re (τ : ℝ) (y : ℂ) : (zm τ y).re = τ + y.im := by
  unfold zm
  rw [Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re]
  ring

lemma zm_im (τ : ℝ) (y : ℂ) : (zm τ y).im = -y.re := by
  unfold zm
  rw [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, zero_sub]

lemma zp_re_pos {τ : ℝ} {y : ℂ} (hy : |y.im| < τ) : 0 < (zp τ y).re := by
  rw [zp_re]
  linarith [le_abs_self y.im]

lemma zm_re_pos {τ : ℝ} {y : ℂ} (hy : |y.im| < τ) : 0 < (zm τ y).re := by
  rw [zm_re]
  linarith [neg_abs_le y.im]

/-- The radius: `ρ = exp((log z₊ + log z₋)/2)`. -/
def rhoC (τ : ℝ) (y : ℂ) : ℂ :=
  Complex.exp (((1 / 2 : ℝ) : ℂ) * (Complex.log (zp τ y) + Complex.log (zm τ y)))

/-- The angle: `θ = -i (log z₊ - log z₋)/2`. -/
def thetaC (τ : ℝ) (y : ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (-(Complex.I * (Complex.log (zp τ y) - Complex.log (zm τ y))))

lemma differentiableAt_zp (τ : ℝ) (y : ℂ) : DifferentiableAt ℂ (zp τ) y := by
  show DifferentiableAt ℂ (fun y : ℂ ↦ (τ : ℂ) + Complex.I * y) y
  exact (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)

lemma differentiableAt_zm (τ : ℝ) (y : ℂ) : DifferentiableAt ℂ (zm τ) y := by
  show DifferentiableAt ℂ (fun y : ℂ ↦ (τ : ℂ) - Complex.I * y) y
  exact (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)

lemma differentiableAt_log_zp {τ : ℝ} {y : ℂ} (hy : |y.im| < τ) :
    DifferentiableAt ℂ (fun y : ℂ ↦ Complex.log (zp τ y)) y :=
  (differentiableAt_zp τ y).clog (Complex.mem_slitPlane_iff.mpr (Or.inl (zp_re_pos hy)))

lemma differentiableAt_log_zm {τ : ℝ} {y : ℂ} (hy : |y.im| < τ) :
    DifferentiableAt ℂ (fun y : ℂ ↦ Complex.log (zm τ y)) y :=
  (differentiableAt_zm τ y).clog (Complex.mem_slitPlane_iff.mpr (Or.inl (zm_re_pos hy)))

/-- **D2: THE RADIUS IS DIFFERENTIABLE.** -/
theorem differentiableAt_rhoC {τ : ℝ} {y : ℂ} (hy : |y.im| < τ) :
    DifferentiableAt ℂ (rhoC τ) y := by
  show DifferentiableAt ℂ (fun y : ℂ ↦ Complex.exp (((1 / 2 : ℝ) : ℂ) *
    (Complex.log (zp τ y) + Complex.log (zm τ y)))) y
  exact ((differentiableAt_const _).mul
    ((differentiableAt_log_zp hy).add (differentiableAt_log_zm hy))).cexp

/-- **D2: THE ANGLE IS DIFFERENTIABLE.** -/
theorem differentiableAt_thetaC {τ : ℝ} {y : ℂ} (hy : |y.im| < τ) :
    DifferentiableAt ℂ (thetaC τ) y := by
  show DifferentiableAt ℂ (fun y : ℂ ↦ ((1 / 2 : ℝ) : ℂ) *
    (-(Complex.I * (Complex.log (zp τ y) - Complex.log (zm τ y))))) y
  exact (differentiableAt_const _).mul
    ((differentiableAt_const _).mul
      ((differentiableAt_log_zp hy).sub (differentiableAt_log_zm hy))).neg

/-! ## The argument of a point of the right half-plane -/

lemma abs_arg_lt {z : ℂ} (hz : 0 < z.re) : |z.arg| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)

/-- For `Re z > 0`: `|arg z| ≤ |Im z| / Re z`. -/
lemma abs_arg_le_div {z : ℂ} (hz : 0 < z.re) : |z.arg| ≤ |z.im| / z.re := by
  have hlt := abs_arg_lt hz
  have htan := Complex.tan_arg z
  rcases le_total 0 z.arg with h | h
  · rcases h.eq_or_lt with h0 | hpos
    · rw [← h0, abs_zero]
      exact div_nonneg (abs_nonneg _) hz.le
    · rw [abs_of_pos hpos] at hlt
      have h1 := Real.lt_tan hpos hlt
      rw [htan] at h1
      have h2 := (lt_div_iff₀ hz).mp h1
      rw [abs_of_pos hpos, le_div_iff₀ hz]
      linarith [le_abs_self z.im]
  · rcases h.eq_or_lt with h0 | hneg
    · rw [h0, abs_zero]
      exact div_nonneg (abs_nonneg _) hz.le
    · have hpos : 0 < -z.arg := neg_pos.mpr hneg
      rw [abs_of_neg hneg] at hlt
      have h1 := Real.lt_tan hpos hlt
      rw [Real.tan_neg, htan, ← neg_div] at h1
      have h2 := (lt_div_iff₀ hz).mp h1
      rw [abs_of_neg hneg, le_div_iff₀ hz]
      linarith [neg_le_abs z.im]

lemma div_le_div_left' {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hcb : c ≤ b) : a / b ≤ a / c := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  rw [div_le_div_iff₀ hb hc]
  exact mul_le_mul_of_nonneg_left hcb ha

/-! ## The real parts of the radius and the angle -/

/-- **D2: THE RADIUS HAS A POSITIVE REAL PART.** -/
theorem rhoC_re_pos {τ : ℝ} {y : ℂ} (hy : |y.im| < τ) : 0 < (rhoC τ y).re := by
  unfold rhoC
  rw [Complex.exp_re, Complex.im_ofReal_mul, Complex.add_im, Complex.log_im, Complex.log_im]
  obtain ⟨p1, p2⟩ := abs_lt.mp (abs_arg_lt (zp_re_pos hy))
  obtain ⟨m1, m2⟩ := abs_lt.mp (abs_arg_lt (zm_re_pos hy))
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

lemma thetaC_re (τ : ℝ) (y : ℂ) :
    (thetaC τ y).re = (1 / 2) * ((zp τ y).arg - (zm τ y).arg) := by
  unfold thetaC
  rw [Complex.re_ofReal_mul, Complex.neg_re, Complex.I_mul_re, Complex.sub_im, Complex.log_im,
    Complex.log_im, neg_neg]

/-- **D2: THE REAL PART OF THE ANGLE.** `|Re θ| ≤ |Re y| / (τ - |Im y|)`. -/
theorem abs_thetaC_re_le {τ : ℝ} {y : ℂ} (hy : |y.im| < τ) :
    |(thetaC τ y).re| ≤ |y.re| / (τ - |y.im|) := by
  have hpos : 0 < τ - |y.im| := sub_pos.mpr hy
  have h1 := abs_arg_le_div (zp_re_pos hy)
  have h2 := abs_arg_le_div (zm_re_pos hy)
  rw [zp_im, zp_re] at h1
  rw [zm_im, zm_re, abs_neg] at h2
  have h1' : |(zp τ y).arg| ≤ |y.re| / (τ - |y.im|) :=
    h1.trans (div_le_div_left' (abs_nonneg _) hpos (by linarith [le_abs_self y.im]))
  have h2' : |(zm τ y).arg| ≤ |y.re| / (τ - |y.im|) :=
    h2.trans (div_le_div_left' (abs_nonneg _) hpos (by linarith [neg_abs_le y.im]))
  obtain ⟨a1, a2⟩ := abs_le.mp h1'
  obtain ⟨b1, b2⟩ := abs_le.mp h2'
  rw [thetaC_re, abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ## At a real point -/

lemma zm_ofReal (τ u : ℝ) : zm τ (u : ℂ) = conj (zp τ (u : ℂ)) := by
  unfold zm zp
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma zp_ofReal_re_pos {τ : ℝ} (hτ : 0 < τ) (u : ℝ) : 0 < (zp τ (u : ℂ)).re := by
  rw [zp_re, Complex.ofReal_im, sub_zero]
  exact hτ

lemma log_zm_ofReal {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    Complex.log (zm τ (u : ℂ)) = conj (Complex.log (zp τ (u : ℂ))) := by
  rw [zm_ofReal]
  refine Complex.log_conj _ fun hπ ↦ ?_
  have h := abs_arg_lt (zp_ofReal_re_pos hτ u)
  rw [hπ, abs_of_pos Real.pi_pos] at h
  linarith [Real.pi_pos]

/-- **D2: AT A REAL POINT THE RADIUS IS `‖τ + i u‖`.** -/
theorem rhoC_ofReal {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    rhoC τ (u : ℂ) = ((‖zp τ (u : ℂ)‖ : ℝ) : ℂ) := by
  have hne : zp τ (u : ℂ) ≠ 0 := fun h0 ↦ by
    have h := zp_ofReal_re_pos hτ u
    rw [h0, Complex.zero_re] at h
    exact lt_irrefl _ h
  unfold rhoC
  rw [log_zm_ofReal hτ, Complex.add_conj, ← Complex.ofReal_mul, Complex.log_re,
    ← Complex.ofReal_exp]
  congr 1
  rw [show (1 / 2 : ℝ) * (2 * Real.log ‖zp τ (u : ℂ)‖) = Real.log ‖zp τ (u : ℂ)‖ by ring]
  exact Real.exp_log (norm_pos_iff.mpr hne)

/-- **D2: AT A REAL POINT THE ANGLE IS `arg (τ + i u)`.** -/
theorem thetaC_ofReal {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    thetaC τ (u : ℂ) = (((zp τ (u : ℂ)).arg : ℝ) : ℂ) := by
  unfold thetaC
  rw [log_zm_ofReal hτ, Complex.sub_conj, Complex.log_im]
  push_cast
  linear_combination (-(((zp τ (u : ℂ)).arg : ℝ) : ℂ)) * Complex.I_sq

/-- **D2: `ρ cos θ = τ` AND `ρ sin θ = u` AT A REAL POINT.** -/
theorem norm_zp_cos_sin (τ u : ℝ) :
    ‖zp τ (u : ℂ)‖ * Real.cos (zp τ (u : ℂ)).arg = τ ∧
      ‖zp τ (u : ℂ)‖ * Real.sin (zp τ (u : ℂ)).arg = u := by
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_mul_cos_arg, zp_re, Complex.ofReal_im, sub_zero]
  · rw [Complex.norm_mul_sin_arg, zp_im, Complex.ofReal_re]

/-- At a real point the angle is at most `|u| / τ`. -/
theorem abs_arg_zp_ofReal_le {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    |(zp τ (u : ℂ)).arg| ≤ |u| / τ := by
  have h := abs_arg_le_div (zp_ofReal_re_pos hτ u)
  rw [zp_im, zp_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h
  exact h

/-! ## At a point of the imaginary axis -/

lemma zp_mul_I (τ s : ℝ) : zp τ ((s : ℂ) * Complex.I) = ((τ - s : ℝ) : ℂ) := by
  unfold zp
  push_cast
  linear_combination (s : ℂ) * Complex.I_sq

lemma zm_mul_I (τ s : ℝ) : zm τ ((s : ℂ) * Complex.I) = ((τ + s : ℝ) : ℂ) := by
  unfold zm
  push_cast
  linear_combination (-(s : ℂ)) * Complex.I_sq

/-- The rapidity: `χ = (ln(τ + s) - ln(τ - s))/2`. -/
def chiR (τ s : ℝ) : ℝ := (Real.log (τ + s) - Real.log (τ - s)) / 2

/-- The proper time: `√(τ² - s²)`. -/
def rhoR (τ s : ℝ) : ℝ := Real.sqrt (τ ^ 2 - s ^ 2)

lemma rhoR_pos {τ s : ℝ} (hs : |s| < τ) : 0 < rhoR τ s := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hs
  unfold rhoR
  refine Real.sqrt_pos.mpr ?_
  nlinarith [mul_pos (show (0 : ℝ) < τ - s by linarith) (show (0 : ℝ) < τ + s by linarith)]

lemma chiR_neg (τ s : ℝ) : chiR τ (-s) = -chiR τ s := by
  unfold chiR
  rw [← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- **D2: ON THE IMAGINARY AXIS THE RADIUS IS `√(τ² - s²)`.** -/
theorem rhoC_mul_I {τ s : ℝ} (hs : |s| < τ) :
    rhoC τ ((s : ℂ) * Complex.I) = ((rhoR τ s : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hs
  have hm : 0 < τ - s := by linarith
  have hp : 0 < τ + s := by linarith
  unfold rhoC
  rw [zp_mul_I, zm_mul_I, ← Complex.ofReal_log hm.le, ← Complex.ofReal_log hp.le,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  obtain ⟨R, hR⟩ : ∃ R : ℝ,
      R = Real.exp (1 / 2 * (Real.log (τ - s) + Real.log (τ + s))) := ⟨_, rfl⟩
  have hRpos : 0 < R := by
    rw [hR]
    exact Real.exp_pos _
  have hRR : R * R = τ ^ 2 - s ^ 2 := by
    have e : 1 / 2 * (Real.log (τ - s) + Real.log (τ + s))
        + 1 / 2 * (Real.log (τ - s) + Real.log (τ + s)) =
        Real.log (τ - s) + Real.log (τ + s) := by ring
    rw [hR, ← Real.exp_add, e, Real.exp_add, Real.exp_log hm, Real.exp_log hp]
    ring
  rw [← hR]
  unfold rhoR
  rw [← hRR, Real.sqrt_mul_self hRpos.le]

/-- **D2: ON THE IMAGINARY AXIS THE ANGLE IS `i χ`.** -/
theorem thetaC_mul_I {τ s : ℝ} (hs : |s| < τ) :
    thetaC τ ((s : ℂ) * Complex.I) = Complex.I * ((chiR τ s : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hs
  have hm : 0 < τ - s := by linarith
  have hp : 0 < τ + s := by linarith
  unfold thetaC chiR
  rw [zp_mul_I, zm_mul_I, ← Complex.ofReal_log hm.le, ← Complex.ofReal_log hp.le]
  push_cast
  ring

lemma conj_mul_I (s : ℝ) : conj ((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I := by
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **D2: AT THE CONJUGATE POINT THE ANGLE IS `-i χ`.** -/
theorem thetaC_conj_mul_I {τ s : ℝ} (hs : |s| < τ) :
    thetaC τ (conj ((s : ℂ) * Complex.I)) = -(Complex.I * ((chiR τ s : ℝ) : ℂ)) := by
  rw [conj_mul_I, thetaC_mul_I (by rwa [abs_neg]), chiR_neg]
  push_cast
  ring

/-! ## The rhombus -/

/-- The rhombus of half-height `τ` and slope `T`. -/
def rhombus (τ T : ℝ) : Set ℂ := {y : ℂ | |y.im| < τ ∧ |y.re| < (τ - |y.im|) * T}

lemma rhombus_im {τ T : ℝ} {y : ℂ} (hy : y ∈ rhombus τ T) : |y.im| < τ := hy.1

lemma rhombus_conj {τ T : ℝ} {y : ℂ} (hy : y ∈ rhombus τ T) : conj y ∈ rhombus τ T := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨?_, ?_⟩
  · rw [Complex.conj_im, abs_neg]
    exact h1
  · rw [Complex.conj_re, Complex.conj_im, abs_neg]
    exact h2

lemma rhombus_neg {τ T : ℝ} {y : ℂ} (hy : y ∈ rhombus τ T) : -y ∈ rhombus τ T := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨?_, ?_⟩
  · rw [Complex.neg_im, abs_neg]
    exact h1
  · rw [Complex.neg_re, Complex.neg_im, abs_neg, abs_neg]
    exact h2

lemma ofReal_mem_rhombus {τ T : ℝ} (hτ : 0 < τ) {u : ℝ} (hu : |u| < τ * T) :
    (u : ℂ) ∈ rhombus τ T := by
  refine ⟨?_, ?_⟩
  · rw [Complex.ofReal_im, abs_zero]
    exact hτ
  · rw [Complex.ofReal_re, Complex.ofReal_im, abs_zero, sub_zero]
    exact hu

lemma abs_lt_of_ofReal_mem_rhombus {τ T : ℝ} {u : ℝ} (hu : (u : ℂ) ∈ rhombus τ T) :
    |u| < τ * T := by
  have h := hu.2
  rw [Complex.ofReal_re, Complex.ofReal_im, abs_zero, sub_zero] at h
  exact h

lemma mul_I_mem_rhombus {τ T : ℝ} (hT : 0 < T) {s : ℝ} (hs : |s| < τ) :
    (s : ℂ) * Complex.I ∈ rhombus τ T := by
  have him : ((s : ℂ) * Complex.I).im = s := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre : ((s : ℂ) * Complex.I).re = 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  refine ⟨?_, ?_⟩
  · rw [him]
    exact hs
  · rw [hre, him, abs_zero]
    exact mul_pos (sub_pos.mpr hs) hT

/-- **D2: ON THE RHOMBUS OF SLOPE `T` THE REAL PART OF THE ANGLE IS BELOW `T`.** -/
theorem abs_thetaC_re_lt {τ T : ℝ} {y : ℂ} (hy : y ∈ rhombus τ T) : |(thetaC τ y).re| < T := by
  obtain ⟨h1, h2⟩ := hy
  have hpos : 0 < τ - |y.im| := sub_pos.mpr h1
  refine lt_of_le_of_lt (abs_thetaC_re_le h1) ?_
  rw [div_lt_iff₀ hpos, mul_comm]
  exact h2

lemma isOpen_rhombus (τ T : ℝ) : IsOpen (rhombus τ T) := by
  have c1 : Continuous fun y : ℂ ↦ |y.im| := continuous_abs.comp Complex.continuous_im
  have c2 : Continuous fun y : ℂ ↦ |y.re| := continuous_abs.comp Complex.continuous_re
  show IsOpen ({y : ℂ | |y.im| < τ} ∩ {y : ℂ | |y.re| < (τ - |y.im|) * T})
  exact (isOpen_lt c1 continuous_const).inter
    (isOpen_lt c2 ((continuous_const.sub c1).mul continuous_const))

end

end Aperanton.PolarPoint

#print axioms Aperanton.PolarPoint.hasDerivAt_inner_conj
#print axioms Aperanton.PolarPoint.differentiableAt_rhoC
#print axioms Aperanton.PolarPoint.differentiableAt_thetaC
#print axioms Aperanton.PolarPoint.rhoC_re_pos
#print axioms Aperanton.PolarPoint.abs_thetaC_re_le
#print axioms Aperanton.PolarPoint.rhoC_ofReal
#print axioms Aperanton.PolarPoint.thetaC_ofReal
#print axioms Aperanton.PolarPoint.rhoC_mul_I
#print axioms Aperanton.PolarPoint.thetaC_mul_I
#print axioms Aperanton.PolarPoint.thetaC_conj_mul_I
#print axioms Aperanton.PolarPoint.abs_thetaC_re_lt
