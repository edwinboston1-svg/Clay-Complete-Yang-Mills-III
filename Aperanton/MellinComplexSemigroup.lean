/-
  Aperanton/MellinComplexSemigroup.lean -- THE SEMIGROUP AT A COMPLEX TIME, ON A VECTOR: ITS
  CONSTANT, ITS DIFFERENTIABILITY JOINTLY WITH A WORD, AND THE WORD THAT BEGINS WITH THE UNIT
  LETTER.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51
  (staked alone, `d370e269ee`, before any line of this file was run), row T4 of 51.3.  It is the
  second step of the node T of the wall W0.  No datum, no family of a field theory and no lattice
  in this file.

  `melE T ζ x = e^{ζ} • ∫ invKer p ζ • mel T p x dp`, for `Re ζ > 0`: the semigroup at the complex
  time `ζ`, on the vector `x`.  `cE ζ = 2 e^{Re ζ} (1/Re ζ + ‖ζ‖/(Re ζ)²)`.

  What is proved, for a symmetric contraction semigroup `T`.
   T4  `melE_ofReal`: `melE T t x = T t x` for `t > 0`.
       `melE_add`, `melE_smul`: it is linear in the vector.
       `norm_melE_le`: `‖melE T ζ x‖ ≤ cE ζ · ‖x‖`.  Its ground: `integral_expWt_one`,
       `∫ (1 + |p|) e^{-δ|p|} dp = 2/δ + 2/δ²`.
       `differentiableOn_melE_tail`: for `g` differentiable on `halfN r`, the function
       `ζ ↦ melE T (ζ 0) (g (tail ζ))` is differentiable over `ℂ` on `halfN (r + 1)`;
       `differentiableOn_melE`: `ζ ↦ melE T ζ x` is differentiable on `Re ζ > 0`.
       `melE_add_real`: `melE T (ζ + s) x = melE T ζ (T s x)` for `s > 0`.
       `WordSystem.cw_cons_unit`: for a unit letter `e`,
       `cw (e, a') ζ = melE T (ζ 0) (cw a' (tail ζ))` on `halfN (r + 1)`.

  Classical (the Mellin inversion; differentiation under the integral; the identity theorem).
  `W = 0`; the claim is the build.  NOT proved here: the rows T5 to T10 of 51.3, any statement
  about a family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinComplexWords

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace Aperanton.MellinGap

noncomputable section

/-! ## The integral of the weight of order one -/

/-- `∫ |p| e^{-c|p|} dp = 2/c²`. -/
lemma integral_abs_mul_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    ∫ p : ℝ, |p| * Real.exp (-(c * |p|)) = 2 / c ^ 2 := by
  have h : ∫ p : ℝ, |p| * Real.exp (-(c * |p|)) =
      2 * ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(c * x)) :=
    integral_comp_abs (f := fun x : ℝ ↦ x * Real.exp (-(c * x)))
  have h1 : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(c * x)) = 1 / c ^ 2 := by
    have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := c) two_pos hc
    have e1 : ((2 : ℝ) - 1) = 1 := by norm_num
    rw [e1] at h2
    simp only [Real.rpow_one, Real.rpow_two, Real.Gamma_two, mul_one] at h2
    rw [h2]
    ring
  rw [h, h1]
  ring

lemma integrable_abs_mul_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ ↦ |p| * Real.exp (-(c * |p|))) := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_abs_mul_exp_neg_mul_abs hc] at h1
  have h2 : (2 : ℝ) / c ^ 2 ≠ 0 := by positivity
  exact h2 h1

/-- `∫ (1 + |p|) e^{-δ|p|} dp = 2/δ + 2/δ²`. -/
lemma integral_expWt_one {δ : ℝ} (hδ : 0 < δ) :
    ∫ p : ℝ, expWt δ 1 p = 2 / δ + 2 / δ ^ 2 := by
  have h : (fun p : ℝ ↦ expWt δ 1 p) =
      fun p ↦ Real.exp (-(δ * |p|)) + |p| * Real.exp (-(δ * |p|)) := by
    funext p
    unfold expWt
    ring
  rw [h, integral_add (integrable_exp_neg_mul_abs hδ) (integrable_abs_mul_exp_neg_mul_abs hδ),
    integral_exp_neg_mul_abs hδ, integral_abs_mul_exp_neg_mul_abs hδ]

/-! ## T4. The semigroup at a complex time, on a vector -/

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The semigroup at the complex time `ζ`, on the vector `x`. -/
def melE (T : ℝ → K →L[ℂ] K) (ζ : ℂ) (x : K) : K :=
  Complex.exp ζ • ∫ p : ℝ, invKer p ζ • mel T p x

/-- The constant of the bound of `melE`. -/
def cE (ζ : ℂ) : ℝ := 2 * Real.exp ζ.re * (1 / ζ.re + ‖ζ‖ / ζ.re ^ 2)

lemma cE_nonneg {ζ : ℂ} (hζ : 0 < ζ.re) : 0 ≤ cE ζ := by
  unfold cE
  positivity

/-- At a real time it is the semigroup. -/
theorem melE_ofReal {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T) (x : K) {t : ℝ}
    (ht : 0 < t) : melE T (t : ℂ) x = T t x := by
  unfold melE
  rw [← mel_inversion hT hS x ht, smul_smul]
  have h1 : Complex.exp (t : ℂ) * ((Real.exp (-t) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]
  rw [h1, one_smul]

theorem melE_add {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T) {ζ : ℂ}
    (hζ : 0 < ζ.re) (x y : K) : melE T ζ (x + y) = melE T ζ x + melE T ζ y := by
  have h : (fun p : ℝ ↦ invKer p ζ • mel T p (x + y)) =
      fun p ↦ invKer p ζ • mel T p x + invKer p ζ • mel T p y := by
    funext p
    rw [mel_add hT, smul_add]
  unfold melE
  rw [h, integral_add (integrable_invKer_smul_mel hT hS x hζ)
    (integrable_invKer_smul_mel hT hS y hζ), smul_add]

theorem melE_smul (T : ℝ → K →L[ℂ] K) (ζ : ℂ) (c : ℂ) (x : K) :
    melE T ζ (c • x) = c • melE T ζ x := by
  have h : (fun p : ℝ ↦ invKer p ζ • mel T p (c • x)) =
      fun p ↦ c • (invKer p ζ • mel T p x) := by
    funext p
    rw [mel_smul, smul_comm]
  unfold melE
  rw [h, integral_smul, smul_comm]

/-- **T4, the bound.** -/
theorem norm_melE_le {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T) (x : K) {ζ : ℂ}
    (hζ : 0 < ζ.re) : ‖melE T ζ x‖ ≤ cE ζ * ‖x‖ := by
  have hz0 : ζ ≠ 0 := Complex.ne_zero_of_re_pos hζ
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hz0
  have hδ : 0 < ζ.re / ‖ζ‖ := div_pos hζ hn
  have hb : Integrable (fun p : ℝ ↦ ‖ζ‖⁻¹ * expWt (ζ.re / ‖ζ‖) 1 p * ‖x‖) :=
    ((integrable_expWt hδ 1).const_mul _).mul_const _
  have h1 : ‖∫ p : ℝ, invKer p ζ • mel T p x‖ ≤
      ∫ p : ℝ, ‖ζ‖⁻¹ * expWt (ζ.re / ‖ζ‖) 1 p * ‖x‖ :=
    norm_integral_le_of_norm_le hb (Eventually.of_forall fun p ↦ by
      rw [norm_smul]
      exact mul_le_mul (norm_invKer_le p hζ) (norm_mel_le hT hS p x) (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (expWt_nonneg _ _ _)))
  have h2 : ∫ p : ℝ, ‖ζ‖⁻¹ * expWt (ζ.re / ‖ζ‖) 1 p * ‖x‖ =
      ‖ζ‖⁻¹ * (2 / (ζ.re / ‖ζ‖) + 2 / (ζ.re / ‖ζ‖) ^ 2) * ‖x‖ := by
    rw [integral_mul_const, integral_const_mul, integral_expWt_one hδ]
  have h3 : Real.exp ζ.re * (‖ζ‖⁻¹ * (2 / (ζ.re / ‖ζ‖) + 2 / (ζ.re / ‖ζ‖) ^ 2) * ‖x‖) =
      cE ζ * ‖x‖ := by
    unfold cE
    have ha : ζ.re ≠ 0 := hζ.ne'
    have hb' : ‖ζ‖ ≠ 0 := hn.ne'
    field_simp
  show ‖Complex.exp ζ • ∫ p : ℝ, invKer p ζ • mel T p x‖ ≤ cE ζ * ‖x‖
  rw [norm_smul, Complex.norm_exp, ← h3]
  exact mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Real.exp_pos _).le

/-! ## The differentiability, jointly with a function of the other gaps -/

lemma differentiableAt_invKer_apply {r : ℕ} (p : ℝ) (j : Fin r) {ζ : Fin r → ℂ}
    (hζ : 0 < (ζ j).re) :
    DifferentiableAt ℂ (fun ζ : Fin r → ℂ ↦ invKer p (ζ j)) ζ := by
  have h0 : ζ j ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hζ)
  have h1 : DifferentiableAt ℂ (fun ζ : Fin r → ℂ ↦ ζ j ^ (-1 - (p : ℂ) * Complex.I)) ζ :=
    (differentiableAt_apply (𝕜 := ℂ) j ζ).cpow (differentiableAt_const _) h0
  exact h1.const_mul ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * gam p)

lemma differentiable_tail (r : ℕ) :
    Differentiable ℂ (fun ζ : Fin (r + 1) → ℂ ↦ (Fin.tail ζ : Fin r → ℂ)) := by
  rw [differentiable_pi]
  intro j
  exact differentiable_apply (𝕜 := ℂ) j.succ

lemma tail_mem_halfN {r : ℕ} {ζ : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1)) :
    (Fin.tail ζ : Fin r → ℂ) ∈ halfN r := fun j ↦ hζ j.succ

lemma norm_tail_sub_le {r : ℕ} (ζ ζ₀ : Fin (r + 1) → ℂ) :
    ‖(Fin.tail ζ : Fin r → ℂ) - Fin.tail ζ₀‖ ≤ ‖ζ - ζ₀‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  exact norm_le_pi_norm (ζ - ζ₀) j.succ

/-- For `g` differentiable on the product of half-planes, `ζ ↦ melE T (ζ 0) (g (tail ζ))` is
differentiable on the product with one more half-plane. -/
theorem differentiableOn_melE_tail {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T)
    {r : ℕ} {g : (Fin r → ℂ) → K} (hg : DifferentiableOn ℂ g (halfN r)) :
    DifferentiableOn ℂ (fun ζ : Fin (r + 1) → ℂ ↦ melE T (ζ 0) (g (Fin.tail ζ)))
      (halfN (r + 1)) := by
  have hint : DifferentiableOn ℂ
      (fun ζ : Fin (r + 1) → ℂ ↦ ∫ p : ℝ, invKer p (ζ 0) • melL T hT p (g (Fin.tail ζ)))
      (halfN (r + 1)) := by
    refine differentiableOn_integral_pi (isOpen_halfN (r + 1))
      (F := fun (ζ : Fin (r + 1) → ℂ) (p : ℝ) ↦ invKer p (ζ 0) • melL T hT p (g (Fin.tail ζ)))
      ?_ ?_ ?_
    · intro ζ hζ
      have h0 : ζ 0 ≠ 0 := Complex.ne_zero_of_re_pos (hζ 0)
      have hc : Continuous (fun p : ℝ ↦ invKer p (ζ 0) • melL T hT p (g (Fin.tail ζ))) := by
        have h1 : (fun p : ℝ ↦ invKer p (ζ 0) • melL T hT p (g (Fin.tail ζ))) =
            fun p ↦ invKer p (ζ 0) • mel T p (g (Fin.tail ζ)) := by
          funext p
          rw [melL_apply]
        rw [h1]
        exact (continuous_invKer_left h0).smul (continuous_mel hT _)
      exact hc.aestronglyMeasurable
    · intro p ζ hζ
      have h1 : DifferentiableAt ℂ (fun ζ : Fin (r + 1) → ℂ ↦ invKer p (ζ 0)) ζ :=
        differentiableAt_invKer_apply p 0 (hζ 0)
      have h2 : DifferentiableWithinAt ℂ
          (fun ζ : Fin (r + 1) → ℂ ↦ melL T hT p (g (Fin.tail ζ))) (halfN (r + 1)) ζ :=
        ((melL T hT p).differentiable.comp_differentiableOn
          (hg.comp (differentiable_tail r).differentiableOn fun ξ hξ ↦ tail_mem_halfN hξ)) ζ hζ
      exact h1.differentiableWithinAt.smul h2
    · intro ζ₀ hζ₀
      obtain ⟨ρ, hρ, hρle⟩ :=
        exists_pos_le_of_forall_pos (r + 1) (fun j ↦ (ζ₀ j).re) hζ₀
      have hρ2 : 0 < ρ / 2 := half_pos hρ
      -- a ball around the tail on which `g` is bounded
      have hcont : ContinuousAt g (Fin.tail ζ₀) :=
        ((hg (Fin.tail ζ₀) (tail_mem_halfN hζ₀)).continuousWithinAt).continuousAt
          ((isOpen_halfN r).mem_nhds (tail_mem_halfN hζ₀))
      obtain ⟨d, hd, hdg⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
      obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (ρ / 2) (d / 2) := ⟨_, rfl⟩
      have hε0 : 0 < ε := by
        rw [hε]
        exact lt_min hρ2 (half_pos hd)
      have hερ : ε ≤ ρ / 2 := by
        rw [hε]
        exact min_le_left _ _
      have hεd : ε < d := by
        rw [hε]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd)
      obtain ⟨Rm, hRm⟩ : ∃ Rm : ℝ, Rm = ‖ζ₀‖ + ρ / 2 := ⟨_, rfl⟩
      have hRm0 : 0 < Rm := by
        rw [hRm]
        positivity
      have hre : ∀ ζ ∈ Metric.closedBall ζ₀ ε, ∀ j, ρ / 2 ≤ (ζ j).re := by
        intro ζ hζ j
        rw [Metric.mem_closedBall, dist_eq_norm] at hζ
        have h1 : ‖(ζ - ζ₀) j‖ ≤ ‖ζ - ζ₀‖ := norm_le_pi_norm (ζ - ζ₀) j
        have h2 : |((ζ - ζ₀) j).re| ≤ ‖(ζ - ζ₀) j‖ := Complex.abs_re_le_norm _
        have h3 : ((ζ - ζ₀) j).re = (ζ j).re - (ζ₀ j).re := by
          rw [Pi.sub_apply, Complex.sub_re]
        have h4 := (abs_le.mp (h2.trans (h1.trans hζ))).1
        rw [h3] at h4
        linarith [hρle j]
      have hnorm : ∀ ζ ∈ Metric.closedBall ζ₀ ε, ∀ j, ‖ζ j‖ ≤ Rm := by
        intro ζ hζ j
        rw [Metric.mem_closedBall, dist_eq_norm] at hζ
        have h1 : ‖ζ j‖ ≤ ‖ζ‖ := norm_le_pi_norm ζ j
        have h2 : ‖ζ‖ ≤ ‖ζ₀‖ + ‖ζ - ζ₀‖ := by
          have h5 := norm_add_le ζ₀ (ζ - ζ₀)
          rwa [add_sub_cancel] at h5
        rw [hRm]
        linarith
      have hsub : Metric.closedBall ζ₀ ε ⊆ halfN (r + 1) := fun ζ hζ j ↦
        lt_of_lt_of_le hρ2 (hre ζ hζ j)
      have hgb : ∀ ζ ∈ Metric.closedBall ζ₀ ε, ‖g (Fin.tail ζ)‖ ≤ ‖g (Fin.tail ζ₀)‖ + 1 := by
        intro ζ hζ
        rw [Metric.mem_closedBall, dist_eq_norm] at hζ
        have h1 : dist (Fin.tail ζ : Fin r → ℂ) (Fin.tail ζ₀) < d := by
          rw [dist_eq_norm]
          exact lt_of_le_of_lt ((norm_tail_sub_le ζ ζ₀).trans hζ) hεd
        have h2 := hdg h1
        rw [dist_eq_norm] at h2
        have h3 : ‖g (Fin.tail ζ)‖ ≤ ‖g (Fin.tail ζ₀)‖ + ‖g (Fin.tail ζ) - g (Fin.tail ζ₀)‖ := by
          have h5 := norm_add_le (g (Fin.tail ζ₀)) (g (Fin.tail ζ) - g (Fin.tail ζ₀))
          rwa [add_sub_cancel] at h5
        linarith
      refine ⟨ε, hε0, hsub, ?_⟩
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ρ / 2 / Rm := ⟨_, rfl⟩
      have hδ0 : 0 < δ := by
        rw [hδ]
        positivity
      refine ⟨fun p ↦ (ρ / 2)⁻¹ * expWt δ 1 p * (‖g (Fin.tail ζ₀)‖ + 1), ?_, ?_⟩
      · exact ((integrable_expWt hδ0 1).const_mul _).mul_const _
      · intro ζ hζ p
        have hrej := hre ζ hζ 0
        have hnj := hnorm ζ hζ 0
        have hzj : ρ / 2 ≤ ‖ζ 0‖ := hrej.trans (Complex.re_le_norm _)
        have hinv : ‖ζ 0‖⁻¹ ≤ (ρ / 2)⁻¹ := inv_anti₀ hρ2 hzj
        have hδj : δ ≤ (ζ 0).re / ‖ζ 0‖ := by
          rw [hδ]
          exact div_le_div₀ (hρ2.le.trans hrej) hrej (lt_of_lt_of_le hρ2 hzj) hnj
        have hk : ‖invKer p (ζ 0)‖ ≤ (ρ / 2)⁻¹ * expWt δ 1 p :=
          (norm_invKer_le p (lt_of_lt_of_le hρ2 hrej)).trans
            (mul_le_mul hinv (expWt_anti hδj _ _) (expWt_nonneg _ _ _)
              (inv_nonneg.mpr hρ2.le))
        have hm : ‖melL T hT p (g (Fin.tail ζ))‖ ≤ ‖g (Fin.tail ζ₀)‖ + 1 := by
          rw [melL_apply]
          exact (norm_mel_le hT hS p _).trans (hgb ζ hζ)
        show ‖invKer p (ζ 0) • melL T hT p (g (Fin.tail ζ))‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul hk hm (norm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hρ2.le) (expWt_nonneg _ _ _))
  have hexp : Differentiable ℂ (fun ζ : Fin (r + 1) → ℂ ↦ Complex.exp (ζ 0)) := by fun_prop
  have heq : (fun ζ : Fin (r + 1) → ℂ ↦ melE T (ζ 0) (g (Fin.tail ζ))) =
      fun ζ ↦ Complex.exp (ζ 0) • ∫ p : ℝ, invKer p (ζ 0) • melL T hT p (g (Fin.tail ζ)) := by
    funext ζ
    unfold melE
    congr 2
  rw [heq]
  exact hexp.differentiableOn.smul hint

/-- **T4, the differentiability.** `ζ ↦ melE T ζ x` is differentiable on the right half-plane. -/
theorem differentiableOn_melE {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T) (x : K) :
    DifferentiableOn ℂ (fun ζ : ℂ ↦ melE T ζ x) {ζ : ℂ | 0 < ζ.re} := by
  have h1 := differentiableOn_melE_tail hT hS (r := 0) (g := fun _ ↦ x)
    (differentiable_const x).differentiableOn
  have h2 : Differentiable ℂ (fun z : ℂ ↦ (fun _ : Fin 1 ↦ z)) := by
    rw [differentiable_pi]
    intro j
    exact differentiable_id
  exact h1.comp h2.differentiableOn (fun z hz j ↦ hz)

/-- **T4, the semigroup law with a real time.** -/
theorem melE_add_real {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T) (x : K) {s : ℝ}
    (hs : 0 < s) {ζ : ℂ} (hζ : 0 < ζ.re) : melE T (ζ + (s : ℂ)) x = melE T ζ (T s x) := by
  have hmaps : ∀ z : ℂ, 0 < z.re → 0 < (z + (s : ℂ)).re := by
    intro z hz
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ melE T (z + (s : ℂ)) x) {z : ℂ | 0 < z.re} :=
    (differentiableOn_melE hT hS x).comp
      ((differentiable_id.add (differentiable_const _)).differentiableOn)
      (fun z hz ↦ hmaps z hz)
  refine eq_of_eq_ofReal_pos h1 (differentiableOn_melE hT hS (T s x)) (fun t ht ↦ ?_) hζ
  have h2 : ((t : ℂ) + (s : ℂ)) = ((t + s : ℝ) : ℂ) := by rw [Complex.ofReal_add]
  rw [h2, melE_ofReal hT hS x (add_pos ht hs), melE_ofReal hT hS (T s x) ht, hT.add ht hs]
  rfl

end

end Aperanton.MellinGap

namespace Aperanton.MellinGap

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Gen ι : Type*}

namespace WordSystem

/-- **T4, the word that begins with the unit letter.** -/
theorem cw_cons_unit (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) {e : ι}
    (he : ∀ P : Gen, S.vec (S.pre e P) = S.vec P) (r : ℕ) (a' : Fin (r + 1) → ι)
    {ζ : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1)) :
    S.cw (r + 1) (Fin.cons e a') ζ = melE S.T (ζ 0) (S.cw r a' (Fin.tail ζ)) := by
  refine eqOn_halfN_of_eqOn_orthant
    (S.differentiableOn_cw hL hA hsym hG (r + 1) (Fin.cons e a'))
    (differentiableOn_melE_tail hL.semi hsym (S.differentiableOn_cw hL hA hsym hG r a'))
    (fun t ht ↦ ?_) hζ
  have htail : (Fin.tail t : Fin r → ℝ) ∈ orthant r := fun j ↦ ht j.succ
  have h1 : (Fin.tail (fun j : Fin (r + 1) ↦ ((t j : ℝ) : ℂ)) : Fin r → ℂ) =
      fun j ↦ (((Fin.tail t : Fin r → ℝ) j : ℝ) : ℂ) := rfl
  show S.cw (r + 1) (Fin.cons e a') (fun j ↦ ((t j : ℝ) : ℂ)) =
    melE S.T ((t 0 : ℝ) : ℂ) (S.cw r a' (Fin.tail (fun j : Fin (r + 1) ↦ ((t j : ℝ) : ℂ))))
  rw [h1, S.cw_ofReal hL hA hsym hG hD (r + 1) _ ht, S.cw_ofReal hL hA hsym hG hD r a' htail,
    melE_ofReal hL.semi hsym _ (ht 0), S.wg_cons r e a' t, he, hL.vec_shift (ht 0)]

end WordSystem

end

end Aperanton.MellinGap
