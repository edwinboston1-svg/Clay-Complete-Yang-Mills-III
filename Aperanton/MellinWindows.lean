/-
  Aperanton/MellinWindows.lean -- THE WINDOWS IN THE MOMENTUM OF A GAP: A GAUSSIAN WEIGHT OF THE
  TRANSLATIONS, ITS TRANSFORM, ITS `L¹` NORM, AND ITS DECAY AGAINST THE CONE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51
  (staked alone, `d370e269ee`, before any line of this file was run), row T7 of 51.3.  It is the
  fifth step of the node T of the wall W0.  No datum, no system of words and no lattice in this
  file: it is about one function on `Fin d → ℝ`.

  `gw1 q u b y = (4π)^{-1/2} exp(-(y - u)²/4 + b²/4 - q b + i (y - u)(b/2 - q))`: the window in
  one coordinate, at the momentum `q` and the complex point `w = u + i b`.  As a function of `w`
  it is `(4π)^{-1/2} exp(-(y - w)²/4 - i q (y - w))`.
  `gw q u b y = ∏_k gw1 (q k) (u k) (b k) (y k)`.

  What is proved.
   T7  `integrable_gw`.
       `fourierF_gw`: `fourierF (gw q u b) p = exp(i Σ u_k p_k - Σ b_k p_k - Σ (p_k - q_k)²)`.
       `integral_norm_gw`: `∫ ‖gw q u b‖ = exp(Σ (b_k²/4 - q_k b_k))`.
       `gw_decay`: for `eucl b ≤ s`,
       `e^{-s·eucl p} ‖fourierF (gw q u b) p‖ ≤ exp(-(s - eucl b)·eucl q + (s - eucl b)²/4)`
       for every `p`.
   Its ground: `abs_sum_mul_le_eucl` (Cauchy–Schwarz for `eucl`), `eucl_le_add` (the triangle),
       `integral_gw1_mul_exp` (the transform in one coordinate, by `integral_cexp_quadratic`).

  Classical (the Gaussian integral with a complex linear term).  `W = 0`; the claim is the build.
  NOT proved here: the rows T8 to T10, any statement about a family.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinAverages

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

/-! ## The Euclidean length: Cauchy–Schwarz and the triangle -/

lemma eucl_nonneg {d : ℕ} (p : Fin d → ℝ) : 0 ≤ eucl p := Real.sqrt_nonneg _

lemma eucl_sq {d : ℕ} (p : Fin d → ℝ) : eucl p ^ 2 = ∑ k, p k ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- Cauchy–Schwarz. -/
lemma abs_sum_mul_le_eucl {d : ℕ} (b p : Fin d → ℝ) : |∑ k, b k * p k| ≤ eucl b * eucl p := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b p
  have h2 := Real.abs_le_sqrt h
  rwa [Real.sqrt_mul (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)] at h2

/-- The triangle. -/
lemma eucl_le_add {d : ℕ} (p q : Fin d → ℝ) :
    eucl q ≤ eucl p + eucl (fun k ↦ p k - q k) := by
  have hx := eucl_nonneg (fun k ↦ p k - q k)
  have hp := eucl_nonneg p
  refine (pow_le_pow_iff_left₀ (eucl_nonneg q) (add_nonneg hp hx) two_ne_zero).mp ?_
  have h1 : ∑ k, q k ^ 2 =
      ∑ k, p k ^ 2 - 2 * ∑ k, p k * (p k - q k) + ∑ k, (p k - q k) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 := (abs_le.mp (abs_sum_mul_le_eucl p (fun k ↦ p k - q k))).1
  rw [eucl_sq, h1, add_sq, eucl_sq, eucl_sq]
  linarith

/-! ## The window in one coordinate -/

/-- The constant of the Gaussian integral at the width of the window. -/
lemma cpow_half_eq :
    ((Real.pi : ℂ) / - -(1 / 4 : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (4 * Real.pi) : ℝ) : ℂ) := by
  have h1 : ((Real.pi : ℂ) / - -(1 / 4 : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hpos : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  rw [h1, h2, ← Complex.ofReal_cpow hpos, Real.sqrt_eq_rpow]

lemma sqrt_four_pi_pos : 0 < Real.sqrt (4 * Real.pi) := Real.sqrt_pos.mpr (by positivity)

/-- The window in one coordinate. -/
def gw1 (q u b y : ℝ) : ℂ :=
  (((Real.sqrt (4 * Real.pi))⁻¹ : ℝ) : ℂ) *
    Complex.exp (((-(y - u) ^ 2 / 4 + b ^ 2 / 4 - q * b : ℝ) : ℂ) +
      Complex.I * (((y - u) * (b / 2 - q) : ℝ) : ℂ))

/-- The window times a character is a Gaussian with a complex linear term. -/
lemma gw1_mul_exp (q u b p y : ℝ) :
    gw1 q u b y * Complex.exp (Complex.I * ((y * p : ℝ) : ℂ)) =
      (((Real.sqrt (4 * Real.pi))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(1 / 4 : ℂ) * (y : ℂ) ^ 2 +
          ((u : ℂ) / 2 + Complex.I * ((b : ℂ) / 2 - (q : ℂ) + (p : ℂ))) * (y : ℂ) +
          (-(u : ℂ) ^ 2 / 4 + (b : ℂ) ^ 2 / 4 - (q : ℂ) * (b : ℂ) -
            Complex.I * ((u : ℂ) * ((b : ℂ) / 2 - (q : ℂ))))) := by
  unfold gw1
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma integrable_gw1 (q u b : ℝ) : Integrable (fun y : ℝ ↦ gw1 q u b y) := by
  have hb : (-(1 / 4 : ℂ)).re < 0 := by norm_num
  have h := (integrable_cexp_quadratic' hb
    ((u : ℂ) / 2 + Complex.I * ((b : ℂ) / 2 - (q : ℂ) + ((0 : ℝ) : ℂ)))
    (-(u : ℂ) ^ 2 / 4 + (b : ℂ) ^ 2 / 4 - (q : ℂ) * (b : ℂ) -
      Complex.I * ((u : ℂ) * ((b : ℂ) / 2 - (q : ℂ))))).const_mul
    ((((Real.sqrt (4 * Real.pi))⁻¹ : ℝ) : ℂ))
  refine h.congr (Eventually.of_forall fun y ↦ ?_)
  have h2 := gw1_mul_exp q u b 0 y
  rw [mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h2
  exact h2.symm

/-- **The transform of the window in one coordinate.** -/
lemma integral_gw1_mul_exp (q u b p : ℝ) :
    ∫ y : ℝ, gw1 q u b y * Complex.exp (Complex.I * ((y * p : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((u * p : ℝ) : ℂ) - ((b * p + (p - q) ^ 2 : ℝ) : ℂ)) := by
  have hb : (-(1 / 4 : ℂ)).re < 0 := by norm_num
  have hw : (((Real.sqrt (4 * Real.pi))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (4 * Real.pi) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ sqrt_four_pi_pos.ne', Complex.ofReal_one]
  rw [integral_congr_ae (Eventually.of_forall fun y ↦ gw1_mul_exp q u b p y),
    integral_const_mul, integral_cexp_quadratic hb, cpow_half_eq, ← mul_assoc, hw, one_mul]
  congr 1
  push_cast
  linear_combination (((b : ℂ) / 2 - (q : ℂ) + (p : ℂ)) ^ 2) * Complex.I_sq

lemma norm_gw1 (q u b y : ℝ) :
    ‖gw1 q u b y‖ =
      (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(y - u) ^ 2 / 4 + b ^ 2 / 4 - q * b) := by
  unfold gw1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr sqrt_four_pi_pos), Complex.norm_exp, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  congr 2
  ring

/-- The `L¹` norm of the window in one coordinate. -/
lemma integral_norm_gw1 (q u b : ℝ) :
    ∫ y : ℝ, ‖gw1 q u b y‖ = Real.exp (b ^ 2 / 4 - q * b) := by
  have h1 : ∀ y : ℝ, ‖gw1 q u b y‖ =
      (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (b ^ 2 / 4 - q * b) *
        Real.exp (-(1 / 4 : ℝ) * (y - u) ^ 2) := by
    intro y
    rw [norm_gw1, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h2 : ∫ y : ℝ, Real.exp (-(1 / 4 : ℝ) * (y - u) ^ 2) = Real.sqrt (4 * Real.pi) := by
    rw [integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2)) u,
      integral_gaussian]
    congr 1
    ring
  rw [integral_congr_ae (Eventually.of_forall h1), integral_const_mul, h2]
  field_simp

/-! ## The window -/

/-- The window at the momentum `q` and the complex point `u + i b`. -/
def gw {d : ℕ} (q u b : Fin d → ℝ) (y : Fin d → ℝ) : ℂ :=
  ∏ k, gw1 (q k) (u k) (b k) (y k)

/-- **T7.** The window is integrable. -/
theorem integrable_gw {d : ℕ} (q u b : Fin d → ℝ) : Integrable (gw q u b) :=
  Integrable.fintype_prod (f := fun (k : Fin d) (y : ℝ) ↦ gw1 (q k) (u k) (b k) y)
    (μ := fun _ ↦ volume) (fun k ↦ integrable_gw1 _ _ _)

/-- **T7.** The transform of the window. -/
theorem fourierF_gw {d : ℕ} (q u b p : Fin d → ℝ) :
    fourierF (gw q u b) p =
      Complex.exp (Complex.I * ((∑ k, u k * p k : ℝ) : ℂ) -
        ((∑ k, (b k * p k + (p k - q k) ^ 2) : ℝ) : ℂ)) := by
  have hpt : ∀ y : Fin d → ℝ,
      gw q u b y * Complex.exp (Complex.I * ((∑ k, y k * p k : ℝ) : ℂ)) =
        ∏ k, (gw1 (q k) (u k) (b k) (y k) * Complex.exp (Complex.I * ((y k * p k : ℝ) : ℂ))) := by
    intro y
    unfold gw
    rw [Finset.prod_mul_distrib, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  have hsum : Complex.I * ((∑ k, u k * p k : ℝ) : ℂ) -
      ((∑ k, (b k * p k + (p k - q k) ^ 2) : ℝ) : ℂ) =
      ∑ k, (Complex.I * ((u k * p k : ℝ) : ℂ) - ((b k * p k + (p k - q k) ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hprod := integral_fintype_prod_eq_prod (𝕜 := ℂ) (E := fun _ : Fin d ↦ ℝ)
    (fun (k : Fin d) (y : ℝ) ↦
      gw1 (q k) (u k) (b k) y * Complex.exp (Complex.I * ((y * p k : ℝ) : ℂ)))
    (μ := fun _ ↦ volume)
  unfold fourierF
  rw [integral_congr_ae (Eventually.of_forall hpt), hsum, Complex.exp_sum]
  refine hprod.trans ?_
  exact Finset.prod_congr rfl fun k _ ↦ integral_gw1_mul_exp (q k) (u k) (b k) (p k)

/-- The norm of the transform of the window. -/
lemma norm_fourierF_gw {d : ℕ} (q u b p : Fin d → ℝ) :
    ‖fourierF (gw q u b) p‖ = Real.exp (-(∑ k, (b k * p k + (p k - q k) ^ 2))) := by
  rw [fourierF_gw, Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]
  congr 1
  ring

/-- **T7.** The `L¹` norm of the window. -/
theorem integral_norm_gw {d : ℕ} (q u b : Fin d → ℝ) :
    ∫ y : Fin d → ℝ, ‖gw q u b y‖ = Real.exp (∑ k, (b k ^ 2 / 4 - q k * b k)) := by
  have hpt : ∀ y : Fin d → ℝ, ‖gw q u b y‖ = ∏ k, ‖gw1 (q k) (u k) (b k) (y k)‖ := by
    intro y
    unfold gw
    exact norm_prod _ _
  have hprod := integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin d ↦ ℝ)
    (fun (k : Fin d) (y : ℝ) ↦ ‖gw1 (q k) (u k) (b k) y‖) (μ := fun _ ↦ volume)
  rw [integral_congr_ae (Eventually.of_forall hpt), Real.exp_sum]
  refine hprod.trans ?_
  exact Finset.prod_congr rfl fun k _ ↦ integral_norm_gw1 (q k) (u k) (b k)

/-- **T7.** The decay of the window against the cone. -/
theorem gw_decay {d : ℕ} (q u b p : Fin d → ℝ) {s : ℝ} (hs : eucl b ≤ s) :
    Real.exp (-(s * eucl p)) * ‖fourierF (gw q u b) p‖ ≤
      Real.exp (-((s - eucl b) * eucl q) + (s - eucl b) ^ 2 / 4) := by
  rw [norm_fourierF_gw, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hσ : 0 ≤ s - eucl b := sub_nonneg.mpr hs
  have hcs := (abs_le.mp (abs_sum_mul_le_eucl b p)).1
  have htri := eucl_le_add p q
  have hx := eucl_nonneg (fun k ↦ p k - q k)
  have hx2 := eucl_sq (fun k ↦ p k - q k)
  have hsplit : ∑ k, (b k * p k + (p k - q k) ^ 2) =
      ∑ k, b k * p k + ∑ k, (p k - q k) ^ 2 := Finset.sum_add_distrib
  rw [hsplit, ← hx2]
  nlinarith [mul_le_mul_of_nonneg_left htri hσ,
    sq_nonneg (eucl (fun k ↦ p k - q k) - (s - eucl b) / 2), eucl_nonneg p, eucl_nonneg q]

end

end Aperanton.MellinGap
