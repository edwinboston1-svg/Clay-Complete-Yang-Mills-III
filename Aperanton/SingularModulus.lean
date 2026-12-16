/-
  Aperanton/SingularModulus.lean

  THE INVARIANT OF A POINT OF THE UPPER HALF PLANE FIXED BY A MATRIX OF PRIME DETERMINANT IS AN ALGEBRAIC INTEGER.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 23.4 (the thirteenth stake, L2 whole), the nodes J4, J5, J6 and the heart.  Staked at da4de4775c before this
  file existed.  Seat iii-6f, 2026-11-17.

  WHAT THIS FILE PROVES.
    J4  `exists_poly`: a modular form of weight `12m` and level one whose `q`-expansion has its coefficients in a
        subring `R` is `Δ^m·P(j)` with `P` a polynomial with coefficients in `R`, of degree at most `m`, whose
        coefficient of `X^m` is the constant coefficient of the form.  By induction on `m`: subtract the constant
        coefficient times `E₄^{3m}`, divide the cusp form by `Δ` (Mathlib's `discriminantEquiv`); a form of weight
        zero is constant.
    J5  `jNorm_eq_poly`: the norm of `j` at a prime `p` is `P(j)` with `P` of degree at most `2p`, coefficients
        algebraic integers, and coefficient `−1` at `X^{2p}`.
    J6  `isIntegral_kleinJ` (THE HEART OF L2): if `j(pτ₀) = j(τ₀)`, or `j((τ₀ + b)/p) = j(τ₀)` for some `b < p`,
        then `j(τ₀)` is integral over `ℤ`.

  WHAT IT DOES NOT PROVE.  The lattice form of L2 (the two bridges BR1, BR2 of the page's 23.4); the full modular
  polynomial; integrality for a multiplication of composite norm.  Textbook mathematics (Kronecker, Weber), W = 0:
  the claim is the build.
-/
module

public import Mathlib
public import Aperanton.JNorm

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.SingularModulus

open UpperHalfPlane ModularForm Matrix Filter Function Polynomial
open scoped MatrixGroups Manifold Topology
open Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen Aperanton.QIntegral Aperanton.JNorm

noncomputable section

local notation "Δ" => ModularForm.discriminant

/-! ### J4. A form with coefficients in `R` is `Δ^m·P(j)`, `P` over `R` -/

theorem kleinJ_mul_discriminant (τ : ℍ) : kleinJ τ * Δ τ = E₄ τ ^ 3 := by
  unfold kleinJ
  exact div_mul_cancel₀ _ (discriminant_ne_zero τ)

/-- The `q`-expansion of the parameter is `X`. -/
theorem qExpansion_qPow_one : qExpansion 1 (qPow 1 1) = PowerSeries.X := by
  ext m
  rw [coeff_qPow one_pos, PowerSeries.coeff_X]

/-- **J4.** -/
theorem exists_poly {R : Subring ℂ} (m : ℕ) :
    ∀ F : ModularForm 𝒮ℒ (12 * (m : ℤ)), IntQ R 1 (⇑F) →
      ∃ P : ℂ[X], (∀ i, P.coeff i ∈ R) ∧ P.natDegree ≤ m ∧ P.coeff m = (qExpansion 1 F).coeff 0 ∧
        ∀ τ : ℍ, F τ = Δ τ ^ m * P.eval (kleinJ τ) := by
  induction m with
  | zero =>
    intro F jF
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (ModularForm.mcast (show 12 * ((0 : ℕ) : ℤ) = 0 by norm_num) F)
    have hF : (⇑F : ℍ → ℂ) = fun _ => c := hc
    have hc0 : (qExpansion 1 F).coeff 0 = c := by
      rw [hF, coeff_const one_pos, ite_eq_left rfl]
    refine ⟨C c, fun i => ?_, ?_, ?_, fun τ => ?_⟩
    · rw [coeff_C]
      by_cases hi : i = 0
      · rw [ite_eq_left hi, ← hc0]
        exact jF 0
      · rw [ite_eq_right hi]
        exact R.zero_mem
    · rw [natDegree_C]
    · rw [coeff_C, ite_eq_left rfl, hc0]
    · rw [pow_zero, one_mul, eval_C]
      exact congrFun hF τ
  | succ m ih =>
    intro F jF
    have hF := nice_of_modularForm F
    have hE := nice_of_modularForm E₄
    set c : ℂ := (qExpansion 1 F).coeff 0 with hc
    have hcR : c ∈ R := jF 0
    set n : ℕ := 3 * (m + 1) with hn
    -- `E₄^{3(m+1)}` in the weight of `F`
    let E : ModularForm 𝒮ℒ (12 * ((m + 1 : ℕ) : ℤ)) :=
      ModularForm.mcast (show ((n : ℕ) : ℤ) * 4 = 12 * ((m + 1 : ℕ) : ℤ) by rw [hn]; push_cast; ring) (E₄.pow n)
    let G : ModularForm 𝒮ℒ (12 * ((m + 1 : ℕ) : ℤ)) := F - c • E
    have hGfun : (⇑G : ℍ → ℂ) = ⇑F - (fun _ => c) * (⇑E₄) ^ n := by
      funext τ
      change F τ - c * (E₄.pow n) τ = F τ - c * (⇑E₄ ^ n) τ
      rw [ModularForm.coe_pow]
    have hcE : Nice 1 ((fun _ : ℍ => c) * (⇑E₄) ^ n) := (Nice.const 1 c).mul (hE.pow n)
    have jG : IntQ R 1 (⇑G) := by
      rw [hGfun]
      exact IntQ.sub one_pos hF hcE jF
        (IntQ.mul one_pos (Nice.const 1 c) (hE.pow n) (IntQ.const one_pos hcR) (IntQ.pow one_pos hE intQ_E₄ n))
    -- `G` is a cusp form
    have hG0 : (qExpansion 1 G).coeff 0 = 0 := by
      refine (nice_of_modularForm G).coeff_zero one_pos ?_
      rw [hGfun]
      have h := (hF.tendsto one_pos).sub ((tendsto_const_nhds (x := c)).mul (tendsto_E₄.pow n))
      have e : (0 : ℂ) = (qExpansion 1 F).coeff 0 - c * 1 ^ n := by
        rw [one_pow, mul_one, hc, sub_self]
      rw [e]
      exact h
    obtain ⟨g, hg⟩ := (isCuspForm_iff_coeffZero_eq_zero G).mpr hG0
    have hgG : (g : ℍ → ℂ) = G := congrArg DFunLike.coe hg
    -- divide by `Δ`
    let F₁ : ModularForm 𝒮ℒ (12 * (m : ℤ)) :=
      ModularForm.mcast (show 12 * ((m + 1 : ℕ) : ℤ) - 12 = 12 * (m : ℤ) by push_cast; ring)
        (CuspForm.discriminantEquiv g)
    have hpt : ∀ τ : ℍ, Δ τ * F₁ τ = F τ - c * E₄ τ ^ n := by
      intro τ
      have h1 : Δ τ * F₁ τ = g τ := discriminant_mul_discriminantEquiv_apply g τ
      rw [h1, congrFun hgG τ, congrFun hGfun τ]
      rfl
    have hF₁ := nice_of_modularForm F₁
    -- the coefficients of `F₁`
    have hH : Nice 1 (uFun * ⇑F₁) := nice_uFun.mul hF₁
    have hGH : (⇑G : ℍ → ℂ) = qPow 1 1 * (uFun * ⇑F₁) := by
      funext τ
      rw [congrFun hGfun τ, Pi.mul_apply, Pi.mul_apply]
      have h2 := hpt τ
      rw [discriminant_apply] at h2
      unfold qPow
      rw [pow_one]
      rw [← mul_assoc, h2]
      rfl
    have jH : IntQ R 1 (uFun * ⇑F₁) := fun i => by
      have h3 := jG (i + 1)
      rw [hGH, qExpansion_mul ((nice_qPow one_pos 1).analytic one_pos) (hH.analytic one_pos),
        qExpansion_qPow_one, PowerSeries.coeff_succ_X_mul] at h3
      exact h3
    have hu0 : (qExpansion 1 uFun).coeff 0 ≠ 0 := by
      rw [coeff_zero_uFun]
      exact one_ne_zero
    have hF₁fun : (⇑F₁ : ℍ → ℂ) = (fun τ => (uFun τ)⁻¹) * (uFun * ⇑F₁) := by
      funext τ
      rw [Pi.mul_apply, Pi.mul_apply, inv_mul_cancel_left₀ (uFun_ne_zero τ)]
    have jF₁ : IntQ R 1 (⇑F₁) := by
      rw [hF₁fun]
      exact IntQ.mul one_pos (nice_uFun.inv one_pos uFun_ne_zero hu0) hH
        (IntQ.inv one_pos nice_uFun uFun_ne_zero coeff_zero_uFun intQ_uFun) jH
    obtain ⟨P₁, hP₁R, hdeg, -, hev⟩ := ih F₁ jF₁
    refine ⟨P₁ + C c * X ^ (m + 1), fun i => ?_, ?_, ?_, fun τ => ?_⟩
    · rw [coeff_add, coeff_C_mul_X_pow]
      refine R.add_mem (hP₁R i) ?_
      by_cases hi : i = m + 1
      · rw [ite_eq_left hi]
        exact hcR
      · rw [ite_eq_right hi]
        exact R.zero_mem
    · exact natDegree_add_le_of_degree_le (hdeg.trans (Nat.le_succ m)) (natDegree_C_mul_X_pow_le c (m + 1))
    · rw [coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl,
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg), zero_add]
    · have hE3 : E₄ τ ^ n = Δ τ ^ (m + 1) * kleinJ τ ^ (m + 1) := by
        rw [hn, pow_mul, ← kleinJ_mul_discriminant τ, mul_pow, mul_comm]
      rw [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination (-1 : ℂ) * hpt τ + Δ τ * hev τ + c * hE3

/-! ### J5. The norm is a polynomial in `j` over the algebraic integers -/

section Prime

variable (p : ℕ) [hp : Fact p.Prime]

/-- The subring of the algebraic integers of `ℂ`. -/
def intRing : Subring ℂ := (integralClosure ℤ ℂ).toSubring

theorem mem_intRing {x : ℂ} : x ∈ intRing ↔ IsIntegral ℤ x := Iff.rfl

theorem zeta_mem_intRing : zeta p ∈ intRing :=
  mem_intRing.mpr ((Complex.isPrimitiveRoot_exp p hp.out.ne_zero).isIntegral hp.out.pos)

/-- **J5.** The norm of `j` at `p` is `P(j)`: `P` of degree at most `2p`, with algebraic integer coefficients and
coefficient `−1` at `X^{2p}`. -/
theorem jNorm_eq_poly : ∃ P : ℂ[X], (∀ i, IsIntegral ℤ (P.coeff i)) ∧ P.natDegree ≤ 2 * p ∧
    P.coeff (2 * p) = -1 ∧ ∀ τ : ℍ, jNorm p τ = P.eval (kleinJ τ) := by
  obtain ⟨P, hPR, hdeg, htop, hev⟩ := exists_poly (R := intRing) (2 * p) (normMF p)
    (by rw [coe_normMF]; exact intQ_normForm p (zeta_mem_intRing p))
  refine ⟨P, fun i => mem_intRing.mp (hPR i), hdeg, ?_, fun τ => ?_⟩
  · rw [htop, coe_normMF, coeff_zero_normForm]
  · have h1 := hev τ
    rw [show (normMF p) τ = normForm p τ from rfl, normForm_eq] at h1
    exact mul_left_cancel₀ (pow_ne_zero (2 * p) (discriminant_ne_zero τ)) h1

/-! ### J6. The heart -/

/-- A root of a polynomial with algebraic integer coefficients, of degree at most `n` and coefficient `−1` at `X^n`,
is an algebraic integer. -/
theorem isIntegral_of_root {P : ℂ[X]} {n : ℕ} (hP : ∀ i, IsIntegral ℤ (P.coeff i)) (hdeg : P.natDegree ≤ n)
    (htop : P.coeff n = -1) {x : ℂ} (hx : P.eval x = 0) : IsIntegral ℤ x := by
  have hmon : (-P).Monic :=
    monic_of_natDegree_le_of_coeff_eq_one n (by rw [natDegree_neg]; exact hdeg)
      (by rw [coeff_neg, htop, neg_neg])
  have hlift : -P ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨(-P).coeff i, by rw [coeff_neg]; exact (hP i).neg⟩, rfl⟩
  obtain ⟨q, hq, -, hqmon⟩ := lifts_and_natDegree_eq_and_monic hlift hmon
  have hint : IsIntegral (integralClosure ℤ ℂ) x :=
    ⟨q, hqmon, by rw [eval₂_eq_eval_map, hq, eval_neg, hx, neg_zero]⟩
  exact isIntegral_trans x hint

/-- **L2, THE HEART.** If `j(pτ₀) = j(τ₀)`, or `j((τ₀ + b)/p) = j(τ₀)` for some `b < p`, then `j(τ₀)` is integral
over `ℤ`. -/
theorem isIntegral_kleinJ (τ₀ : ℍ)
    (h : kleinJ (matD p • τ₀) = kleinJ τ₀ ∨ ∃ b : ℕ, b < p ∧ kleinJ (matV p (b : ℤ) • τ₀) = kleinJ τ₀) :
    IsIntegral ℤ (kleinJ τ₀) := by
  obtain ⟨P, hP, hdeg, htop, hev⟩ := jNorm_eq_poly p
  have hzero : jNorm p τ₀ = 0 := by
    unfold jNorm
    rcases h with h | ⟨b, hb, h⟩
    · rw [h, sub_self, zero_mul]
    · have hval : ((b : ZMod p).val : ℤ) = (b : ℤ) := by rw [ZMod.val_natCast_of_lt hb]
      have hfac : kleinJ τ₀ - kleinJ (matV p (((b : ZMod p).val : ℕ) : ℤ) • τ₀) = 0 := by
        rw [hval, h, sub_self]
      rw [Finset.prod_eq_zero (Finset.mem_univ (b : ZMod p)) hfac, mul_zero]
  exact isIntegral_of_root hP hdeg htop (by rw [← hev, hzero])

end Prime

end

end Aperanton.SingularModulus

#print axioms Aperanton.SingularModulus.exists_poly
#print axioms Aperanton.SingularModulus.jNorm_eq_poly
#print axioms Aperanton.SingularModulus.isIntegral_of_root
#print axioms Aperanton.SingularModulus.isIntegral_kleinJ
