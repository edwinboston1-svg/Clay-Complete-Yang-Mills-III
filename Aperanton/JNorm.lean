/-
  Aperanton/JNorm.lean

  THE NORM OF `j` AT A PRIME, AND THE MODULAR FORM `Δ^{2p}·N_p` WITH ALGEBRAIC INTEGER COEFFICIENTS.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 23.4 (the thirteenth stake, L2 whole), the nodes J1, J2 and J3.  Staked at da4de4775c before this file
  existed.  Seat iii-6f, 2026-11-17.

  WHAT THIS FILE PROVES.  `p` a prime, `Dτ = pτ`, `V_bτ = (τ + b)/p`.
    J1  `kleinJ τ = E₄(τ)³/Δ(τ)` is invariant under `SL₂(ℤ)` (`kleinJ_smul`).
    J2  `jNorm p τ = (j(τ) − j(Dτ))·∏_b (j(τ) − j(V_bτ))` is invariant under `SL₂(ℤ)` (`jNorm_smul`).
    J3  `normForm p = Δ^{2p}·jNorm p` (`normForm_eq`) is `Nice` at width 1, its `q`-expansion has every coefficient in
        any subring that holds `e^{2πi/p}` (`intQ_normForm`) and constant coefficient `−1` (`coeff_zero_normForm`);
        it is a modular form of weight `12·(2p)` and level one (`normMF`).
        By: `Δ^p (j − j∘D) = Δ^{p−1}E₄³ − (E₄∘D)³ u^p/(u∘D)` (`partD_eq`), a series in `q`;
        `Δ (j − j∘V_b) = E₄³ − ζ^{b(p−1)} w^{p−1} u (E₄∘V_b)³/(u∘V_b)` (`partV_eq`), a series in `w = q^{1/p}`;
        the product over `b` has period 1, so its coefficients descend from width `p` to width 1.

  WHAT IT DOES NOT PROVE.  J4 to J6 (that a form with such coefficients is `Δ^m·P(j)`, and the integrality of `j` at a
  point fixed by a matrix of determinant `p`): the next file.  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.QIntegral

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.JNorm

open UpperHalfPlane ModularForm Matrix Filter Function
open scoped MatrixGroups Manifold Topology
open Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen Aperanton.QIntegral

noncomputable section

local notation "𝕢" => Periodic.qParam

local notation "Δ" => ModularForm.discriminant

/-! ### J1. The invariant -/

/-- The invariant `j = E₄³/Δ`. -/
def kleinJ (τ : ℍ) : ℂ := E₄ τ ^ 3 / Δ τ

/-- The factor of automorphy of a matrix of `SL₂(ℤ)` at a point: one number for every weight and every form. -/
theorem exists_factor (γ : SL(2, ℤ)) (τ : ℍ) :
    ∃ d : ℂ, d ≠ 0 ∧ (∀ (k : ℤ) (F : ModularForm 𝒮ℒ k), F (γ • τ) = F τ * d ^ k) ∧
      ∀ (k : ℤ) (f : ℍ → ℂ), (f ∣[k] γ) τ = f (γ • τ) * d ^ (-k) := by
  obtain ⟨d, hd⟩ : ∃ d : ℂ, (∀ (k : ℤ) (f : ℍ → ℂ), (f ∣[k] γ) τ = f (γ • τ) * d ^ (-k)) ∧ d ≠ 0 :=
    ⟨_, fun k f => SL_slash_apply f γ τ, denom_ne_zero _ τ⟩
  refine ⟨d, hd.2, fun k F => ?_, hd.1⟩
  have h := congrFun (slash_SL F γ) τ
  rw [hd.1] at h
  rw [← h, mul_assoc, ← zpow_add₀ hd.2, neg_add_cancel, zpow_zero, mul_one]

/-- **J1.** `j` is invariant under `SL₂(ℤ)`. -/
theorem kleinJ_smul (γ : SL(2, ℤ)) (τ : ℍ) : kleinJ (γ • τ) = kleinJ τ := by
  obtain ⟨d, hd, h, -⟩ := exists_factor γ τ
  have h4 := h 4 E₄
  have h12 := h 12 deltaMF
  rw [coe_deltaMF] at h12
  have e4 : d ^ (4 : ℤ) = d ^ 4 := zpow_ofNat d 4
  have e12 : d ^ (12 : ℤ) = d ^ 12 := zpow_ofNat d 12
  unfold kleinJ
  rw [h4, h12, e4, e12,
    div_eq_div_iff (mul_ne_zero (discriminant_ne_zero τ) (pow_ne_zero 12 hd)) (discriminant_ne_zero τ)]
  ring

theorem smul_mapGL (γ : SL(2, ℤ)) (τ : ℍ) : Matrix.SpecialLinearGroup.mapGL ℝ γ • τ = γ • τ := rfl

/-- From an identity of matrices `A·γ = γ'·A'`: `j(A γ τ) = j(A' τ)`. -/
theorem kleinJ_of_mul_eq {A A' : GL (Fin 2) ℝ} {γ γ' : SL(2, ℤ)}
    (h : A * Matrix.SpecialLinearGroup.mapGL ℝ γ = Matrix.SpecialLinearGroup.mapGL ℝ γ' * A') (τ : ℍ) :
    kleinJ (A • (γ • τ)) = kleinJ (A' • τ) := by
  have e : A • (γ • τ) = γ' • (A' • τ) := by
    rw [← smul_mapGL γ τ, ← smul_mapGL γ' (A' • τ), ← mul_smul, ← mul_smul, h]
  rw [e, kleinJ_smul]

/-- From an identity of matrices `A·γ = A'`: `j(A γ τ) = j(A' τ)`. -/
theorem kleinJ_of_mul_eq' {A A' : GL (Fin 2) ℝ} {γ : SL(2, ℤ)}
    (h : A * Matrix.SpecialLinearGroup.mapGL ℝ γ = A') (τ : ℍ) : kleinJ (A • (γ • τ)) = kleinJ (A' • τ) := by
  rw [← smul_mapGL γ τ, ← mul_smul, h]

section Prime

variable (p : ℕ) [hp : Fact p.Prime]

/-- `j((τ + m)/p)` depends on `m` modulo `p` only. -/
theorem kleinJ_matV_congr {m n : ℤ} (h : (p : ℤ) ∣ m - n) (τ : ℍ) :
    kleinJ (matV p m • τ) = kleinJ (matV p n • τ) := by
  obtain ⟨j, hj⟩ := h
  have hm : m = n + j * p := by linear_combination hj
  rw [hm, matV_eq_T_zpow_mul, mul_smul, smul_mapGL, kleinJ_smul]

/-! ### J2. The norm -/

/-- **The norm of `j` at the prime `p`.** -/
def jNorm (τ : ℍ) : ℂ :=
  (kleinJ τ - kleinJ (matD p • τ)) * ∏ x : ZMod p, (kleinJ τ - kleinJ (matV p (x.val : ℤ) • τ))

/-- Under `T` the `p` points `V_b τ` are permuted modulo `SL₂(ℤ)`. -/
theorem prodV_T (τ : ℍ) :
    ∏ x : ZMod p, (kleinJ (ModularGroup.T • τ) - kleinJ (matV p (x.val : ℤ) • (ModularGroup.T • τ)))
      = ∏ x : ZMod p, (kleinJ τ - kleinJ (matV p (x.val : ℤ) • τ)) := by
  have h2 : ∀ x : ZMod p, kleinJ (matV p (x.val : ℤ) • (ModularGroup.T • τ))
      = kleinJ (matV p ((x + 1).val : ℤ) • τ) := by
    intro x
    rw [kleinJ_of_mul_eq' (matV_mul_T p (x.val : ℤ)) τ]
    apply kleinJ_matV_congr
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have e : ∀ x : ZMod p, kleinJ (ModularGroup.T • τ) - kleinJ (matV p (x.val : ℤ) • (ModularGroup.T • τ))
      = kleinJ τ - kleinJ (matV p ((x + 1).val : ℤ) • τ) := fun x => by rw [kleinJ_smul, h2 x]
  rw [Finset.prod_congr rfl fun x _ => e x]
  exact Equiv.prod_comp (Equiv.addRight (1 : ZMod p)) fun x => kleinJ τ - kleinJ (matV p (x.val : ℤ) • τ)

theorem jNorm_T (τ : ℍ) : jNorm p (ModularGroup.T • τ) = jNorm p τ := by
  have h1 : kleinJ (matD p • (ModularGroup.T • τ)) = kleinJ (matD p • τ) := kleinJ_of_mul_eq (matD_mul_T p) τ
  unfold jNorm
  rw [prodV_T, kleinJ_smul, h1]

theorem jNorm_S (τ : ℍ) : jNorm p (ModularGroup.S • τ) = jNorm p τ := by
  have hD : kleinJ (matD p • (ModularGroup.S • τ)) = kleinJ (matV p 0 • τ) := kleinJ_of_mul_eq (matD_mul_S p) τ
  have hV0 : kleinJ (matV p 0 • (ModularGroup.S • τ)) = kleinJ (matD p • τ) :=
    kleinJ_of_mul_eq (matV_zero_mul_S p) τ
  have hVx : ∀ x : ZMod p, x ≠ 0 → kleinJ (matV p (x.val : ℤ) • (ModularGroup.S • τ))
      = kleinJ (matV p ((-x⁻¹).val : ℤ) • τ) := by
    intro x hx
    have hdvd : (p : ℤ) ∣ (x.val : ℤ) * ((-x⁻¹).val : ℤ) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hx, neg_add_cancel]
    obtain ⟨c, hc⟩ := hdvd
    exact kleinJ_of_mul_eq (matV_mul_S p _ _ c hc) τ
  have h0 : (((0 : ZMod p).val : ℕ) : ℤ) = 0 := by rw [ZMod.val_zero, Nat.cast_zero]
  have hprod : ∏ x : ZMod p, (kleinJ τ - kleinJ (matV p (x.val : ℤ) • (ModularGroup.S • τ)))
      = (kleinJ τ - kleinJ (matD p • τ))
        * ∏ x ∈ Finset.univ.erase (0 : ZMod p), (kleinJ τ - kleinJ (matV p (x.val : ℤ) • τ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), h0, hV0]
    congr 1
    refine Finset.prod_nbij' (fun x => -x⁻¹) (fun x => -x⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_erase.mpr
        ⟨neg_ne_zero.mpr (inv_ne_zero (Finset.ne_of_mem_erase hx)), Finset.mem_univ _⟩
    · intro x hx
      exact Finset.mem_erase.mpr
        ⟨neg_ne_zero.mpr (inv_ne_zero (Finset.ne_of_mem_erase hx)), Finset.mem_univ _⟩
    · intro x _
      rw [inv_neg, inv_inv, neg_neg]
    · intro x _
      rw [inv_neg, inv_inv, neg_neg]
    · intro x hx
      rw [hVx x (Finset.ne_of_mem_erase hx)]
  unfold jNorm
  rw [kleinJ_smul, hD, hprod,
    ← Finset.mul_prod_erase Finset.univ (fun x : ZMod p => kleinJ τ - kleinJ (matV p (x.val : ℤ) • τ))
      (Finset.mem_univ (0 : ZMod p)), h0]
  ring

/-- **J2.** The norm is invariant under `SL₂(ℤ)`. -/
theorem jNorm_smul (γ : SL(2, ℤ)) (τ : ℍ) : jNorm p (γ • τ) = jNorm p τ := by
  have hS : (jNorm p) ∣[(0 : ℤ)] ModularGroup.S = jNorm p := by
    funext z
    rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, jNorm_S]
  have hT : (jNorm p) ∣[(0 : ℤ)] ModularGroup.T = jNorm p := by
    funext z
    rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, jNorm_T]
  have h := congrFun (SlashInvariantForm.slash_action_generators_SL2Z hS hT γ) τ
  rwa [SL_slash_apply, neg_zero, zpow_zero, mul_one] at h

/-! ### J3. The two kinds of factor, as series -/

/-- `Δ^{p−1}E₄³ − (E₄∘D)³ u^p (u∘D)⁻¹`: it is `Δ^p (j − j∘D)`. -/
def partD : ℍ → ℂ :=
  Δ ^ (p - 1) * (⇑E₄) ^ 3
    - (fun τ => E₄ (matD p • τ)) ^ 3 * uFun ^ p * (fun τ => (uFun (matD p • τ))⁻¹)

/-- `E₄³ − ζ^{b(p−1)} w^{p−1} u (E₄∘V_b)³ (u∘V_b)⁻¹`: it is `Δ (j − j∘V_b)`. -/
def partV (b : ℕ) : ℍ → ℂ :=
  (⇑E₄) ^ 3
    - (fun _ => zeta p ^ (b * (p - 1))) * qPow (p : ℝ) (p - 1) * uFun * (fun τ => E₄ (matV p (b : ℤ) • τ)) ^ 3
      * (fun τ => (uFun (matV p (b : ℤ) • τ))⁻¹)

theorem discriminant_apply (τ : ℍ) : Δ τ = 𝕢 1 (τ : ℂ) * uFun τ := by
  rw [discriminant_eq_qPow_mul_uFun, Pi.mul_apply]
  unfold qPow
  rw [pow_one]

theorem partD_eq (τ : ℍ) : partD p τ = Δ τ ^ p * (kleinJ τ - kleinJ (matD p • τ)) := by
  have hq : 𝕢 1 (τ : ℂ) ≠ 0 := Periodic.qParam_ne_zero _
  have hu := uFun_ne_zero τ
  have huD := uFun_ne_zero (matD p • τ)
  have hΔ := discriminant_ne_zero τ
  have hΔD : Δ (matD p • τ) = 𝕢 1 (τ : ℂ) ^ p * uFun (matD p • τ) := by
    rw [discriminant_apply, qParam_matD]
  have hpow : Δ τ ^ p = Δ τ ^ (p - 1) * Δ τ := (pow_sub_one_mul hp.out.ne_zero _).symm
  have t1 : Δ τ ^ p * kleinJ τ = Δ τ ^ (p - 1) * E₄ τ ^ 3 := by
    unfold kleinJ
    rw [hpow]
    field_simp
  have t2 : Δ τ ^ p * kleinJ (matD p • τ) = E₄ (matD p • τ) ^ 3 * uFun τ ^ p * (uFun (matD p • τ))⁻¹ := by
    unfold kleinJ
    rw [hΔD, discriminant_apply τ, mul_pow]
    field_simp
  have e : partD p τ = Δ τ ^ (p - 1) * E₄ τ ^ 3 - E₄ (matD p • τ) ^ 3 * uFun τ ^ p * (uFun (matD p • τ))⁻¹ := rfl
  rw [e, mul_sub, t1, t2]

theorem zeta_pow_prime : zeta p ^ p = 1 := (Complex.isPrimitiveRoot_exp p hp.out.ne_zero).pow_eq_one

theorem zeta_mul (b : ℕ) : zeta p ^ (b * (p - 1)) * zeta p ^ b = 1 := by
  have e : b * (p - 1) + b = p * b := by
    have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
    calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
      _ = p * b := by rw [h1, mul_comm]
  rw [← pow_add, e, pow_mul, zeta_pow_prime, one_pow]

theorem partV_eq (b : ℕ) (τ : ℍ) : partV p b τ = Δ τ * (kleinJ τ - kleinJ (matV p (b : ℤ) • τ)) := by
  have hw : 𝕢 (p : ℝ) (τ : ℂ) ≠ 0 := Periodic.qParam_ne_zero _
  have hu := uFun_ne_zero τ
  have huV := uFun_ne_zero (matV p (b : ℤ) • τ)
  have hΔ := discriminant_ne_zero τ
  have hz := zeta_mul p b
  have hzb : zeta p ^ b ≠ 0 := right_ne_zero_of_mul_eq_one hz
  have hΔτ : Δ τ = 𝕢 (p : ℝ) (τ : ℂ) ^ (p - 1) * 𝕢 (p : ℝ) (τ : ℂ) * uFun τ := by
    rw [discriminant_apply, pow_sub_one_mul hp.out.ne_zero, qParam_p_pow]
  have hΔV : Δ (matV p (b : ℤ) • τ) = 𝕢 (p : ℝ) (τ : ℂ) * zeta p ^ b * uFun (matV p (b : ℤ) • τ) := by
    rw [discriminant_apply, qParam_matV]
    rfl
  have t1 : Δ τ * kleinJ τ = E₄ τ ^ 3 := by
    unfold kleinJ
    field_simp
  have t2 : Δ τ * kleinJ (matV p (b : ℤ) • τ)
      = zeta p ^ (b * (p - 1)) * 𝕢 (p : ℝ) (τ : ℂ) ^ (p - 1) * uFun τ * E₄ (matV p (b : ℤ) • τ) ^ 3
        * (uFun (matV p (b : ℤ) • τ))⁻¹ := by
    have hinv : zeta p ^ (b * (p - 1)) = (zeta p ^ b)⁻¹ := eq_inv_of_mul_eq_one_left hz
    unfold kleinJ
    rw [hΔV, hΔτ, hinv]
    field_simp
  have e : partV p b τ = E₄ τ ^ 3 - zeta p ^ (b * (p - 1)) * 𝕢 (p : ℝ) (τ : ℂ) ^ (p - 1) * uFun τ
      * E₄ (matV p (b : ℤ) • τ) ^ 3 * (uFun (matV p (b : ℤ) • τ))⁻¹ := rfl
  rw [e, mul_sub, t1, t2]

/-! ### The limits at `i∞` -/

theorem tendsto_E₄ : Tendsto (⇑E₄) atImInfty (𝓝 1) := by
  have h := (nice_of_modularForm E₄).tendsto one_pos
  rwa [EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h

theorem nice_Δ : Nice 1 Δ := by
  have h := nice_of_modularForm deltaMF
  rwa [coe_deltaMF] at h

theorem tendsto_Δ : Tendsto Δ atImInfty (𝓝 0) := discriminant_isZeroAtImInfty

theorem prime_sub_one_ne_zero : p - 1 ≠ 0 := by
  have := hp.out.two_le
  omega

theorem coeff_zero_uFun_matD : (qExpansion 1 (fun τ => uFun (matD p • τ))).coeff 0 = 1 := by
  rw [nice_uFun.coeff_comp_matD, ite_eq_left (dvd_zero p), Nat.zero_div, coeff_zero_uFun]

theorem coeff_zero_uFun_matV (b : ℕ) :
    (qExpansion (p : ℝ) (fun τ => uFun (matV p (b : ℤ) • τ))).coeff 0 = 1 := by
  rw [nice_uFun.coeff_comp_matV, pow_zero, mul_one, coeff_zero_uFun]

theorem nice_partD : Nice 1 (partD p) :=
  ((nice_Δ.pow (p - 1)).mul ((nice_of_modularForm E₄).pow 3)).sub
    (((((nice_of_modularForm E₄).comp_matD (p := p)).pow 3).mul (nice_uFun.pow p)).mul
      ((nice_uFun.comp_matD (p := p)).inv one_pos (fun τ => uFun_ne_zero _)
        (by rw [coeff_zero_uFun_matD]; exact one_ne_zero)))

theorem intQ_partD {R : Subring ℂ} : IntQ R 1 (partD p) := by
  have hE := nice_of_modularForm E₄
  have hED := hE.comp_matD (p := p)
  have huD := nice_uFun.comp_matD (p := p)
  have hinv := huD.inv one_pos (fun τ => uFun_ne_zero _) (by rw [coeff_zero_uFun_matD]; exact one_ne_zero)
  refine IntQ.sub one_pos ((nice_Δ.pow (p - 1)).mul (hE.pow 3)) (((hED.pow 3).mul (nice_uFun.pow p)).mul hinv)
    (IntQ.mul one_pos (nice_Δ.pow (p - 1)) (hE.pow 3) (IntQ.pow one_pos nice_Δ intQ_Δ (p - 1))
      (IntQ.pow one_pos hE intQ_E₄ 3)) ?_
  refine IntQ.mul one_pos ((hED.pow 3).mul (nice_uFun.pow p)) hinv ?_ ?_
  · exact IntQ.mul one_pos (hED.pow 3) (nice_uFun.pow p)
      (IntQ.pow one_pos hED (IntQ.comp_matD hE intQ_E₄) 3) (IntQ.pow one_pos nice_uFun intQ_uFun p)
  · exact IntQ.inv one_pos huD (fun τ => uFun_ne_zero _) (coeff_zero_uFun_matD p)
      (IntQ.comp_matD nice_uFun intQ_uFun)

theorem tendsto_partD : Tendsto (partD p) atImInfty (𝓝 (-1)) := by
  have h := (((tendsto_Δ).pow (p - 1)).mul (tendsto_E₄.pow 3)).sub
    ((((tendsto_E₄.comp (tendsto_matD_smul p)).pow 3).mul (tendsto_uFun.pow p)).mul
      ((tendsto_uFun.comp (tendsto_matD_smul p)).inv₀ one_ne_zero))
  have e : (-1 : ℂ) = (0 : ℂ) ^ (p - 1) * 1 ^ 3 - 1 ^ 3 * 1 ^ p * 1⁻¹ := by
    rw [zero_pow (prime_sub_one_ne_zero p)]
    norm_num
  rw [e]
  exact h

theorem nice_partV (b : ℕ) : Nice (p : ℝ) (partV p b) := by
  have hE := nice_of_modularForm E₄
  exact ((hE.widen (p := p)).pow 3).sub
    ((((((Nice.const (p : ℝ) (zeta p ^ (b * (p - 1)))).mul (nice_qPow (natCast_real_pos p) (p - 1))).mul
      (nice_uFun.widen (p := p))).mul ((hE.comp_matV (p := p) b).pow 3))).mul
      ((nice_uFun.comp_matV (p := p) b).inv (natCast_real_pos p) (fun τ => uFun_ne_zero _)
        (by rw [coeff_zero_uFun_matV]; exact one_ne_zero)))

theorem intQ_partV {R : Subring ℂ} (hz : zeta p ∈ R) (b : ℕ) : IntQ R (p : ℝ) (partV p b) := by
  have hpos := natCast_real_pos p
  have hE := nice_of_modularForm E₄
  have hEw := hE.widen (p := p)
  have hc := Nice.const (p : ℝ) (zeta p ^ (b * (p - 1)))
  have hq := nice_qPow hpos (p - 1)
  have huw := nice_uFun.widen (p := p)
  have hEV := hE.comp_matV (p := p) b
  have huV := nice_uFun.comp_matV (p := p) b
  have hinv := huV.inv hpos (fun τ => uFun_ne_zero _) (by rw [coeff_zero_uFun_matV]; exact one_ne_zero)
  refine IntQ.sub hpos (hEw.pow 3) (((((hc.mul hq).mul huw).mul (hEV.pow 3))).mul hinv)
    (IntQ.pow hpos hEw (IntQ.widen hE intQ_E₄) 3) ?_
  refine IntQ.mul hpos ((((hc.mul hq).mul huw).mul (hEV.pow 3))) hinv ?_ ?_
  · refine IntQ.mul hpos ((hc.mul hq).mul huw) (hEV.pow 3) ?_
      (IntQ.pow hpos hEV (IntQ.comp_matV hE intQ_E₄ hz b) 3)
    refine IntQ.mul hpos (hc.mul hq) huw ?_ (IntQ.widen nice_uFun intQ_uFun)
    exact IntQ.mul hpos hc hq (IntQ.const hpos (R.pow_mem hz _)) (intQ_qPow hpos (p - 1))
  · exact IntQ.inv hpos huV (fun τ => uFun_ne_zero _) (coeff_zero_uFun_matV p b)
      (IntQ.comp_matV nice_uFun intQ_uFun hz b)

theorem tendsto_partV (b : ℕ) : Tendsto (partV p b) atImInfty (𝓝 1) := by
  have hpos := natCast_real_pos p
  have hq : Tendsto (qPow (p : ℝ) (p - 1)) atImInfty (𝓝 ((0 : ℂ) ^ (p - 1))) :=
    (qParam_tendsto_atImInfty hpos).pow (p - 1)
  have h := (tendsto_E₄.pow 3).sub
    (((((tendsto_const_nhds (x := zeta p ^ (b * (p - 1)))).mul hq).mul tendsto_uFun).mul
      ((tendsto_E₄.comp (tendsto_matV_smul p (b : ℤ))).pow 3)).mul
      ((tendsto_uFun.comp (tendsto_matV_smul p (b : ℤ))).inv₀ one_ne_zero))
  have e : (1 : ℂ) = 1 ^ 3 - zeta p ^ (b * (p - 1)) * (0 : ℂ) ^ (p - 1) * 1 * 1 ^ 3 * 1⁻¹ := by
    rw [zero_pow (prime_sub_one_ne_zero p)]
    norm_num
  rw [e]
  exact h

/-! ### The product over the `p` points `V_b τ` -/

/-- `∏_b Δ (j − j∘V_b)`. -/
def prodV : ℍ → ℂ := ∏ x : ZMod p, partV p x.val

theorem prodV_eq (τ : ℍ) :
    prodV p τ = Δ τ ^ p * ∏ x : ZMod p, (kleinJ τ - kleinJ (matV p (x.val : ℤ) • τ)) := by
  unfold prodV
  rw [Finset.prod_apply, Finset.prod_congr rfl fun x _ => partV_eq p x.val τ, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ZMod.card]

theorem prodV_per (τ : ℍ) : prodV p ((1 : ℝ) +ᵥ τ) = prodV p τ := by
  rw [prodV_eq, prodV_eq, ← modular_T_smul, prodV_T, modular_T_smul, nice_Δ.per]

theorem nice_prodV_wide : Nice (p : ℝ) (prodV p) :=
  Nice.prod _ _ fun x _ => nice_partV p x.val

theorem nice_prodV : Nice 1 (prodV p) :=
  ⟨prodV_per p, (nice_prodV_wide p).hol, (nice_prodV_wide p).bdd⟩

theorem intQ_prodV {R : Subring ℂ} (hz : zeta p ∈ R) : IntQ R 1 (prodV p) :=
  IntQ.descend (nice_prodV p)
    (IntQ.prod (natCast_real_pos p) _ _ (fun x _ => nice_partV p x.val) fun x _ => intQ_partV p hz x.val)

theorem tendsto_prodV : Tendsto (prodV p) atImInfty (𝓝 1) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (ZMod p)) fun x _ => tendsto_partV p x.val
  rw [Finset.prod_const_one] at h
  have e : prodV p = fun τ => ∏ x : ZMod p, partV p x.val τ := by
    funext τ
    unfold prodV
    rw [Finset.prod_apply]
  rw [e]
  exact h

/-! ### J3. The form `Δ^{2p}·N_p` -/

/-- `Δ^{2p}·N_p`, as the product of its two series. -/
def normForm : ℍ → ℂ := partD p * prodV p

theorem normForm_eq (τ : ℍ) : normForm p τ = Δ τ ^ (2 * p) * jNorm p τ := by
  unfold normForm jNorm
  rw [Pi.mul_apply, partD_eq, prodV_eq, two_mul, pow_add]
  ring

theorem nice_normForm : Nice 1 (normForm p) := (nice_partD p).mul (nice_prodV p)

/-- **J3.** Every coefficient of `Δ^{2p}·N_p` lies in any subring that holds `e^{2πi/p}`. -/
theorem intQ_normForm {R : Subring ℂ} (hz : zeta p ∈ R) : IntQ R 1 (normForm p) :=
  IntQ.mul one_pos (nice_partD p) (nice_prodV p) (intQ_partD p) (intQ_prodV p hz)

theorem tendsto_normForm : Tendsto (normForm p) atImInfty (𝓝 (-1)) := by
  have h := (tendsto_partD p).mul (tendsto_prodV p)
  rw [mul_one] at h
  exact h

/-- **J3.** The constant coefficient of `Δ^{2p}·N_p` is `−1`. -/
theorem coeff_zero_normForm : (qExpansion 1 (normForm p)).coeff 0 = -1 :=
  (nice_normForm p).coeff_zero one_pos (tendsto_normForm p)

theorem normForm_slash (γ : SL(2, ℤ)) : normForm p ∣[(12 * ((2 * p : ℕ) : ℤ))] γ = normForm p := by
  funext τ
  obtain ⟨d, hd, hF, hs⟩ := exists_factor γ τ
  have h12 := hF 12 deltaMF
  rw [coe_deltaMF] at h12
  have e : d ^ (12 * ((2 * p : ℕ) : ℤ)) * d ^ (-(12 * ((2 * p : ℕ) : ℤ))) = 1 := by
    rw [← zpow_add₀ hd, add_neg_cancel, zpow_zero]
  rw [hs, normForm_eq, normForm_eq, jNorm_smul, h12, mul_pow, ← zpow_natCast (d ^ (12 : ℤ)) (2 * p), ← _root_.zpow_mul]
  linear_combination (Δ τ ^ (2 * p) * jNorm p τ) * e

/-- **J3.** `Δ^{2p}·N_p` as a modular form of weight `12·(2p)` and level one. -/
def normMF : ModularForm 𝒮ℒ (12 * ((2 * p : ℕ) : ℤ)) where
  toFun := normForm p
  slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ normForm_slash p γ
  holo' := (nice_normForm p).hol
  bdd_at_cusps' := fun {c} hc => by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [normForm_slash p γ]
    exact (nice_normForm p).bdd

theorem coe_normMF : (⇑(normMF p) : ℍ → ℂ) = normForm p := rfl

end Prime

end

end Aperanton.JNorm

#print axioms Aperanton.JNorm.kleinJ_smul
#print axioms Aperanton.JNorm.jNorm_smul
#print axioms Aperanton.JNorm.partD_eq
#print axioms Aperanton.JNorm.partV_eq
#print axioms Aperanton.JNorm.normForm_eq
#print axioms Aperanton.JNorm.intQ_normForm
#print axioms Aperanton.JNorm.coeff_zero_normForm
#print axioms Aperanton.JNorm.normMF
