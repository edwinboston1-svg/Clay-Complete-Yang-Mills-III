/-
  Aperanton/ConjugateForm.lean

  THE CONJUGATE OF A MODULAR FORM OF LEVEL ONE: `f ∣ J`, THE FORM WHOSE COEFFICIENTS ARE THE CONJUGATES OF THOSE
  OF `f`.  IT COMMUTES WITH THE HECKE OPERATORS.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 73, module C, items CF1 to CF3, staked at dc3c981876 before this file existed.  Seat bb5b99c7,
  2026-11-18.

  `J = (-1, 0; 0, 1)` is Mathlib's `UpperHalfPlane.J`; its determinant is `-1`, and Mathlib's slash action lets
  it act through the conjugation: `(f ∣[k] J) z = conj (f (J • z))`, `J • z = -conj z`.

  WHAT THIS FILE PROVES.
    CF1  `conjMF k f`, a modular form of weight `k` and level one, with `conjMF_apply`:
         `conjMF k f z = conj (f (J • z))`, and `coeffSeq_conjMF`: `coeffSeq (conjMF k f) n = conj (coeffSeq f n)`.
    CF2  `conjMF_add`, `conjMF_smul` (`conjMF k (c • f) = conj c • conjMF k f`), `conjMF_conjMF`,
         `isCuspForm_conjMF`.
    CF3  `heckeMF_conjMF`: `heckeMF p k (conjMF k f) = conjMF k (heckeMF p k f)` at every prime `p`.
    With them `eq_of_coeffSeq_eq`: two forms of level one with the same coefficients are equal.

  THE ROAD.  `S J S = J` and `T J T = J` in `GL₂(ℝ)`, so `f ∣ J` is invariant under the two generators;
  holomorphic by Mathlib's `MDifferentiable.slash`; `q(J • z) = conj (q(z))`, so the expansion of `f` at `J • z`,
  conjugated, is an expansion of `f ∣ J` at `z` with the conjugate coefficients, and it bounds the form at the
  cusp.  CF3 is read on the coefficients, `p^(k-1)` being real.

  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.PeriodIndependence

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.ConjugateForm

open UpperHalfPlane ModularForm Filter
open scoped MatrixGroups Manifold Topology ComplexConjugate
open Aperanton.HeckeSatake Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen
open Aperanton.EichlerPeriodWeightK Aperanton.HeckeEigenNonvanishing Aperanton.PeriodIndependence

noncomputable section

/-! ### A. The matrix `J` and the two generators -/

/-- `S J S = J`. -/
theorem S_mul_J_mul_S :
    Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S * J *
      Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S = J := by
  have h00 : ModularGroup.S 0 0 = 0 := rfl
  have h01 : ModularGroup.S 0 1 = -1 := rfl
  have h10 : ModularGroup.S 1 0 = 1 := rfl
  have h11 : ModularGroup.S 1 1 = 0 := rfl
  apply gl_eq
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, val_J, coe_mapGL,
    Matrix.mul_fin_two, Matrix.mul_fin_two, h00, h01, h10, h11]
  exact fin_two_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)

/-- `T J T = J`. -/
theorem T_mul_J_mul_T :
    Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T * J *
      Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T = J := by
  have t00 : ModularGroup.T 0 0 = 1 := rfl
  have t01 : ModularGroup.T 0 1 = 1 := rfl
  have t10 : ModularGroup.T 1 0 = 0 := rfl
  have t11 : ModularGroup.T 1 1 = 1 := rfl
  apply gl_eq
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, val_J, coe_mapGL,
    Matrix.mul_fin_two, Matrix.mul_fin_two, t00, t01, t10, t11]
  exact fin_two_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)

/-- The slash action of `J`: the conjugate of the value at `J • z`. -/
theorem slash_J_apply (k : ℤ) (f : ℍ → ℂ) (z : ℍ) : (f ∣[k] J) z = conj (f (J • z)) := by
  rw [ModularForm.slash_apply, sigma_J, denom_J, det_J]
  simp

/-- `q(J • z)` is the conjugate of `q(z)`. -/
theorem qParam_J (z : ℍ) :
    Function.Periodic.qParam 1 ((J • z : ℍ) : ℂ) = conj (Function.Periodic.qParam 1 (z : ℂ)) := by
  rw [coe_J_smul, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_conj]
  congr 1
  rw [map_div₀, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

/-! ### B. The function `f ∣ J` -/

section Function

variable {k : ℤ} {f : ℍ → ℂ}

theorem conj_slash_S (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    (f ∣[k] J) ∣[k] ModularGroup.S = f ∣[k] J := by
  change (f ∣[k] J) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) = f ∣[k] J
  have h : f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S * J *
      Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) = f ∣[k] J := by
    rw [S_mul_J_mul_S]
  rw [SlashAction.slash_mul, SlashAction.slash_mul, slash_mapGL_eq hf] at h
  exact h

theorem conj_slash_T (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    (f ∣[k] J) ∣[k] ModularGroup.T = f ∣[k] J := by
  change (f ∣[k] J) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) = f ∣[k] J
  have h : f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T * J *
      Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) = f ∣[k] J := by
    rw [T_mul_J_mul_T]
  rw [SlashAction.slash_mul, SlashAction.slash_mul, slash_mapGL_eq hf] at h
  exact h

/-- If `f` is invariant under the weight-`k` action of `SL₂(ℤ)`, so is `f ∣ J`. -/
theorem conj_slash_invariant (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (γ : SL(2, ℤ)) :
    (f ∣[k] J) ∣[k] γ = f ∣[k] J :=
  SlashInvariantForm.slash_action_generators_SL2Z (conj_slash_S hf) (conj_slash_T hf) γ

end Function

/-- The expansion of `f ∣ J`, with the conjugate coefficients. -/
theorem hasSum_conj_coeff {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    HasSum (fun n ↦ conj (coeffSeq f n) * Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (((⇑f) ∣[k] J) z) := by
  have h : HasSum (fun n ↦ coeffSeq f n * Function.Periodic.qParam 1 ((J • z : ℍ) : ℂ) ^ n)
      (f (J • z)) := hasSum_coeff f (J • z)
  have h2 := h.map (starRingEnd ℂ) Complex.continuous_conj
  have e : (fun n ↦ conj (coeffSeq f n) * Function.Periodic.qParam 1 (z : ℂ) ^ n) =
      (starRingEnd ℂ) ∘ fun n ↦ coeffSeq f n * Function.Periodic.qParam 1 ((J • z : ℍ) : ℂ) ^ n := by
    funext n
    rw [Function.comp_apply, map_mul, map_pow, qParam_J, Complex.conj_conj]
  rw [slash_J_apply, e]
  exact h2

/-! ### C. CF1: the conjugate form -/

/-- **CF1.** The conjugate form `f ∣ J`. -/
def conjMF (k : ℤ) (f : ModularForm 𝒮ℒ k) : ModularForm 𝒮ℒ k where
  toFun := (⇑f) ∣[k] J
  slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ conj_slash_invariant (slash_SL f) γ
  holo' := f.holo'.slash k J
  bdd_at_cusps' := fun {c} hc => by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [conj_slash_invariant (slash_SL f) γ]
    exact isBoundedAtImInfty_of_hasSum_qExpansion one_pos
      (c := fun n ↦ conj (coeffSeq f n)) (hasSum_conj_coeff f)

/-- **CF1.** The value of the conjugate form. -/
theorem conjMF_apply {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    conjMF k f z = conj (f (J • z)) :=
  slash_J_apply k (⇑f) z

/-- **CF1.** The coefficients of the conjugate form are the conjugates of the coefficients. -/
theorem coeffSeq_conjMF {k : ℤ} (f : ModularForm 𝒮ℒ k) (n : ℕ) :
    coeffSeq (conjMF k f) n = conj (coeffSeq f n) :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (f := conjMF k f) (c := fun n ↦ conj (coeffSeq f n)) (hasSum_conj_coeff f) n).symm

/-! ### D. CF2 -/

/-- Two modular forms of level one with the same coefficients are equal. -/
theorem eq_of_coeffSeq_eq {k : ℤ} {f g : ModularForm 𝒮ℒ k}
    (h : ∀ n : ℕ, coeffSeq f n = coeffSeq g n) : f = g := by
  have h0 : f + (-1 : ℂ) • g = 0 := by
    apply eq_zero_of_coeffSeq_eq_zero
    intro n
    rw [coeffSeq_add, coeffSeq_smul, h n]
    ring
  calc f = f + (-1 : ℂ) • g + g := by rw [add_assoc, neg_one_smul, neg_add_cancel, add_zero]
    _ = g := by rw [h0, zero_add]

/-- **CF2.** -/
theorem conjMF_add {k : ℤ} (f g : ModularForm 𝒮ℒ k) :
    conjMF k (f + g) = conjMF k f + conjMF k g := by
  ext z
  have e : (conjMF k f + conjMF k g) z = conjMF k f z + conjMF k g z := rfl
  have e' : (f + g) (J • z) = f (J • z) + g (J • z) := rfl
  rw [e, conjMF_apply, conjMF_apply, conjMF_apply, e', map_add]

/-- **CF2.** The conjugate form is conjugate-linear. -/
theorem conjMF_smul {k : ℤ} (c : ℂ) (f : ModularForm 𝒮ℒ k) :
    conjMF k (c • f) = conj c • conjMF k f := by
  ext z
  have e : (conj c • conjMF k f) z = conj c * conjMF k f z := rfl
  have e' : (c • f) (J • z) = c * f (J • z) := rfl
  rw [e, conjMF_apply, conjMF_apply, e', map_mul]

/-- **CF2.** The conjugate form is an involution. -/
theorem conjMF_conjMF {k : ℤ} (f : ModularForm 𝒮ℒ k) : conjMF k (conjMF k f) = f := by
  ext z
  have e : J • J • z = z := by rw [← mul_smul, ← sq, J_sq, one_smul]
  rw [conjMF_apply, conjMF_apply, Complex.conj_conj, e]

theorem conjMF_zero (k : ℤ) : conjMF k (0 : ModularForm 𝒮ℒ k) = 0 := by
  have h := conjMF_smul (0 : ℂ) (0 : ModularForm 𝒮ℒ k)
  rw [zero_smul, map_zero, zero_smul] at h
  exact h

theorem conjMF_eq_zero_iff {k : ℤ} (f : ModularForm 𝒮ℒ k) : conjMF k f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have h2 := congrArg (conjMF k) h
    rw [conjMF_conjMF, conjMF_zero] at h2
    exact h2
  · intro h
    rw [h, conjMF_zero]

/-- **CF2.** The conjugate form of a cusp form is a cusp form, and conversely. -/
theorem isCuspForm_conjMF {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    IsCuspForm (conjMF k f) ↔ IsCuspForm f := by
  rw [isCuspForm_iff_coeffZero_eq_zero, isCuspForm_iff_coeffZero_eq_zero]
  have h := coeffSeq_conjMF f 0
  unfold coeffSeq at h
  rw [h]
  exact map_eq_zero _

/-! ### E. CF3: the Hecke operators -/

/-- **CF3.** The conjugate form commutes with the Hecke operator of every prime. -/
theorem heckeMF_conjMF (p : ℕ) [Fact p.Prime] {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    heckeMF p k (conjMF k f) = conjMF k (heckeMF p k f) := by
  apply eq_of_coeffSeq_eq
  intro n
  have hc : conj ((p : ℂ) ^ (k - 1)) = (p : ℂ) ^ (k - 1) := by
    rw [map_zpow₀, Complex.conj_natCast]
  have hL : coeffSeq (heckeMF p k (conjMF k f)) n =
      conj (coeffSeq f (p * n)) +
        (if p ∣ n then (p : ℂ) ^ (k - 1) * conj (coeffSeq f (n / p)) else 0) := by
    rw [coeffSeq_heckeMF, heckeOp_one_apply, coeffSeq_conjMF, coeffSeq_conjMF]
  have hR : coeffSeq (conjMF k (heckeMF p k f)) n =
      conj (coeffSeq f (p * n) +
        (if p ∣ n then (p : ℂ) ^ (k - 1) * coeffSeq f (n / p) else 0)) := by
    rw [coeffSeq_conjMF, coeffSeq_heckeMF, heckeOp_one_apply]
  rw [hL, hR, map_add]
  split_ifs with hd
  · rw [map_mul, hc]
  · rw [map_zero]

end

end Aperanton.ConjugateForm
