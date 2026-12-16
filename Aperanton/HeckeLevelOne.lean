/-
  Aperanton/HeckeLevelOne.lean

  THE HECKE OPERATOR OF A PRIME ON THE MODULAR FORMS OF LEVEL ONE, AND ITS ACTION ON `q`-EXPANSIONS.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 13.2, items T0 to T3, staked at 568ee8c63e before this file existed.  Seat iii-6f, 2026-11-16.
  It is step R1 of the head item of 13.1 (the law of `Δ` at every prime); it does not prove that law.

  `p` is a prime, `k` an integer.  `matD p = [[p, 0], [0, 1]]` and `matV p m = [[1, m], [0, p]]` in `GL₂(ℝ)`.

  WHAT THIS FILE PROVES.
    T0  `heckeFun p k f = f ∣[k] matD p + ∑ x : ZMod p, f ∣[k] matV p x.val`, and at every point
        `heckeFun p k f z = p^(k-1) * f (matD p • z) + p⁻¹ * ∑ b < p, f (matV p b • z)` (`heckeFun_apply`),
        with `matD p • z = p * z` and `matV p m • z = (z + m) / p`.
    T1  `heckeFun_slash_invariant`: if `f` is invariant under the weight-`k` action of `SL₂(ℤ)`, so is `heckeFun p k f`.
    T2  `heckeMF p k`: a linear endomorphism of `ModularForm 𝒮ℒ k`; `heckeMF_isCuspForm`: it preserves the cusp forms.
    T3  `qExpansion_heckeMF`: the coefficients of `heckeMF p k f` are `heckeOp p (p^(k-1)) 1` of the coefficients of `f`,
        at every index, zero included.  `heckeOp` is the operator on sequences of `HeckeSatakeRankOne`.

  THE ROAD.  The invariance is the classical permutation of the `p + 1` cosets: `D·S = S·V₀`, `V₀·S = S·D`,
  `V_b·S = γ·V_{b'}` with `b·b' ≡ -1 (mod p)` and `γ ∈ SL₂(ℤ)`; `D·T = T^p·D`, `V_b·T = V_{b+1}`, and `V_{n + j·p} = T^j·V_n`.
  The bridge is the sum of the `p`-th roots of unity.  Boundedness at the cusp is read off the `q`-expansion.

  Textbook mathematics (Hecke 1937), W = 0: the claim is the build.  Mathlib at this pin has no Hecke operator on
  modular forms.
-/
module

public import Mathlib
public import Aperanton.HeckeSatakeRankOne

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.HeckeLevelOne

open UpperHalfPlane ModularForm Matrix Filter
open scoped MatrixGroups Manifold Topology
open Aperanton.HeckeSatake

noncomputable section

/-! ### The matrices -/

section Matrices

variable (p : ℕ) [hp : Fact p.Prime]

theorem natCast_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos

theorem natCast_complex_ne_zero : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero

/-- `D = [[p, 0], [0, 1]]`. -/
def matD : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1] (by
    rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact (natCast_real_pos p).ne')

/-- `V_m = [[1, m], [0, p]]`. -/
def matV (m : ℤ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (m : ℝ); 0, (p : ℝ)] (by
    rw [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero]
    exact (natCast_real_pos p).ne')

theorem coe_matD :
    ((matD p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := rfl

theorem coe_matV (m : ℤ) :
    ((matV p m : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (m : ℝ); 0, (p : ℝ)] := rfl

theorem det_matD : (matD p).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_matD, Matrix.det_fin_two_of, mul_one, mul_zero,
    sub_zero]

theorem det_matV (m : ℤ) : (matV p m).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_matV, Matrix.det_fin_two_of, one_mul, mul_zero,
    sub_zero]

theorem coe_matD_smul (z : ℍ) : ((matD p • z : ℍ) : ℂ) = (p : ℂ) * z := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [det_matD]; exact natCast_real_pos p)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, coe_matD]

theorem coe_matV_smul (m : ℤ) (z : ℍ) : ((matV p m • z : ℍ) : ℂ) = ((z : ℂ) + m) / p := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [det_matV]; exact natCast_real_pos p)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, coe_matV]

theorem slash_matD_apply (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] matD p) z = (p : ℂ) ^ (k - 1) * f (matD p • z) := by
  have hσ : σ (matD p) = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold σ
    rw [ifPos (by rw [det_matD]; exact natCast_real_pos p)]
  have hden : denom (matD p) z = 1 := by simp [UpperHalfPlane.denom, coe_matD]
  rw [ModularForm.slash_apply, hσ, det_matD, hden, abs_of_pos (natCast_real_pos p), _root_.one_zpow,
    mul_one, ContinuousAlgEquiv.refl_apply, Complex.ofReal_natCast, mul_comm]

theorem slash_matV_apply (k : ℤ) (f : ℍ → ℂ) (m : ℤ) (z : ℍ) :
    (f ∣[k] matV p m) z = (p : ℂ)⁻¹ * f (matV p m • z) := by
  have hσ : σ (matV p m) = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold σ
    rw [ifPos (by rw [det_matV]; exact natCast_real_pos p)]
  have hden : denom (matV p m) z = (p : ℂ) := by simp [UpperHalfPlane.denom, coe_matV]
  have hp0 := natCast_complex_ne_zero p
  have hpow : (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) = (p : ℂ)⁻¹ := by
    rw [← zpow_add₀ hp0, show k - 1 + -k = -1 by ring, _root_.zpow_neg_one]
  rw [ModularForm.slash_apply, hσ, det_matV, hden, abs_of_pos (natCast_real_pos p),
    ContinuousAlgEquiv.refl_apply, Complex.ofReal_natCast, mul_assoc, hpow, mul_comm]

/-! ### The coset identities in `GL₂(ℝ)` -/

theorem gl_eq {A B : GL (Fin 2) ℝ} (h : (A : Matrix (Fin 2) (Fin 2) ℝ) = B) : A = B :=
  Units.ext h

theorem fin_two_eq {a b c d a' b' c' d' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) = !![a', b'; c', d'] := by
  rw [h1, h2, h3, h4]

theorem coe_mapGL (γ : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      = !![((γ 0 0 : ℤ) : ℝ), ((γ 0 1 : ℤ) : ℝ); ((γ 1 0 : ℤ) : ℝ), ((γ 1 1 : ℤ) : ℝ)] := by
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem T_zpow_apply (j : ℤ) :
    (ModularGroup.T ^ j) 0 0 = 1 ∧ (ModularGroup.T ^ j) 0 1 = j ∧ (ModularGroup.T ^ j) 1 0 = 0 ∧
      (ModularGroup.T ^ j) 1 1 = 1 := by
  have h := ModularGroup.coe_T_zpow j
  have e : ∀ i i' : Fin 2,
      (ModularGroup.T ^ j) i i' = (!![1, j; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i i' :=
    fun i i' => by rw [← h]
  exact ⟨e 0 0, e 0 1, e 1 0, e 1 1⟩

/-- The element of `SL₂(ℤ)` that carries `V_{b'}` to `V_b·S`, for `b·b' + 1 = p·c`. -/
def gammaS (b b' c : ℤ) (h : b * b' + 1 = (p : ℤ) * c) : SL(2, ℤ) :=
  ⟨!![b, -c; (p : ℤ), -b'], by
    rw [Matrix.det_fin_two_of]
    linear_combination (-1 : ℤ) * h⟩

theorem matD_mul_S :
    matD p * Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S
      = Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S * matV p 0 := by
  have h00 : ModularGroup.S 0 0 = 0 := rfl
  have h01 : ModularGroup.S 0 1 = -1 := rfl
  have h10 : ModularGroup.S 1 0 = 1 := rfl
  have h11 : ModularGroup.S 1 1 = 0 := rfl
  apply gl_eq
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, coe_matD, coe_matV,
    coe_mapGL, Matrix.mul_fin_two, Matrix.mul_fin_two, h00, h01, h10, h11]
  exact fin_two_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)

theorem matV_zero_mul_S :
    matV p 0 * Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S
      = Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S * matD p := by
  have h00 : ModularGroup.S 0 0 = 0 := rfl
  have h01 : ModularGroup.S 0 1 = -1 := rfl
  have h10 : ModularGroup.S 1 0 = 1 := rfl
  have h11 : ModularGroup.S 1 1 = 0 := rfl
  apply gl_eq
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, coe_matD, coe_matV,
    coe_mapGL, Matrix.mul_fin_two, Matrix.mul_fin_two, h00, h01, h10, h11]
  exact fin_two_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)

theorem matV_mul_S (b b' c : ℤ) (h : b * b' + 1 = (p : ℤ) * c) :
    matV p b * Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S
      = Matrix.SpecialLinearGroup.mapGL ℝ (gammaS p b b' c h) * matV p b' := by
  have h00 : ModularGroup.S 0 0 = 0 := rfl
  have h01 : ModularGroup.S 0 1 = -1 := rfl
  have h10 : ModularGroup.S 1 0 = 1 := rfl
  have h11 : ModularGroup.S 1 1 = 0 := rfl
  have g00 : (gammaS p b b' c h) 0 0 = b := rfl
  have g01 : (gammaS p b b' c h) 0 1 = -c := rfl
  have g10 : (gammaS p b b' c h) 1 0 = (p : ℤ) := rfl
  have g11 : (gammaS p b b' c h) 1 1 = -b' := rfl
  have hR : (b : ℝ) * b' + 1 = (p : ℝ) * c := by exact_mod_cast h
  apply gl_eq
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, coe_matV, coe_matV,
    coe_mapGL, coe_mapGL, Matrix.mul_fin_two, Matrix.mul_fin_two, h00, h01, h10, h11, g00, g01,
    g10, g11]
  refine fin_two_eq ?_ ?_ ?_ ?_
  · push_cast; ring
  · push_cast; linear_combination (-1 : ℝ) * hR
  · push_cast; ring
  · push_cast; ring

theorem matD_mul_T :
    matD p * Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T
      = Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ (p : ℤ)) * matD p := by
  have t00 : ModularGroup.T 0 0 = 1 := rfl
  have t01 : ModularGroup.T 0 1 = 1 := rfl
  have t10 : ModularGroup.T 1 0 = 0 := rfl
  have t11 : ModularGroup.T 1 1 = 1 := rfl
  obtain ⟨z00, z01, z10, z11⟩ := T_zpow_apply (p : ℤ)
  apply gl_eq
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, coe_matD, coe_mapGL,
    coe_mapGL, Matrix.mul_fin_two, Matrix.mul_fin_two, t00, t01, t10, t11, z00, z01, z10, z11]
  exact fin_two_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)

theorem matV_mul_T (m : ℤ) :
    matV p m * Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T = matV p (m + 1) := by
  have t00 : ModularGroup.T 0 0 = 1 := rfl
  have t01 : ModularGroup.T 0 1 = 1 := rfl
  have t10 : ModularGroup.T 1 0 = 0 := rfl
  have t11 : ModularGroup.T 1 1 = 1 := rfl
  apply gl_eq
  rw [Matrix.GeneralLinearGroup.coe_mul, coe_matV, coe_matV, coe_mapGL, Matrix.mul_fin_two, t00,
    t01, t10, t11]
  exact fin_two_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)

theorem matV_eq_T_zpow_mul (n j : ℤ) :
    matV p (n + j * p)
      = Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ j) * matV p n := by
  obtain ⟨z00, z01, z10, z11⟩ := T_zpow_apply j
  apply gl_eq
  rw [Matrix.GeneralLinearGroup.coe_mul, coe_matV, coe_matV, coe_mapGL, Matrix.mul_fin_two, z00,
    z01, z10, z11]
  exact fin_two_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)

end Matrices

/-! ### The operator on functions, and its invariance -/

section Operator

variable (p : ℕ) [hp : Fact p.Prime]

/-- **T0.** The Hecke operator of the prime `p` in weight `k`, on functions on the upper half plane. -/
def heckeFun (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  f ∣[k] matD p + ∑ x : ZMod p, f ∣[k] matV p (x.val : ℤ)

/-- **T0, at a point.** -/
theorem heckeFun_apply (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    heckeFun p k f z = (p : ℂ) ^ (k - 1) * f (matD p • z)
      + (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (matV p (b : ℤ) • z) := by
  unfold heckeFun
  rw [Pi.add_apply, Finset.sum_apply, slash_matD_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij (fun x => x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro x _ y _ h
    exact ZMod.val_injective p h
  · intro b hb
    exact ⟨(b : ZMod p), Finset.mem_coe.mpr (Finset.mem_univ _),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hb))⟩
  · intro x _
    exact slash_matV_apply p k f _ z

theorem sum_slash {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) (k : ℤ) (g : GL (Fin 2) ℝ) :
    (∑ i ∈ s, F i) ∣[k] g = ∑ i ∈ s, F i ∣[k] g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, SlashAction.zero_slash]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SlashAction.add_slash, ih]

variable {p} {k : ℤ} {f : ℍ → ℂ}

theorem slash_mapGL_eq (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (γ : SL(2, ℤ)) :
    f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ) = f := hf γ

theorem slash_matV_congr (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) {m n : ℤ}
    (h : (p : ℤ) ∣ m - n) : f ∣[k] matV p m = f ∣[k] matV p n := by
  obtain ⟨j, hj⟩ := h
  have hm : m = n + j * p := by linear_combination hj
  rw [hm, matV_eq_T_zpow_mul, SlashAction.slash_mul, slash_mapGL_eq hf]

theorem heckeFun_slash_T (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    heckeFun p k f ∣[k] ModularGroup.T = heckeFun p k f := by
  change heckeFun p k f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) = heckeFun p k f
  have h1 : (f ∣[k] matD p) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T)
      = f ∣[k] matD p := by
    rw [← SlashAction.slash_mul, matD_mul_T, SlashAction.slash_mul, slash_mapGL_eq hf]
  have h2 : ∀ x : ZMod p,
      (f ∣[k] matV p (x.val : ℤ)) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T)
        = f ∣[k] matV p ((x + 1).val : ℤ) := by
    intro x
    rw [← SlashAction.slash_mul, matV_mul_T]
    apply slash_matV_congr hf
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  unfold heckeFun
  rw [SlashAction.add_slash, sum_slash, h1, Finset.sum_congr rfl fun x _ => h2 x]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) fun x => f ∣[k] matV p (x.val : ℤ)

theorem heckeFun_slash_S (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    heckeFun p k f ∣[k] ModularGroup.S = heckeFun p k f := by
  change heckeFun p k f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) = heckeFun p k f
  have hD : (f ∣[k] matD p) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)
      = f ∣[k] matV p 0 := by
    rw [← SlashAction.slash_mul, matD_mul_S, SlashAction.slash_mul, slash_mapGL_eq hf]
  have hV0 : (f ∣[k] matV p 0) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)
      = f ∣[k] matD p := by
    rw [← SlashAction.slash_mul, matV_zero_mul_S, SlashAction.slash_mul, slash_mapGL_eq hf]
  have hVx : ∀ x : ZMod p, x ≠ 0 →
      (f ∣[k] matV p (x.val : ℤ)) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)
        = f ∣[k] matV p ((-x⁻¹).val : ℤ) := by
    intro x hx
    have hdvd : (p : ℤ) ∣ (x.val : ℤ) * ((-x⁻¹).val : ℤ) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hx, neg_add_cancel]
    obtain ⟨c, hc⟩ := hdvd
    rw [← SlashAction.slash_mul, matV_mul_S p _ _ c hc, SlashAction.slash_mul, slash_mapGL_eq hf]
  have h0 : (((0 : ZMod p).val : ℕ) : ℤ) = 0 := by rw [ZMod.val_zero, Nat.cast_zero]
  have hsum : ∑ x : ZMod p,
      (f ∣[k] matV p (x.val : ℤ)) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)
        = f ∣[k] matD p + ∑ x ∈ Finset.univ.erase (0 : ZMod p), f ∣[k] matV p (x.val : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), h0, hV0]
    congr 1
    refine Finset.sum_nbij' (fun x => -x⁻¹) (fun x => -x⁻¹) ?_ ?_ ?_ ?_ ?_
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
      exact hVx x (Finset.ne_of_mem_erase hx)
  unfold heckeFun
  rw [SlashAction.add_slash, sum_slash, hD, hsum,
    ← Finset.add_sum_erase Finset.univ (fun x : ZMod p => f ∣[k] matV p (x.val : ℤ))
      (Finset.mem_univ (0 : ZMod p)), h0]
  abel

/-- **T1.** The operator preserves the invariance under `SL₂(ℤ)`. -/
theorem heckeFun_slash_invariant (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (γ : SL(2, ℤ)) :
    heckeFun p k f ∣[k] γ = heckeFun p k f :=
  SlashInvariantForm.slash_action_generators_SL2Z (heckeFun_slash_S hf) (heckeFun_slash_T hf) γ

end Operator

/-! ### The `q`-expansion -/

section QExpansion

variable (p : ℕ) [hp : Fact p.Prime]

theorem qParam_matD (τ : ℍ) :
    Function.Periodic.qParam 1 ((matD p • τ : ℍ) : ℂ) = Function.Periodic.qParam 1 (τ : ℂ) ^ p := by
  rw [coe_matD_smul, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem qParam_matV (b : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 ((matV p (b : ℤ) • τ : ℍ) : ℂ)
      = Function.Periodic.qParam (p : ℝ) (τ : ℂ) * Complex.exp (2 * Real.pi * Complex.I / p) ^ b := by
  rw [coe_matV_smul, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem qParam_p_pow (τ : ℍ) :
    Function.Periodic.qParam (p : ℝ) (τ : ℂ) ^ p = Function.Periodic.qParam 1 (τ : ℂ) := by
  have hp0 := natCast_complex_ne_zero p
  rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem sum_exp_pow (n : ℕ) :
    ∑ b ∈ Finset.range p, (Complex.exp (2 * Real.pi * Complex.I / p) ^ b) ^ n
      = if p ∣ n then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  have hswap : ∀ b : ℕ, (Complex.exp (2 * Real.pi * Complex.I / p) ^ b) ^ n
      = (Complex.exp (2 * Real.pi * Complex.I / p) ^ n) ^ b :=
    fun b => by rw [← pow_mul, ← pow_mul, mul_comm b n]
  rw [Finset.sum_congr rfl fun b _ => hswap b]
  by_cases hn : p ∣ n
  · rw [ifPos hn, (hζ.pow_eq_one_iff_dvd n).mpr hn]
    simp
  · rw [ifNeg hn]
    have hcop : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hn).symm
    exact (hζ.pow_of_coprime n hcop).geom_sum_eq_zero hp.out.one_lt

/-- The `q`-expansion of `heckeFun p k f`, from that of `f`. -/
theorem hasSum_heckeFun (k : ℤ) {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hfs : ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 (τ : ℂ) ^ n) (f τ))
    (τ : ℍ) :
    HasSum
      (fun n => heckeOp p ((p : ℂ) ^ (k - 1)) 1 a n * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (heckeFun p k f τ) := by
  have hp0 : 0 < p := hp.out.pos
  have hpc : (p : ℂ) ≠ 0 := natCast_complex_ne_zero p
  have hinj : Function.Injective (fun j : ℕ => p * j) :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hp0 h
  have hnot : ∀ n : ℕ, n ∉ Set.range (fun j : ℕ => p * j) → ¬ p ∣ n :=
    fun n hn ⟨i, hi⟩ => hn ⟨i, hi.symm⟩
  -- the term of `D`
  have h1 : HasSum
      (fun n : ℕ => if p ∣ n then
        (p : ℂ) ^ (k - 1) * a (n / p) * Function.Periodic.qParam 1 (τ : ℂ) ^ n else 0)
      ((p : ℂ) ^ (k - 1) * f (matD p • τ)) := by
    refine (Function.Injective.hasSum_iff hinj fun n hn => ifNeg (hnot n hn)).mp ?_
    have hD := (hfs (matD p • τ)).mul_left ((p : ℂ) ^ (k - 1))
    rw [qParam_matD] at hD
    have hfun : ((fun n : ℕ => if p ∣ n then
          (p : ℂ) ^ (k - 1) * a (n / p) * Function.Periodic.qParam 1 (τ : ℂ) ^ n else 0) ∘
        fun j : ℕ => p * j)
        = fun n => (p : ℂ) ^ (k - 1) * (a n * (Function.Periodic.qParam 1 (τ : ℂ) ^ p) ^ n) := by
      funext n
      rw [Function.comp_apply, ifPos (Dvd.intro n rfl), Nat.mul_div_cancel_left n hp0, pow_mul]
      ring
    rw [hfun]
    exact hD
  -- the terms of the `V_b`
  have hinner : ∀ n : ℕ,
      ∑ b ∈ Finset.range p, a n * Function.Periodic.qParam 1 ((matV p (b : ℤ) • τ : ℍ) : ℂ) ^ n
        = if p ∣ n then (p : ℂ) * (a n * Function.Periodic.qParam 1 (τ : ℂ) ^ (n / p)) else 0 := by
    intro n
    have hterm : ∀ b ∈ Finset.range p,
        a n * Function.Periodic.qParam 1 ((matV p (b : ℤ) • τ : ℍ) : ℂ) ^ n
          = a n * Function.Periodic.qParam (p : ℝ) (τ : ℂ) ^ n *
              (Complex.exp (2 * Real.pi * Complex.I / p) ^ b) ^ n := by
      intro b _
      rw [qParam_matV, mul_pow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_exp_pow]
    by_cases hn : p ∣ n
    · obtain ⟨j, rfl⟩ := hn
      rw [ifPos (Dvd.intro j rfl), ifPos (Dvd.intro j rfl), Nat.mul_div_cancel_left j hp0, pow_mul,
        qParam_p_pow]
      ring
    · rw [ifNeg hn, ifNeg hn, mul_zero]
  have h2 : HasSum (fun j : ℕ => a (p * j) * Function.Periodic.qParam 1 (τ : ℂ) ^ j)
      ((p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (matV p (b : ℤ) • τ)) := by
    have hsum : HasSum
        (fun n => ∑ b ∈ Finset.range p,
          a n * Function.Periodic.qParam 1 ((matV p (b : ℤ) • τ : ℍ) : ℂ) ^ n)
        (∑ b ∈ Finset.range p, f (matV p (b : ℤ) • τ)) :=
      hasSum_sum fun b _ => hfs (matV p (b : ℤ) • τ)
    rw [funext hinner] at hsum
    have h3 := (Function.Injective.hasSum_iff hinj fun n hn => ifNeg (hnot n hn)).mpr hsum
    have hfun : ((fun n : ℕ => if p ∣ n then
          (p : ℂ) * (a n * Function.Periodic.qParam 1 (τ : ℂ) ^ (n / p)) else 0) ∘
        fun j : ℕ => p * j)
        = fun j => (p : ℂ) * (a (p * j) * Function.Periodic.qParam 1 (τ : ℂ) ^ j) := by
      funext j
      rw [Function.comp_apply, ifPos (Dvd.intro j rfl), Nat.mul_div_cancel_left j hp0]
    rw [hfun] at h3
    have h4 := h3.mul_left ((p : ℂ)⁻¹)
    have hfun' : (fun j : ℕ =>
          (p : ℂ)⁻¹ * ((p : ℂ) * (a (p * j) * Function.Periodic.qParam 1 (τ : ℂ) ^ j)))
        = fun j => a (p * j) * Function.Periodic.qParam 1 (τ : ℂ) ^ j := by
      funext j
      rw [← mul_assoc, inv_mul_cancel₀ hpc, one_mul]
    rw [hfun'] at h4
    exact h4
  have h := h1.add h2
  rw [← heckeFun_apply] at h
  have hfun : (fun n : ℕ =>
        (if p ∣ n then
          (p : ℂ) ^ (k - 1) * a (n / p) * Function.Periodic.qParam 1 (τ : ℂ) ^ n else 0)
        + a (p * n) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      = fun n => heckeOp p ((p : ℂ) ^ (k - 1)) 1 a n * Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
    funext n
    rw [heckeOp_one_apply]
    by_cases hn : p ∣ n
    · rw [ifPos hn, ifPos hn]
      ring
    · rw [ifNeg hn, ifNeg hn]
      ring
  rw [hfun] at h
  exact h

end QExpansion

/-! ### The operator on modular forms -/

section Forms

variable (p : ℕ) [hp : Fact p.Prime]

theorem mdiff_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) (h : ∀ i ∈ s, MDiff (F i)) :
    MDiff (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ => mdifferentiableAt_const
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem slash_SL {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) : (⇑f) ∣[k] γ = ⇑f :=
  SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)

theorem hasSum_coeff {k : ℤ} (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    HasSum (fun n => PowerSeries.coeff n (qExpansion 1 f) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (f τ) :=
  ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ

/-- **T2.** The Hecke operator `T_p` on the modular forms of weight `k` and level one. -/
def heckeMF (k : ℤ) : ModularForm 𝒮ℒ k →ₗ[ℂ] ModularForm 𝒮ℒ k where
  toFun f :=
    { toFun := heckeFun p k f
      slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ heckeFun_slash_invariant (slash_SL f) γ
      holo' := (f.holo'.slash k (matD p)).add
        (mdiff_sum _ _ fun x _ => f.holo'.slash k (matV p (x.val : ℤ)))
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [heckeFun_slash_invariant (slash_SL f) γ]
        exact isBoundedAtImInfty_of_hasSum_qExpansion one_pos
          (c := heckeOp p ((p : ℂ) ^ (k - 1)) 1 fun m => PowerSeries.coeff m (qExpansion 1 f))
          (hasSum_heckeFun p k (hasSum_coeff f)) }
  map_add' f g := by
    ext z
    have e : ∀ w : ℍ, (f + g) w = f w + g w := fun w => rfl
    change heckeFun p k (⇑(f + g)) z = heckeFun p k f z + heckeFun p k g z
    rw [heckeFun_apply, heckeFun_apply, heckeFun_apply]
    simp only [e, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext z
    have e : ∀ w : ℍ, (c • f) w = c * f w := fun w => rfl
    change heckeFun p k (⇑(c • f)) z = c * heckeFun p k f z
    rw [heckeFun_apply, heckeFun_apply]
    simp only [e, ← Finset.mul_sum]
    ring

theorem heckeMF_apply (k : ℤ) (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    heckeMF p k f z = heckeFun p k f z := rfl

/-- **T3 (the bridge).** The coefficients of `T_p f` are the operator of `HeckeSatakeRankOne` on the
coefficients of `f`, with `c = p ^ (k - 1)`, at every index. -/
theorem qExpansion_heckeMF (k : ℤ) (f : ModularForm 𝒮ℒ k) (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 (heckeMF p k f))
      = heckeOp p ((p : ℂ) ^ (k - 1)) 1 (fun m => PowerSeries.coeff m (qExpansion 1 f)) n :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (f := heckeMF p k f)
    (c := heckeOp p ((p : ℂ) ^ (k - 1)) 1 fun m => PowerSeries.coeff m (qExpansion 1 f))
    (hasSum_heckeFun p k (hasSum_coeff f)) n).symm

/-- **T2, second half.** The operator preserves the cusp forms. -/
theorem heckeMF_isCuspForm (k : ℤ) {f : ModularForm 𝒮ℒ k} (hf : IsCuspForm f) :
    IsCuspForm (heckeMF p k f) := by
  rw [isCuspForm_iff_coeffZero_eq_zero] at hf ⊢
  rw [qExpansion_heckeMF, heckeOp_one_apply]
  simp [hf]

end Forms

end

end Aperanton.HeckeLevelOne

#print axioms Aperanton.HeckeLevelOne.heckeFun_apply
#print axioms Aperanton.HeckeLevelOne.heckeFun_slash_invariant
#print axioms Aperanton.HeckeLevelOne.hasSum_heckeFun
#print axioms Aperanton.HeckeLevelOne.heckeMF
#print axioms Aperanton.HeckeLevelOne.qExpansion_heckeMF
#print axioms Aperanton.HeckeLevelOne.heckeMF_isCuspForm
