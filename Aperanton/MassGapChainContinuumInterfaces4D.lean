/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClaySpecRealTime4D

/-!
# Genuine 4D Schwartz Field-Algebra `MassGapChain.EuclideanDatum`, 4-Point Ursell Polarization,
  and Continuum Interface Discharges (`Aperanton.MassGapChainContinuumInterfaces4D`)

Preregistered strictly before code in:
  `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, §7
  (commit `902c7b8552`, `MINUS=0`).

Serves Coordinator `#359` Item 4 (WALL I):
- `MGCI1` (`symRot4D`, `symTr4D`, `IsEuclideanFieldState4D`, `euclideanFieldDatum4D`,
  `isEuclideanFieldState4D_of_schwinger`, `euclideanFieldDatum4D_from_rungEv_limit`):
  upgrades `ClaySpecTimeAxisLimit4D.fieldDatum` (`W4Bridge.TimeAxisDatum`) on compactly
  supported real 4D Schwartz smeared-field polynomials `MvPolynomial Sym ℝ` to a full
  `O(4) ⋉ ℝ⁴`-covariant `MassGapChain.EuclideanDatum` (`I-OS`) with exact semidirect product
  `rot R (tr4 w a) = tr4 (R w) (rot R a)`, `refl = rot thetaMat4D`, `trans t = tr4 (t e₀)`.
- `MGCI2` (`datumUrsell4`, `datumUrsell4_polarization_192`,
  `notGeneralizedFree_of_datumUrsell4_ne_zero`):
  exact 8-term sign-sum 4-point polarization identity
  `192 * datumUrsell4 𝔇 a₁ a₂ a₃ a₄ = ∑_{s₂,s₃,s₄ ∈ {±1}} (s₂ s₃ s₄) U(a₁+s₂ a₂+s₃ a₃+s₄ a₄)`
  unconditionally discharging `MassGapChain` `I-NT` (`NotGeneralizedFree`) from ANY nonzero
  4-point connected Ursell cumulant `datumUrsell4 𝔇 a₁ a₂ a₃ a₄ ≠ 0` (either sign, separated
  or coincident) on ANY `𝔇 : EuclideanDatum`.
- `MGCI3` (`rungEvLinearMap4D`, `interfaceIE1_of_pointwise_and_equicontinuous`,
  `interfaceIE1_of_thermo_rungEv_bounded`, `interfaceIState_of_thermo_limit`,
  `continuum_yang_mills_gap_and_nontriviality_of_fieldState_and_ursell4`):
  eliminates `InterfaceIE1.hlim_shift` from pointwise `hlim` + uniform time-shift
  equicontinuity (discharged unconditionally for thermodynamic `K → ∞` limits of bounded
  continuous lattice fields via `ClaySpecRealTime4D.eventually_abs_rungEv_shift_sub_le`),
  discharges `InterfaceIState` from finite-volume clustering up to `η_vol x m K → 0`, and
  welds `MGCI1`-`MGCI3` directly into `MassGapChain.continuum_yang_mills_gap_and_nontriviality`.
- `MGCI4` (`not_interfaceIState_of_periodic_posVar`,
  `gaussian_ursell4_zero_and_rademacher_nonzero_foil`,
  `su2_massGapChain_anchor_and_rungEv_equicontinuity`):
  zero-open-hypothesis finite-torus periodicity obstruction proving NO periodic lattice state
  with positive reflected variance satisfies `InterfaceIState` at a cold rung (`A ≤ 1 / 80`),
  sharp two-sided Gaussian vs. Rademacher `datumUrsell4` control, and concrete `SU2Group`
  `InterfaceICrit` + `ymExpect4D` / `rungEv` equicontinuity anchor.

Law 51 candor: `W = 0` on classical polarization/equicontinuity algebra. This module does NOT
construct a non-flat continuum limit of 4D pure Wilson Yang-Mills theory, does NOT prove
`InterfaceIBase`, `InterfaceIRung3`, or `(UNB)`, does NOT prove `O(4)` restoration of a
non-trivial continuum limit, and does NOT prove a nonzero continuum 4-point Ursell cumulant.
`(UNB)` is not proved. `52.8(2)` is not proved. `52.8(3)` (`52.5`) is not proved.
`CLAY_STATEMENT_4D` remains `OPEN`.
The four-dimensional continuum Yang-Mills mass gap is not proved.
Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.MassGapChainContinuumInterfaces4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecTimeAxisLimit4D Aperanton.ClaySpecRealTime4D

noncomputable section

/-! ## Section 1 (`MGCI1`). Genuine 4D `O(4) ⋉ ℝ⁴` Schwartz `EuclideanDatum` (`I-OS`) -/

private lemma orth_transpose_mul (R : Matrix.orthogonalGroup (Fin 4) ℝ) :
    R.1.transpose * R.1 = 1 := by
  have hstar : star R.1 = R.1.transpose := by
    ext i j
    simp
  exact hstar ▸ (Unitary.mem_iff.mp R.2).1

private lemma orth_inv_val (R : Matrix.orthogonalGroup (Fin 4) ℝ) :
    (R⁻¹).1 = R.1.transpose := by
  have hmul : R.1.transpose * R.1 = 1 := orth_transpose_mul R
  have hinv : R.1 * (R⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel R)
  calc (R⁻¹).1 = 1 * (R⁻¹).1 := (Matrix.one_mul _).symm
    _ = (R.1.transpose * R.1) * (R⁻¹).1 := by rw [hmul]
    _ = R.1.transpose * (R.1 * (R⁻¹).1) := Matrix.mul_assoc _ _ _
    _ = R.1.transpose := by rw [hinv, Matrix.mul_one]

private def rotFn (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (f : SchwartzMap Spacetime4 ℂ) : SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (o4Equiv4 R).symm f

private lemma rotFn_bdd (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    {f : SchwartzMap Spacetime4 ℂ} {r : ℝ}
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ r ^ 2) :
    ∀ v : Spacetime4, rotFn R f v ≠ 0 → euclidNormSq4 v ≤ r ^ 2 := by
  intro v hv
  rw [← euclidNormSq4_o4Equiv4_symm R v]
  exact hf ((o4Equiv4 R).symm v) hv

private def shift4Fn (w : Spacetime4)
    (f : SchwartzMap Spacetime4 ℂ) : SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.compSubConstCLM ℂ w f

private lemma shift4Fn_bdd (w : Spacetime4) {f : SchwartzMap Spacetime4 ℂ} {r : ℝ}
    (hr : 0 < r)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ r ^ 2) :
    ∀ v : Spacetime4, shift4Fn w f v ≠ 0 →
      euclidNormSq4 v ≤ (2 * r + 1 + euclidNormSq4 w) ^ 2 := by
  intro v hv
  have h1 : euclidNormSq4 (v - w) ≤ r ^ 2 := hf (v - w) hv
  have h2 : euclidNormSq4 v ≤ 2 * euclidNormSq4 (v - w) + 2 * euclidNormSq4 w := by
    have hv_eq : v = (v - w) + w := (sub_add_cancel v w).symm
    conv_lhs => rw [hv_eq]
    exact euclidNormSq4_add_le_two_mul (v - w) w
  have hw_nn : 0 ≤ euclidNormSq4 w := euclidNormSq4_nonneg w
  nlinarith [sq_nonneg (euclidNormSq4 w)]

/-- Left `O(4)` rotation action `(R · x)(v) = x(Rᵀ v)` on compactly supported real 4D
    Schwartz test symbols `ClaySpecFieldAlgebra4D.Sym`. -/
def symRot4D (R : Matrix.orthogonalGroup (Fin 4) ℝ) (x : Sym) : Sym :=
  ⟨rotFn R x.1, fun _ ↦ x.2.1 _, by
    obtain ⟨r, hr, hbdd⟩ := x.2.2
    exact ⟨r, hr, rotFn_bdd R hbdd⟩⟩

/-- Left 4D translation action `(w · x)(v) = x(v - w)` on compactly supported real 4D
    Schwartz test symbols `ClaySpecFieldAlgebra4D.Sym`. -/
def symTr4D (w : Spacetime4) (x : Sym) : Sym :=
  ⟨shift4Fn w x.1, fun _ ↦ x.2.1 _, by
    obtain ⟨r, hr, hbdd⟩ := x.2.2
    have hpos : 0 < 2 * r + 1 + euclidNormSq4 w := by
      linarith [euclidNormSq4_nonneg w]
    exact ⟨2 * r + 1 + euclidNormSq4 w, hpos, shift4Fn_bdd w hr hbdd⟩⟩

private lemma symRot4D_one (x : Sym) : symRot4D 1 x = x := by
  refine sym_ext fun v ↦ ?_
  rw [show (symRot4D 1 x).1 v = x.1 (Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ).transpose v)
    from rfl]
  rw [Matrix.transpose_one, Matrix.one_mulVec]

private lemma symRot4D_mul (R R' : Matrix.orthogonalGroup (Fin 4) ℝ) (x : Sym) :
    symRot4D (R * R') x = symRot4D R (symRot4D R' x) := by
  refine sym_ext fun v ↦ ?_
  change x.1 (Matrix.mulVec (R.1 * R'.1).transpose v) =
    x.1 (Matrix.mulVec R'.1.transpose (Matrix.mulVec R.1.transpose v))
  rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]

private lemma symTr4D_zero (x : Sym) : symTr4D 0 x = x := by
  refine sym_ext fun v ↦ ?_
  change x.1 (v - 0) = x.1 v
  rw [sub_zero]

private lemma symTr4D_add (v w : Spacetime4) (x : Sym) :
    symTr4D (v + w) x = symTr4D v (symTr4D w x) := by
  refine sym_ext fun u ↦ ?_
  change x.1 (u - (v + w)) = x.1 (u - v - w)
  rw [sub_add_eq_sub_sub]

private lemma symRot4D_tr4D (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (w : Spacetime4) (x : Sym) :
    symRot4D R (symTr4D w x) = symTr4D (Matrix.mulVec R.1 w) (symRot4D R x) := by
  refine sym_ext fun u ↦ ?_
  change x.1 (Matrix.mulVec R.1.transpose u - w) =
    x.1 (Matrix.mulVec R.1.transpose (u - Matrix.mulVec R.1 w))
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, orth_transpose_mul R, Matrix.one_mulVec]

private lemma symRot4D_thetaMat4D (x : Sym) :
    symRot4D thetaMat4D x = symRefl x := by
  refine sym_ext fun u ↦ ?_
  change x.1 (Matrix.mulVec thetaMat4D.1.transpose u) = x.1 (timeReflEquiv4 u)
  congr 1
  funext μ
  have hdiag : thetaMat4D.1.transpose =
      Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1) :=
    Matrix.diagonal_transpose _
  rw [hdiag, Matrix.mulVec_diagonal]
  by_cases hμ : μ = 0
  · subst hμ
    simp [timeReflEquiv4]
  · simp [timeReflEquiv4, hμ]

private lemma symTr4D_single0 (t : ℝ) (x : Sym) :
    symTr4D (Pi.single (0 : Fin 4) t) x = symShift t x := by
  refine sym_ext fun u ↦ ?_
  change x.1 (u - Pi.single (0 : Fin 4) t) = x.1 (u - timeVec t)
  congr 2
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [timeVec, Pi.single_eq_same, ↓reduceIte]
  · simp only [timeVec, Pi.single_eq_of_ne hμ, hμ, ↓reduceIte]

/-- **4D EUCLIDEAN FIELD STATE (`MGCI1`):** a linear functional `ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ`
    that is normalized, nonnegative on squares, invariant under the full continuous `O(4)` group
    and 4D translations `ℝ⁴`, and reflection-positive on positive-time polynomials `posAlg`. -/
structure IsEuclideanFieldState4D (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) : Prop where
  one : ev 1 = 1
  sq_nonneg : ∀ a : MvPolynomial Sym ℝ, 0 ≤ ev (a * a)
  rot : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (a : MvPolynomial Sym ℝ),
    ev (MvPolynomial.rename (symRot4D R) a) = ev a
  tr4 : ∀ (w : Spacetime4) (a : MvPolynomial Sym ℝ),
    ev (MvPolynomial.rename (symTr4D w) a) = ev a
  rp : ∀ a ∈ posAlg, 0 ≤ ev (MvPolynomial.rename symRefl a * a)

private lemma rename_symRot4D_thetaMat4D (a : MvPolynomial Sym ℝ) :
    MvPolynomial.rename (symRot4D thetaMat4D) a = MvPolynomial.rename symRefl a := by
  have h : symRot4D thetaMat4D = symRefl := funext symRot4D_thetaMat4D
  rw [h]

private lemma rename_symTr4D_single0 (t : ℝ) (a : MvPolynomial Sym ℝ) :
    MvPolynomial.rename (symTr4D (Pi.single (0 : Fin 4) t)) a =
      MvPolynomial.rename (symShift t) a := by
  have h : symTr4D (Pi.single (0 : Fin 4) t) = symShift t := funext (symTr4D_single0 t)
  rw [h]

/-- **`MGCI1` GENUINE 4D SCHWARTZ `MassGapChain.EuclideanDatum` (`I-OS`):**
    Upgrades `ClaySpecTimeAxisLimit4D.fieldDatum` (`W4Bridge.TimeAxisDatum`) on compactly
    supported real 4D Schwartz smeared-field polynomials `MvPolynomial Sym ℝ` into a full
    `O(4) ⋉ ℝ⁴`-covariant `Aperanton.EuclideanDatum` with `fields = span ℝ (range X)` and
    `Pos = posAlg`. -/
def euclideanFieldDatum4D (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ)
    (h : IsEuclideanFieldState4D ev) : EuclideanDatum where
  Obs := MvPolynomial Sym ℝ
  ev := ev
  ev_one := h.one
  ev_sq_nonneg := h.sq_nonneg
  fields := Submodule.span ℝ (Set.range (MvPolynomial.X : Sym → MvPolynomial Sym ℝ))
  fields_gen := by
    rw [eq_top_iff]
    intro p _
    refine MvPolynomial.induction_on p
      (fun r ↦ Subalgebra.algebraMap_mem _ r)
      (fun f g hf hg ↦ Subalgebra.add_mem _ hf hg)
      (fun f x hf ↦ Subalgebra.mul_mem _ hf
        (Algebra.subset_adjoin (Submodule.subset_span ⟨x, rfl⟩)))
  rot R := MvPolynomial.rename (symRot4D R)
  rot_one a := by
    have h1 : symRot4D 1 = id := funext symRot4D_one
    rw [h1, MvPolynomial.rename_id]
    rfl
  rot_mul R R' a := by
    rw [MvPolynomial.rename_rename]
    have hm : symRot4D (R * R') = symRot4D R ∘ symRot4D R' :=
      funext fun x ↦ symRot4D_mul R R' x
    rw [hm]
  rot_fields R a ha := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_mem _ r hx) ha
    rcases hy with ⟨x, rfl⟩
    rw [MvPolynomial.rename_X]
    exact Submodule.subset_span ⟨symRot4D R x, rfl⟩
  ev_rot := h.rot
  tr4 w := MvPolynomial.rename (symTr4D w)
  tr4_zero a := by
    have h0 : symTr4D 0 = id := funext symTr4D_zero
    rw [h0, MvPolynomial.rename_id]
    rfl
  tr4_add v w a := by
    rw [MvPolynomial.rename_rename]
    have ha : symTr4D (v + w) = symTr4D v ∘ symTr4D w :=
      funext fun x ↦ symTr4D_add v w x
    rw [ha]
  tr4_fields w a ha := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_mem _ r hx) ha
    rcases hy with ⟨x, rfl⟩
    rw [MvPolynomial.rename_X]
    exact Submodule.subset_span ⟨symTr4D w x, rfl⟩
  ev_tr4 := h.tr4
  rot_tr4 R w a := by
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    have hrt : symRot4D R ∘ symTr4D w = symTr4D (Matrix.mulVec R.1 w) ∘ symRot4D R :=
      funext fun x ↦ symRot4D_tr4D R w x
    rw [hrt]
  θmat := thetaMat4D
  θmat_eq := rfl
  refl := MvPolynomial.rename symRefl
  refl_eq a := (rename_symRot4D_thetaMat4D a).symm
  refl_refl := rename_symRefl_symRefl
  trans t := MvPolynomial.rename (symShift t)
  trans_eq t a := (rename_symTr4D_single0 t a).symm
  refl_trans := rename_symRefl_symShift
  Pos := posAlg
  trans_pos _ ht _ ha := rename_symShift_mem_posAlg ht ha
  rp := h.rp

/-- **`MGCI1a` (`isEuclideanFieldState4D_of_schwinger`):**
    If a normalized, square-positive, reflection-positive linear functional `ev` on
    `MvPolynomial Sym ℝ` agrees on monomials `∏ k, X (x k)` with the real part of an
    `O(4)`- and `ℝ⁴`-translation-invariant Schwinger family `S`, then `IsEuclideanFieldState4D ev`
    holds unconditionally (yielding a full `MassGapChain.EuclideanDatum`). -/
theorem isEuclideanFieldState4D_of_schwinger
    (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ)
    (S : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] ℂ)
    (h1 : ev 1 = 1)
    (hsq : ∀ a : MvPolynomial Sym ℝ, 0 ≤ ev (a * a))
    (hrp : ∀ a ∈ posAlg, 0 ≤ ev (MvPolynomial.rename symRefl a * a))
    (hmono : ∀ (n : ℕ) (x : Fin n → Sym) (r : ℝ) (hr : 0 < r)
      (hf : ∀ k : Fin n, ∀ v : Spacetime4, (x k).1 v ≠ 0 → euclidNormSq4 v ≤ r ^ 2),
      ev (∏ k : Fin n, MvPolynomial.X (x k)) =
        (S n (schwartzProdOfCpt n r (fun k ↦ (x k).1) hr hf)).re)
    (hO4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      S n (schwartzO4N n Q F) = S n F)
    (hShift : ∀ (n : ℕ) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      S n (schwartzShiftN n w F) = S n F) :
    IsEuclideanFieldState4D ev := by
  refine ⟨h1, hsq, ?_, ?_, hrp⟩
  · intro R a
    have hlin : ev.comp (MvPolynomial.rename (symRot4D R)).toLinearMap = ev := by
      refine linear_ext_prodX _ _ fun n x ↦ ?_
      change ev (MvPolynomial.rename (symRot4D R) (∏ k : Fin n, MvPolynomial.X (x k))) =
        ev (∏ k : Fin n, MvPolynomial.X (x k))
      obtain ⟨r, hr, hf⟩ := exists_common_radius x
      have hren : MvPolynomial.rename (symRot4D R)
            (∏ k : Fin n, (MvPolynomial.X (x k) : MvPolynomial Sym ℝ)) =
          ∏ k : Fin n, (MvPolynomial.X (symRot4D R (x k)) : MvPolynomial Sym ℝ) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun k _ ↦ MvPolynomial.rename_X _ _
      have hf' : ∀ k : Fin n, ∀ v : Spacetime4,
          (symRot4D R (x k)).1 v ≠ 0 → euclidNormSq4 v ≤ r ^ 2 :=
        fun k ↦ rotFn_bdd R (hf k)
      rw [hren, hmono n (fun k ↦ symRot4D R (x k)) r hr hf', hmono n x r hr hf]
      have hfun : schwartzProdOfCpt n r (fun k ↦ (symRot4D R (x k)).1) hr hf' =
          schwartzO4N n R⁻¹ (schwartzProdOfCpt n r (fun k ↦ (x k).1) hr hf) := by
        refine SchwartzMap.ext fun u ↦ ?_
        rw [schwartzProdOfCpt_apply]
        change (∏ k : Fin n, (x k).1 (Matrix.mulVec R.1.transpose (u k))) =
          ∏ k : Fin n, (x k).1 (Matrix.mulVec (R⁻¹).1 (u k))
        rw [orth_inv_val R]
      rw [hfun, hO4 n R⁻¹]
    exact congrArg (fun F : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ ↦ F a) hlin
  · intro w a
    have hlin : ev.comp (MvPolynomial.rename (symTr4D w)).toLinearMap = ev := by
      refine linear_ext_prodX _ _ fun n x ↦ ?_
      change ev (MvPolynomial.rename (symTr4D w) (∏ k : Fin n, MvPolynomial.X (x k))) =
        ev (∏ k : Fin n, MvPolynomial.X (x k))
      obtain ⟨r, hr, hf⟩ := exists_common_radius x
      obtain ⟨r', hr', hf'⟩ := exists_common_radius (fun k ↦ symTr4D w (x k))
      have hren : MvPolynomial.rename (symTr4D w)
            (∏ k : Fin n, (MvPolynomial.X (x k) : MvPolynomial Sym ℝ)) =
          ∏ k : Fin n, (MvPolynomial.X (symTr4D w (x k)) : MvPolynomial Sym ℝ) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun k _ ↦ MvPolynomial.rename_X _ _
      rw [hren, hmono n (fun k ↦ symTr4D w (x k)) r' hr' hf', hmono n x r hr hf]
      have hfun : schwartzProdOfCpt n r' (fun k ↦ (symTr4D w (x k)).1) hr' hf' =
          schwartzShiftN n w (schwartzProdOfCpt n r (fun k ↦ (x k).1) hr hf) :=
        SchwartzMap.ext fun _ ↦ rfl
      rw [hfun, hShift n w]
    exact congrArg (fun F : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ ↦ F a) hlin

/-- **`MGCI1b` (`euclideanFieldDatum4D_from_rungEv_limit`):**
    Upgrades ANY sequence of 4D lattice `rungEv` states (on even-side tori with `a_lat m → 0`,
    `N_lat m · a_lat m → ∞`, local radius `r_loc m · a_lat m → 0`, cell reflection) whose
    lattice Schwinger distributions converge on compactly supported product test functions to
    an `O(4)`- and `ℝ⁴`-translation-invariant continuum family `S` into a full
    `MassGapChain.EuclideanDatum` (`euclideanFieldDatum4D ev h`) with exact pointwise
    convergence `rungEv_m p → ev p` on all `p : MvPolynomial Sym ℝ`. -/
theorem euclideanFieldDatum4D_from_rungEv_limit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (S : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      Tendsto (fun m : ℕ ↦ latticeSchwinger s (β_lat m) (cube4 (N_lat m))
        (a_lat m) (φ_lat m) n F) atTop (𝓝 (S n F)))
    (hO4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      S n (schwartzO4N n Q F) = S n F)
    (hShift : ∀ (n : ℕ) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      S n (schwartzShiftN n w F) = S n F) :
    ∃ (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsEuclideanFieldState4D ev),
      (∀ p : MvPolynomial Sym ℝ,
        Tendsto (fun m : ℕ ↦ rungEv (cube4 (N_lat m)) (a_lat m) (φ_lat m) s (β_lat m) p)
          atTop (𝓝 ((euclideanFieldDatum4D ev h).ev p))) ∧
      (∀ (n : ℕ) (x : Fin n → Sym) (r : ℝ) (hr_pos : 0 < r)
        (hf : ∀ k : Fin n, ∀ v : Spacetime4, (x k).1 v ≠ 0 → euclidNormSq4 v ≤ r ^ 2),
        (euclideanFieldDatum4D ev h).ev (∏ k : Fin n, MvPolynomial.X (x k)) =
          (S n (schwartzProdOfCpt n r (fun k ↦ (x k).1) hr_pos hf)).re) := by
  classical
  let E : ℕ → MvPolynomial Sym ℝ → ℝ :=
    fun m p ↦ rungEv (cube4 (N_lat m)) (a_lat m) (φ_lat m) s (β_lat m) p
  have hEadd : ∀ (m : ℕ) (p q : MvPolynomial Sym ℝ), E m (p + q) = E m p + E m q :=
    fun m p q ↦ rungEv_add hs (β_lat m) (hcont m) p q
  have hEsmul : ∀ (m : ℕ) (c : ℝ) (p : MvPolynomial Sym ℝ), E m (c • p) = c * E m p :=
    fun m c p ↦ rungEv_smul s (β_lat m) c p
  have hEprod : ∀ (n : ℕ) (x : Fin n → Sym) (r : ℝ) (hr_pos : 0 < r)
      (hf : ∀ k : Fin n, ∀ v : Spacetime4, (x k).1 v ≠ 0 → euclidNormSq4 v ≤ r ^ 2),
      Tendsto (fun m : ℕ ↦ E m (∏ i : Fin n, MvPolynomial.X (x i))) atTop
        (𝓝 (S n (schwartzProdOfCpt n r (fun i ↦ (x i).1) hr_pos hf)).re) := by
    intro n x r hr_pos hf
    have hlim := (Complex.continuous_re.tendsto _).comp
      (hconv n (schwartzProdOfCpt n r (fun i ↦ (x i).1) hr_pos hf))
    refine hlim.congr fun m ↦ ?_
    change (latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n
      (schwartzProdOfCpt n r (fun i ↦ (x i).1) hr_pos hf)).re = E m _
    rw [← rungEv_prod_X hs (β_lat m) (hcont m) n x r hr_pos hf, Complex.ofReal_re]
  have hmono_ex : ∀ (n : ℕ) (x : Fin n → Sym), ∃ L : ℝ,
      Tendsto (fun m : ℕ ↦ E m (∏ i : Fin n, MvPolynomial.X (x i))) atTop (𝓝 L) := by
    intro n x
    obtain ⟨r, hr_pos, hf⟩ := exists_common_radius x
    exact ⟨_, hEprod n x r hr_pos hf⟩
  choose evf hevf using exists_tendsto_of_prodX E hEadd hEsmul hmono_ex
  let ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ :=
    { toFun := evf
      map_add' := fun p q ↦ by
        refine tendsto_nhds_unique (hevf (p + q)) (((hevf p).add (hevf q)).congr fun m ↦ ?_)
        rw [hEadd]
      map_smul' := fun c p ↦ by
        refine tendsto_nhds_unique (hevf (c • p)) (((hevf p).const_mul c).congr fun m ↦ ?_)
        rw [hEsmul] }
  have hev : ∀ p : MvPolynomial Sym ℝ, Tendsto (fun m : ℕ ↦ E m p) atTop (𝓝 (ev p)) := hevf
  have hev_prod : ∀ (n : ℕ) (x : Fin n → Sym) (r : ℝ) (hr_pos : 0 < r)
      (hf : ∀ k : Fin n, ∀ v : Spacetime4, (x k).1 v ≠ 0 → euclidNormSq4 v ≤ r ^ 2),
      ev (∏ i : Fin n, MvPolynomial.X (x i)) =
        (S n (schwartzProdOfCpt n r (fun i ↦ (x i).1) hr_pos hf)).re :=
    fun n x r hr_pos hf ↦ tendsto_nhds_unique (hev _) (hEprod n x r hr_pos hf)
  have h1 : ev 1 = 1 := by
    refine tendsto_nhds_unique (hev 1) ?_
    have hfun : (fun m : ℕ ↦ E m 1) = fun _ ↦ (1 : ℝ) :=
      funext fun m ↦ rungEv_one hs (β_lat m)
    rw [hfun]
    exact tendsto_const_nhds
  have hsq : ∀ a : MvPolynomial Sym ℝ, 0 ≤ ev (a * a) := fun a ↦
    ge_of_tendsto' (hev (a * a)) fun m ↦ rungEv_mul_self_nonneg hs (β_lat m) a
  have hrp : ∀ a ∈ posAlg, 0 ≤ ev (MvPolynomial.rename symRefl a * a) := by
    intro p hp
    unfold posAlg at hp
    rw [MvPolynomial.supported_eq_range_rename] at hp
    obtain ⟨q₀, rfl⟩ := hp
    obtain ⟨K, g, _, q, rfl⟩ := MvPolynomial.exists_fin_rename q₀
    let x : Fin K → Sym := fun k ↦ ((g k : posSyms) : Sym)
    have hpx : (MvPolynomial.rename ((↑) : posSyms → Sym)) (MvPolynomial.rename g q) =
        MvPolynomial.rename x q := by
      rw [MvPolynomial.rename_rename]
      rfl
    change 0 ≤ ev (MvPolynomial.rename symRefl
      ((MvPolynomial.rename ((↑) : posSyms → Sym)) (MvPolynomial.rename g q)) *
      (MvPolynomial.rename ((↑) : posSyms → Sym)) (MvPolynomial.rename g q))
    rw [hpx]
    obtain ⟨R, hR, hbdd⟩ := exists_common_radius x
    have hposx : ∀ k : Fin K, IsPosSym (x k) := fun k ↦ (g k).2
    choose tk htk hkpos using hposx
    have hsum : 0 ≤ ∑ k : Fin K, (tk k)⁻¹ :=
      Finset.sum_nonneg fun k _ ↦ (inv_pos.mpr (htk k)).le
    let t₀ : ℝ := (1 + ∑ k : Fin K, (tk k)⁻¹)⁻¹
    have hden : 0 < 1 + ∑ k : Fin K, (tk k)⁻¹ := by linarith
    have ht₀ : 0 < t₀ := inv_pos.mpr hden
    have ht₀le : ∀ k : Fin K, t₀ ≤ tk k := by
      intro k
      have hle : (tk k)⁻¹ ≤ 1 + ∑ j : Fin K, (tk j)⁻¹ := by
        have hsingle := Finset.single_le_sum (f := fun j : Fin K ↦ (tk j)⁻¹)
          (fun i _ ↦ (inv_pos.mpr (htk i)).le) (Finset.mem_univ k)
        linarith
      have hinv := inv_anti₀ (inv_pos.mpr (htk k)) hle
      rwa [inv_inv] at hinv
    have hev1 : ∀ᶠ m : ℕ in atTop, (r_loc m : ℝ) * a_lat m ≤ t₀ :=
      hr.eventually (eventually_le_nhds ht₀)
    have hev2 : ∀ᶠ m : ℕ in atTop, (r_loc m : ℝ) * a_lat m < 1 :=
      hr.eventually (eventually_lt_nhds one_pos)
    have hev3 : ∀ᶠ m : ℕ in atTop, 2 * (R + 1) < (N_lat m : ℝ) * a_lat m :=
      hIR.eventually (eventually_gt_atTop _)
    refine ge_of_tendsto (hev _) ?_
    filter_upwards [hev1, hev2, hev3] with m hm1 hm2 hm3
    have hN0 : cube4 (N_lat m) 0 = 2 * (N_lat m / 2) :=
      (Nat.two_mul_div_two_of_even (hN_even m)).symm
    have hcast : (N_lat m : ℝ) = 2 * ((N_lat m / 2 : ℕ) : ℝ) := by
      have hev_nat := Nat.two_mul_div_two_of_even (hN_even m)
      exact_mod_cast hev_nat.symm
    have hhigh : R + (r_loc m : ℝ) * a_lat m < ((N_lat m / 2 : ℕ) : ℝ) * a_lat m := by
      rw [hcast] at hm3
      linarith
    exact rungEv_refl_mul_self_nonneg hN0 hs hs_conj hs_inv (β_lat m) (ha_pos m)
      (hcont m) (r_loc m) (hloc m) (hcell m) x hR hbdd
      (fun k' v hv ↦ (ht₀le k').trans (hkpos k' v hv)) hm1 hhigh q
  have hstate : IsEuclideanFieldState4D ev :=
    isEuclideanFieldState4D_of_schwinger ev S h1 hsq hrp hev_prod hO4 hShift
  exact ⟨ev, hstate, hev, hev_prod⟩

/-! ## Section 2 (`MGCI2`). Universal 4-Point Connected Ursell Polarization (`I-NT`) -/

private def ctrObs (𝔇 : EuclideanDatum) (a : 𝔇.Obs) : 𝔇.Obs :=
  a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)

private lemma ctrObs_add (𝔇 : EuclideanDatum) (a b : 𝔇.Obs) :
    ctrObs 𝔇 (a + b) = ctrObs 𝔇 a + ctrObs 𝔇 b := by
  unfold ctrObs
  rw [map_add, map_add]
  ring

private lemma ctrObs_sub (𝔇 : EuclideanDatum) (a b : 𝔇.Obs) :
    ctrObs 𝔇 (a - b) = ctrObs 𝔇 a - ctrObs 𝔇 b := by
  unfold ctrObs
  rw [map_sub, map_sub]
  ring

private def rawUrsell4 (𝔇 : EuclideanDatum) (b₁ b₂ b₃ b₄ : 𝔇.Obs) : ℝ :=
  𝔇.ev (b₁ * b₂ * b₃ * b₄)
    - 𝔇.ev (b₁ * b₂) * 𝔇.ev (b₃ * b₄)
    - 𝔇.ev (b₁ * b₃) * 𝔇.ev (b₂ * b₄)
    - 𝔇.ev (b₁ * b₄) * 𝔇.ev (b₂ * b₃)

private lemma rawUrsell4_symm12 (𝔇 : EuclideanDatum) (b₁ b₂ b₃ b₄ : 𝔇.Obs) :
    rawUrsell4 𝔇 b₂ b₁ b₃ b₄ = rawUrsell4 𝔇 b₁ b₂ b₃ b₄ := by
  unfold rawUrsell4
  have h4 : b₂ * b₁ * b₃ * b₄ = b₁ * b₂ * b₃ * b₄ := by ring
  have h12 : b₂ * b₁ = b₁ * b₂ := mul_comm _ _
  rw [h4, h12]
  ring

private lemma rawUrsell4_symm23 (𝔇 : EuclideanDatum) (b₁ b₂ b₃ b₄ : 𝔇.Obs) :
    rawUrsell4 𝔇 b₁ b₃ b₂ b₄ = rawUrsell4 𝔇 b₁ b₂ b₃ b₄ := by
  unfold rawUrsell4
  have h4 : b₁ * b₃ * b₂ * b₄ = b₁ * b₂ * b₃ * b₄ := by ring
  have h23 : b₃ * b₂ = b₂ * b₃ := mul_comm _ _
  rw [h4, h23]
  ring

private lemma rawUrsell4_symm34 (𝔇 : EuclideanDatum) (b₁ b₂ b₃ b₄ : 𝔇.Obs) :
    rawUrsell4 𝔇 b₁ b₂ b₄ b₃ = rawUrsell4 𝔇 b₁ b₂ b₃ b₄ := by
  unfold rawUrsell4
  have h4 : b₁ * b₂ * b₄ * b₃ = b₁ * b₂ * b₃ * b₄ := by ring
  have h34 : b₄ * b₃ = b₃ * b₄ := mul_comm _ _
  rw [h4, h34]
  ring

private lemma rawUrsell4_add1 (𝔇 : EuclideanDatum) (x y b₂ b₃ b₄ : 𝔇.Obs) :
    rawUrsell4 𝔇 (x + y) b₂ b₃ b₄ =
      rawUrsell4 𝔇 x b₂ b₃ b₄ + rawUrsell4 𝔇 y b₂ b₃ b₄ := by
  unfold rawUrsell4
  have h4 : (x + y) * b₂ * b₃ * b₄ = x * b₂ * b₃ * b₄ + y * b₂ * b₃ * b₄ := by ring
  have h12 : (x + y) * b₂ = x * b₂ + y * b₂ := add_mul _ _ _
  have h13 : (x + y) * b₃ = x * b₃ + y * b₃ := add_mul _ _ _
  have h14 : (x + y) * b₄ = x * b₄ + y * b₄ := add_mul _ _ _
  rw [h4, h12, h13, h14, map_add, map_add, map_add, map_add]
  ring

private lemma rawUrsell4_sub1 (𝔇 : EuclideanDatum) (x y b₂ b₃ b₄ : 𝔇.Obs) :
    rawUrsell4 𝔇 (x - y) b₂ b₃ b₄ =
      rawUrsell4 𝔇 x b₂ b₃ b₄ - rawUrsell4 𝔇 y b₂ b₃ b₄ := by
  unfold rawUrsell4
  have h4 : (x - y) * b₂ * b₃ * b₄ = x * b₂ * b₃ * b₄ - y * b₂ * b₃ * b₄ := by ring
  have h12 : (x - y) * b₂ = x * b₂ - y * b₂ := sub_mul _ _ _
  have h13 : (x - y) * b₃ = x * b₃ - y * b₃ := sub_mul _ _ _
  have h14 : (x - y) * b₄ = x * b₄ - y * b₄ := sub_mul _ _ _
  rw [h4, h12, h13, h14, map_sub, map_sub, map_sub, map_sub]
  ring

private lemma rawUrsell4_add2 (𝔇 : EuclideanDatum) (b₁ x y b₃ b₄ : 𝔇.Obs) :
    rawUrsell4 𝔇 b₁ (x + y) b₃ b₄ =
      rawUrsell4 𝔇 b₁ x b₃ b₄ + rawUrsell4 𝔇 b₁ y b₃ b₄ := by
  rw [← rawUrsell4_symm12, rawUrsell4_add1,
    rawUrsell4_symm12 𝔇 x b₁, rawUrsell4_symm12 𝔇 y b₁]

private lemma rawUrsell4_sub2 (𝔇 : EuclideanDatum) (b₁ x y b₃ b₄ : 𝔇.Obs) :
    rawUrsell4 𝔇 b₁ (x - y) b₃ b₄ =
      rawUrsell4 𝔇 b₁ x b₃ b₄ - rawUrsell4 𝔇 b₁ y b₃ b₄ := by
  rw [← rawUrsell4_symm12, rawUrsell4_sub1,
    rawUrsell4_symm12 𝔇 x b₁, rawUrsell4_symm12 𝔇 y b₁]

private lemma rawUrsell4_add3 (𝔇 : EuclideanDatum) (b₁ b₂ x y b₄ : 𝔇.Obs) :
    rawUrsell4 𝔇 b₁ b₂ (x + y) b₄ =
      rawUrsell4 𝔇 b₁ b₂ x b₄ + rawUrsell4 𝔇 b₁ b₂ y b₄ := by
  rw [← rawUrsell4_symm23, rawUrsell4_add2,
    rawUrsell4_symm23 𝔇 b₁ x b₂, rawUrsell4_symm23 𝔇 b₁ y b₂]

private lemma rawUrsell4_sub3 (𝔇 : EuclideanDatum) (b₁ b₂ x y b₄ : 𝔇.Obs) :
    rawUrsell4 𝔇 b₁ b₂ (x - y) b₄ =
      rawUrsell4 𝔇 b₁ b₂ x b₄ - rawUrsell4 𝔇 b₁ b₂ y b₄ := by
  rw [← rawUrsell4_symm23, rawUrsell4_sub2,
    rawUrsell4_symm23 𝔇 b₁ x b₂, rawUrsell4_symm23 𝔇 b₁ y b₂]

private lemma rawUrsell4_add4 (𝔇 : EuclideanDatum) (b₁ b₂ b₃ x y : 𝔇.Obs) :
    rawUrsell4 𝔇 b₁ b₂ b₃ (x + y) =
      rawUrsell4 𝔇 b₁ b₂ b₃ x + rawUrsell4 𝔇 b₁ b₂ b₃ y := by
  rw [← rawUrsell4_symm34, rawUrsell4_add3,
    rawUrsell4_symm34 𝔇 b₁ b₂ x b₃, rawUrsell4_symm34 𝔇 b₁ b₂ y b₃]

private lemma rawUrsell4_sub4 (𝔇 : EuclideanDatum) (b₁ b₂ b₃ x y : 𝔇.Obs) :
    rawUrsell4 𝔇 b₁ b₂ b₃ (x - y) =
      rawUrsell4 𝔇 b₁ b₂ b₃ x - rawUrsell4 𝔇 b₁ b₂ b₃ y := by
  rw [← rawUrsell4_symm34, rawUrsell4_sub3,
    rawUrsell4_symm34 𝔇 b₁ b₂ x b₃, rawUrsell4_symm34 𝔇 b₁ b₂ y b₃]

private lemma rawUrsell4_diag_add (𝔇 : EuclideanDatum) (x y : 𝔇.Obs) :
    rawUrsell4 𝔇 (x + y) (x + y) (x + y) (x + y) =
      rawUrsell4 𝔇 x x x x + 4 * rawUrsell4 𝔇 x x x y + 6 * rawUrsell4 𝔇 x x y y +
        4 * rawUrsell4 𝔇 x y y y + rawUrsell4 𝔇 y y y y := by
  simp only [rawUrsell4_add1, rawUrsell4_add2, rawUrsell4_add3, rawUrsell4_add4]
  have e1 : rawUrsell4 𝔇 x x y x = rawUrsell4 𝔇 x x x y := rawUrsell4_symm34 𝔇 x x x y
  have e2 : rawUrsell4 𝔇 x y x x = rawUrsell4 𝔇 x x x y := by
    rw [rawUrsell4_symm23, rawUrsell4_symm34]
  have e3 : rawUrsell4 𝔇 y x x x = rawUrsell4 𝔇 x x x y := by
    rw [rawUrsell4_symm12, rawUrsell4_symm23, rawUrsell4_symm34]
  have e4 : rawUrsell4 𝔇 x y x y = rawUrsell4 𝔇 x x y y := rawUrsell4_symm23 𝔇 x x y y
  have e5 : rawUrsell4 𝔇 x y y x = rawUrsell4 𝔇 x x y y := by
    rw [rawUrsell4_symm34, rawUrsell4_symm23]
  have e6 : rawUrsell4 𝔇 y x x y = rawUrsell4 𝔇 x x y y := rawUrsell4_symm12 𝔇 x y x y |>.trans e4
  have e7 : rawUrsell4 𝔇 y x y x = rawUrsell4 𝔇 x x y y := by
    rw [rawUrsell4_symm34, e6]
  have e8 : rawUrsell4 𝔇 y y x x = rawUrsell4 𝔇 x x y y := by
    rw [rawUrsell4_symm23, rawUrsell4_symm12, rawUrsell4_symm34, e4]
  have e9 : rawUrsell4 𝔇 y x y y = rawUrsell4 𝔇 x y y y := rawUrsell4_symm12 𝔇 x y y y
  have e10 : rawUrsell4 𝔇 y y x y = rawUrsell4 𝔇 x y y y := by
    rw [rawUrsell4_symm23, rawUrsell4_symm12]
  have e11 : rawUrsell4 𝔇 y y y x = rawUrsell4 𝔇 x y y y := by
    rw [rawUrsell4_symm34, rawUrsell4_symm23, rawUrsell4_symm12]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  ring

private lemma rawUrsell4_diag_sub (𝔇 : EuclideanDatum) (x y : 𝔇.Obs) :
    rawUrsell4 𝔇 (x - y) (x - y) (x - y) (x - y) =
      rawUrsell4 𝔇 x x x x - 4 * rawUrsell4 𝔇 x x x y + 6 * rawUrsell4 𝔇 x x y y -
        4 * rawUrsell4 𝔇 x y y y + rawUrsell4 𝔇 y y y y := by
  simp only [rawUrsell4_sub1, rawUrsell4_sub2, rawUrsell4_sub3, rawUrsell4_sub4]
  have e1 : rawUrsell4 𝔇 x x y x = rawUrsell4 𝔇 x x x y := rawUrsell4_symm34 𝔇 x x x y
  have e2 : rawUrsell4 𝔇 x y x x = rawUrsell4 𝔇 x x x y := by
    rw [rawUrsell4_symm23, rawUrsell4_symm34]
  have e3 : rawUrsell4 𝔇 y x x x = rawUrsell4 𝔇 x x x y := by
    rw [rawUrsell4_symm12, rawUrsell4_symm23, rawUrsell4_symm34]
  have e4 : rawUrsell4 𝔇 x y x y = rawUrsell4 𝔇 x x y y := rawUrsell4_symm23 𝔇 x x y y
  have e5 : rawUrsell4 𝔇 x y y x = rawUrsell4 𝔇 x x y y := by
    rw [rawUrsell4_symm34, rawUrsell4_symm23]
  have e6 : rawUrsell4 𝔇 y x x y = rawUrsell4 𝔇 x x y y := rawUrsell4_symm12 𝔇 x y x y |>.trans e4
  have e7 : rawUrsell4 𝔇 y x y x = rawUrsell4 𝔇 x x y y := by
    rw [rawUrsell4_symm34, e6]
  have e8 : rawUrsell4 𝔇 y y x x = rawUrsell4 𝔇 x x y y := by
    rw [rawUrsell4_symm23, rawUrsell4_symm12, rawUrsell4_symm34, e4]
  have e9 : rawUrsell4 𝔇 y x y y = rawUrsell4 𝔇 x y y y := rawUrsell4_symm12 𝔇 x y y y
  have e10 : rawUrsell4 𝔇 y y x y = rawUrsell4 𝔇 x y y y := by
    rw [rawUrsell4_symm23, rawUrsell4_symm12]
  have e11 : rawUrsell4 𝔇 y y y x = rawUrsell4 𝔇 x y y y := by
    rw [rawUrsell4_symm34, rawUrsell4_symm23, rawUrsell4_symm12]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  ring

private lemma rawUrsell4_diag_add_sub (𝔇 : EuclideanDatum) (x y : 𝔇.Obs) :
    rawUrsell4 𝔇 (x + y) (x + y) (x + y) (x + y) -
      rawUrsell4 𝔇 (x - y) (x - y) (x - y) (x - y) =
      8 * rawUrsell4 𝔇 x x x y + 8 * rawUrsell4 𝔇 x y y y := by
  rw [rawUrsell4_diag_add, rawUrsell4_diag_sub]
  ring

private lemma rawUrsell4_diff2 (𝔇 : EuclideanDatum) (u z w : 𝔇.Obs) :
    (rawUrsell4 𝔇 (u + z + w) (u + z + w) (u + z + w) (u + z + w) -
      rawUrsell4 𝔇 (u + z - w) (u + z - w) (u + z - w) (u + z - w)) -
    (rawUrsell4 𝔇 (u - z + w) (u - z + w) (u - z + w) (u - z + w) -
      rawUrsell4 𝔇 (u - z - w) (u - z - w) (u - z - w) (u - z - w)) =
      48 * rawUrsell4 𝔇 u u z w + 16 * rawUrsell4 𝔇 z z z w +
        16 * rawUrsell4 𝔇 z w w w := by
  rw [rawUrsell4_diag_add_sub 𝔇 (u + z) w, rawUrsell4_diag_add_sub 𝔇 (u - z) w]
  simp only [rawUrsell4_add1, rawUrsell4_add2, rawUrsell4_add3,
    rawUrsell4_sub1, rawUrsell4_sub2, rawUrsell4_sub3]
  have e1 : rawUrsell4 𝔇 u z u w = rawUrsell4 𝔇 u u z w := rawUrsell4_symm23 𝔇 u u z w
  have e2 : rawUrsell4 𝔇 z u u w = rawUrsell4 𝔇 u u z w := by
    rw [rawUrsell4_symm12, rawUrsell4_symm23]
  rw [e1, e2]
  ring

/-- **4-POINT CONNECTED URSELL CUMULANT ON ANY `EuclideanDatum` (`MGCI2`):**
    `U₄(a₁, a₂, a₃, a₄) = ⟨b₁ b₂ b₃ b₄⟩ - ⟨b₁ b₂⟩⟨b₃ b₄⟩ - ⟨b₁ b₃⟩⟨b₂ b₄⟩ - ⟨b₁ b₄⟩⟨b₂ b₃⟩`
    for centered observables `bᵢ = aᵢ - ev(aᵢ) · 1`. -/
def datumUrsell4 (𝔇 : EuclideanDatum) (a₁ a₂ a₃ a₄ : 𝔇.Obs) : ℝ :=
  rawUrsell4 𝔇 (ctrObs 𝔇 a₁) (ctrObs 𝔇 a₂) (ctrObs 𝔇 a₃) (ctrObs 𝔇 a₄)

/-- **`MGCI2a` EXACT 8-TERM SIGN-SUM POLARIZATION IDENTITY (`datumUrsell4_polarization_192`):**
    On ANY `𝔇 : EuclideanDatum` and ANY observables `a₁ a₂ a₃ a₄ : 𝔇.Obs`, `192` times the
    4-point connected Ursell cumulant equals the signed sum of the 8 diagonal 4-point cumulants
    at `a₁ ± a₂ ± a₃ ± a₄`. -/
theorem datumUrsell4_polarization_192 (𝔇 : EuclideanDatum) (a₁ a₂ a₃ a₄ : 𝔇.Obs) :
    192 * datumUrsell4 𝔇 a₁ a₂ a₃ a₄ =
      datumUrsell4 𝔇 (a₁ + a₂ + a₃ + a₄) (a₁ + a₂ + a₃ + a₄)
        (a₁ + a₂ + a₃ + a₄) (a₁ + a₂ + a₃ + a₄) -
      datumUrsell4 𝔇 (a₁ + a₂ + a₃ - a₄) (a₁ + a₂ + a₃ - a₄)
        (a₁ + a₂ + a₃ - a₄) (a₁ + a₂ + a₃ - a₄) -
      datumUrsell4 𝔇 (a₁ + a₂ - a₃ + a₄) (a₁ + a₂ - a₃ + a₄)
        (a₁ + a₂ - a₃ + a₄) (a₁ + a₂ - a₃ + a₄) +
      datumUrsell4 𝔇 (a₁ + a₂ - a₃ - a₄) (a₁ + a₂ - a₃ - a₄)
        (a₁ + a₂ - a₃ - a₄) (a₁ + a₂ - a₃ - a₄) -
      datumUrsell4 𝔇 (a₁ - a₂ + a₃ + a₄) (a₁ - a₂ + a₃ + a₄)
        (a₁ - a₂ + a₃ + a₄) (a₁ - a₂ + a₃ + a₄) +
      datumUrsell4 𝔇 (a₁ - a₂ + a₃ - a₄) (a₁ - a₂ + a₃ - a₄)
        (a₁ - a₂ + a₃ - a₄) (a₁ - a₂ + a₃ - a₄) +
      datumUrsell4 𝔇 (a₁ - a₂ - a₃ + a₄) (a₁ - a₂ - a₃ + a₄)
        (a₁ - a₂ - a₃ + a₄) (a₁ - a₂ - a₃ + a₄) -
      datumUrsell4 𝔇 (a₁ - a₂ - a₃ - a₄) (a₁ - a₂ - a₃ - a₄)
        (a₁ - a₂ - a₃ - a₄) (a₁ - a₂ - a₃ - a₄) := by
  unfold datumUrsell4
  simp only [ctrObs_add, ctrObs_sub]
  set b₁ := ctrObs 𝔇 a₁
  set b₂ := ctrObs 𝔇 a₂
  set b₃ := ctrObs 𝔇 a₃
  set b₄ := ctrObs 𝔇 a₄
  have hp := rawUrsell4_diff2 𝔇 (b₁ + b₂) b₃ b₄
  have hm := rawUrsell4_diff2 𝔇 (b₁ - b₂) b₃ b₄
  have hsub :
      rawUrsell4 𝔇 (b₁ + b₂) (b₁ + b₂) b₃ b₄ - rawUrsell4 𝔇 (b₁ - b₂) (b₁ - b₂) b₃ b₄ =
        4 * rawUrsell4 𝔇 b₁ b₂ b₃ b₄ := by
    simp only [rawUrsell4_add1, rawUrsell4_add2, rawUrsell4_sub1, rawUrsell4_sub2]
    rw [rawUrsell4_symm12 𝔇 b₁ b₂ b₃ b₄]
    ring
  linarith

private lemma datumUrsell4_diag_eq_zero_of_isGaussian (𝔇 : EuclideanDatum)
    {a : 𝔇.Obs} (hG : 𝔇.IsGaussian a) :
    datumUrsell4 𝔇 a a a a = 0 := by
  have h2 := hG 2
  norm_num at h2
  unfold datumUrsell4 rawUrsell4 ctrObs
  set b := a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)
  have h4 : b * b * b * b = b ^ 4 := by ring
  have hsq : b * b = b ^ 2 := by ring
  rw [h4, hsq, h2]
  ring

/-- **`MGCI2b` UNIVERSAL `I-NT` DISCHARGE (`notGeneralizedFree_of_datumUrsell4_ne_zero`):**
    On ANY `𝔇 : EuclideanDatum` and ANY four smeared fields `a₁ a₂ a₃ a₄ ∈ 𝔇.fields`
    (separated or coincident, positive or negative cumulant!), `datumUrsell4 𝔇 a₁ a₂ a₃ a₄ ≠ 0`
    unconditionally discharges `𝔇.NotGeneralizedFree` (`MassGapChain` `I-NT`). -/
theorem notGeneralizedFree_of_datumUrsell4_ne_zero (𝔇 : EuclideanDatum)
    {a₁ a₂ a₃ a₄ : 𝔇.Obs}
    (h1 : a₁ ∈ 𝔇.fields) (h2 : a₂ ∈ 𝔇.fields)
    (h3 : a₃ ∈ 𝔇.fields) (h4 : a₄ ∈ 𝔇.fields)
    (hne : datumUrsell4 𝔇 a₁ a₂ a₃ a₄ ≠ 0) :
    𝔇.NotGeneralizedFree := by
  by_contra hnot
  have hall : ∀ a ∈ 𝔇.fields, 𝔇.IsGaussian a := by
    intro a ha
    by_contra hng
    exact hnot ⟨a, ha, hng⟩
  have hpol := datumUrsell4_polarization_192 𝔇 a₁ a₂ a₃ a₄
  have mppp : a₁ + a₂ + a₃ + a₄ ∈ 𝔇.fields :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3) h4
  have mppm : a₁ + a₂ + a₃ - a₄ ∈ 𝔇.fields :=
    Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3) h4
  have mpmp : a₁ + a₂ - a₃ + a₄ ∈ 𝔇.fields :=
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3) h4
  have mpmm : a₁ + a₂ - a₃ - a₄ ∈ 𝔇.fields :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3) h4
  have mmpp : a₁ - a₂ + a₃ + a₄ ∈ 𝔇.fields :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ h1 h2) h3) h4
  have mmpm : a₁ - a₂ + a₃ - a₄ ∈ 𝔇.fields :=
    Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ h1 h2) h3) h4
  have mmmp : a₁ - a₂ - a₃ + a₄ ∈ 𝔇.fields :=
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3) h4
  have mmmm : a₁ - a₂ - a₃ - a₄ ∈ 𝔇.fields :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3) h4
  rw [datumUrsell4_diag_eq_zero_of_isGaussian 𝔇 (hall _ mppp),
    datumUrsell4_diag_eq_zero_of_isGaussian 𝔇 (hall _ mppm),
    datumUrsell4_diag_eq_zero_of_isGaussian 𝔇 (hall _ mpmp),
    datumUrsell4_diag_eq_zero_of_isGaussian 𝔇 (hall _ mpmm),
    datumUrsell4_diag_eq_zero_of_isGaussian 𝔇 (hall _ mmpp),
    datumUrsell4_diag_eq_zero_of_isGaussian 𝔇 (hall _ mmpm),
    datumUrsell4_diag_eq_zero_of_isGaussian 𝔇 (hall _ mmmp),
    datumUrsell4_diag_eq_zero_of_isGaussian 𝔇 (hall _ mmmm)] at hpol
  exact hne (by linarith)

/-! ## Section 3 (`MGCI3`). Thermodynamic `InterfaceIState`, Equicontinuous `InterfaceIE1` -/

/-- `ClaySpecFieldAlgebra4D.rungEv` packaged as an `ℝ`-linear functional
    `MvPolynomial Sym ℝ →ₗ[ℝ] ℝ`. -/
def rungEvLinearMap4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ where
  toFun := rungEv N a φ s β
  map_add' := rungEv_add hs β hcont
  map_smul' := rungEv_smul s β

/-- **`MGCI3a` EQUICONTINUOUS `InterfaceIE1` DISCHARGE
    (`interfaceIE1_of_pointwise_and_equicontinuous`):**
    Eliminates `InterfaceIE1.hlim_shift` completely from `hK`, pointwise convergence `hlim`,
    and uniform time-shift equicontinuity of `evLat m` around every `t ≥ 0`. -/
theorem interfaceIE1_of_pointwise_and_equicontinuous
    (a_UV : ℝ) (𝔇 : EuclideanDatum)
    (evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔇.Obs → ℕ → ℝ)
    (hK : ∀ x ∈ 𝔇.Pos, ∃ K : ℝ, ∀ m : ℕ, Ksup x m ≤ K)
    (hlim : ∀ a : 𝔇.Obs, Tendsto (fun m : ℕ ↦ evLat m a) atTop (𝓝 (𝔇.ev a)))
    (hequi : ∀ x ∈ 𝔇.Pos, ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s - t| < δ → ∀ m : ℕ,
        |evLat m (𝔇.refl x * 𝔇.trans s x) - evLat m (𝔇.refl x * 𝔇.trans t x)| ≤ ε) :
    InterfaceIE1 a_UV 𝔇 evLat Ksup := by
  refine ⟨hK, hlim, ?_⟩
  intro x hx t ht R hR
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨δ, hδ, hδ_bound⟩ := hequi x hx t ht (ε / 2) hhalf
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hR) δ hδ
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hlim (𝔇.refl x * 𝔇.trans t x))) (ε / 2) hhalf
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have hm₁ : N₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm₂ : N₂ ≤ m := le_trans (le_max_right _ _) hm
  have h1 : |a_UV / (13 : ℝ) ^ m * (R m : ℝ) - t| < δ := by
    simpa [Real.dist_eq] using hN₁ m hm₁
  have h2 : |evLat m (𝔇.refl x * 𝔇.trans t x) - 𝔇.ev (𝔇.refl x * 𝔇.trans t x)| < ε / 2 := by
    simpa [Real.dist_eq] using hN₂ m hm₂
  have h3 := hδ_bound (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) h1 m
  rw [Real.dist_eq]
  have htri :
      |evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x) -
          𝔇.ev (𝔇.refl x * 𝔇.trans t x)| ≤
        |evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x) -
            evLat m (𝔇.refl x * 𝔇.trans t x)| +
          |evLat m (𝔇.refl x * 𝔇.trans t x) - 𝔇.ev (𝔇.refl x * 𝔇.trans t x)| := by
    have hsplit :
        evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x) -
            𝔇.ev (𝔇.refl x * 𝔇.trans t x) =
          (evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x) -
              evLat m (𝔇.refl x * 𝔇.trans t x)) +
            (evLat m (𝔇.refl x * 𝔇.trans t x) - 𝔇.ev (𝔇.refl x * 𝔇.trans t x)) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  linarith

/-- **`MGCI3b` UNCONDITIONAL EQUICONTINUOUS `InterfaceIE1` FOR THERMODYNAMIC `rungEv` LIMITS
    (`interfaceIE1_of_thermo_rungEv_bounded`):**
    For ANY compact topological group `G`, continuous `s`, and uniformly bounded continuous
    site fields `|φ_vol m K x U| ≤ B`, `ClaySpecRealTime4D.eventually_abs_rungEv_shift_sub_le`
    passes through the thermodynamic limit `K → ∞` at every rung `m` and discharges
    `InterfaceIE1.hlim_shift` UNCONDITIONALLY on `euclideanFieldDatum4D ev h` from `hK` and
    pointwise `hlim` alone. -/
theorem interfaceIE1_of_thermo_rungEv_bounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (a_UV : ℝ)
    (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsEuclideanFieldState4D ev)
    (evThermo : ℕ → MvPolynomial Sym ℝ →ₗ[ℝ] ℝ)
    (Ksup : MvPolynomial Sym ℝ → ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s)
    (N_vol : ℕ → ℕ → Fin 4 → ℕ) [∀ m K μ, NeZero (N_vol m K μ)]
    (a_vol β_vol : ℕ → ℕ → ℝ)
    (φ_vol : ∀ m K : ℕ, Site4D (N_vol m K) → (Link4D (N_vol m K) → G) → ℝ)
    (hcont : ∀ (m K : ℕ) (x : Site4D (N_vol m K)), Continuous (φ_vol m K x))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (m K : ℕ) (x : Site4D (N_vol m K)) (U : Link4D (N_vol m K) → G),
      |φ_vol m K x U| ≤ B)
    (hthermo : ∀ (m : ℕ) (p : MvPolynomial Sym ℝ),
      Tendsto (fun K : ℕ ↦ rungEv (N_vol m K) (a_vol m K) (φ_vol m K) s (β_vol m K) p)
        atTop (𝓝 (evThermo m p)))
    (hK : ∀ x ∈ (euclideanFieldDatum4D ev h).Pos, ∃ K : ℝ, ∀ m : ℕ, Ksup x m ≤ K)
    (hlim : ∀ p : MvPolynomial Sym ℝ,
      Tendsto (fun m : ℕ ↦ evThermo m p) atTop (𝓝 ((euclideanFieldDatum4D ev h).ev p))) :
    InterfaceIE1 a_UV (euclideanFieldDatum4D ev h) evThermo Ksup := by
  refine interfaceIE1_of_pointwise_and_equicontinuous a_UV (euclideanFieldDatum4D ev h)
    evThermo Ksup hK hlim ?_
  intro x _ t _ ε hε
  have hev := eventually_abs_rungEv_shift_sub_le (G := G) hB (MvPolynomial.rename symRefl x) x t hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun τ hτ m ↦ ?_⟩
  have hτ_dist : dist τ t < δ := by simpa [Real.dist_eq] using hτ
  have hτ_bound := hδ_ball hτ_dist
  have hdiff_lim :
      Tendsto (fun K : ℕ ↦
        |rungEv (N_vol m K) (a_vol m K) (φ_vol m K) s (β_vol m K)
            (MvPolynomial.rename symRefl x * MvPolynomial.rename (symShift τ) x) -
          rungEv (N_vol m K) (a_vol m K) (φ_vol m K) s (β_vol m K)
            (MvPolynomial.rename symRefl x * MvPolynomial.rename (symShift t) x)|)
        atTop
        (𝓝 |evThermo m (MvPolynomial.rename symRefl x * MvPolynomial.rename (symShift τ) x) -
          evThermo m (MvPolynomial.rename symRefl x * MvPolynomial.rename (symShift t) x)|) :=
    ((hthermo m _).sub (hthermo m _)).abs
  exact le_of_tendsto' hdiff_lim fun K ↦
    hτ_bound (N_vol m K) (a_vol m K) (φ_vol m K) (hcont m K) (hbound m K) s hs (β_vol m K)

/-- **`MGCI3c` THERMODYNAMIC-LIMIT `InterfaceIState` DISCHARGE
    (`interfaceIState_of_thermo_limit`):**
    If at every rung `m`, `evThermo m` is the pointwise `K → ∞` thermodynamic limit of
    finite-volume states `evVol m K` obeying the cold-rung clustering bound up to a vanishing
    finite-volume boundary correction `η_vol x m K → 0`, then `InterfaceIState` holds on
    `evThermo` for all `R : ℕ`. -/
theorem interfaceIState_of_thermo_limit
    (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (β : ℕ → ℝ) (M : ℕ)
    (𝔇 : EuclideanDatum)
    (evThermo : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ)
    (evVol : ℕ → ℕ → 𝔇.Obs →ₗ[ℝ] ℝ)
    (Ksup : 𝔇.Obs → ℕ → ℝ)
    (η_vol : 𝔇.Obs → ℕ → ℕ → ℝ)
    (hthermo : ∀ (m : ℕ) (a : 𝔇.Obs),
      Tendsto (fun K : ℕ ↦ evVol m K a) atTop (𝓝 (evThermo m a)))
    (hη : ∀ x ∈ 𝔇.Pos, ∀ m : ℕ, Tendsto (η_vol x m) atTop (𝓝 0))
    (hvol_cluster : ∀ x ∈ 𝔇.Pos, ∀ m R : ℕ, A (β m) (rungN M m) ≤ 1 / 80 →
      ∀ᶠ K : ℕ in atTop,
        |evVol m K (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R : ℝ)) x) -
            (evVol m K x) ^ 2| ≤
          Ksup x m * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)) +
            η_vol x m K) :
    InterfaceIState A a_UV β M 𝔇 evThermo Ksup := by
  refine ⟨fun x hx m R hcold ↦ ?_⟩
  have hlhs :
      Tendsto (fun K : ℕ ↦
        |evVol m K (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R : ℝ)) x) -
          (evVol m K x) ^ 2|)
        atTop
        (𝓝 |evThermo m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R : ℝ)) x) -
          (evThermo m x) ^ 2|) :=
    ((hthermo m _).sub ((hthermo m x).pow 2)).abs
  have hrhs :
      Tendsto (fun K : ℕ ↦
        Ksup x m * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)) +
          η_vol x m K)
        atTop
        (𝓝 (Ksup x m * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)))) := by
    simpa using tendsto_const_nhds.add (hη x hx m)
  exact le_of_tendsto_of_tendsto hlhs hrhs (hvol_cluster x hx m R hcold)

/-- **`MGCI3d` MASTER WALL-I `MassGapChain` WELD
    (`continuum_yang_mills_gap_and_nontriviality_of_fieldState_and_ursell4`):**
    Composes `MGCI1` (`euclideanFieldDatum4D`), `MGCI2`
    (`notGeneralizedFree_of_datumUrsell4_ne_zero` on 4 compactly supported real Schwartz symbols
    `x₁ x₂ x₃ x₄ : Sym`), `MGCI3b` (unconditional equicontinuous `InterfaceIE1` for thermodynamic
    `rungEv` limits), and `MGCI3c` (thermodynamic `InterfaceIState`) directly into
    `MassGapChain.continuum_yang_mills_gap_and_nontriviality`. -/
theorem continuum_yang_mills_gap_and_nontriviality_of_fieldState_and_ursell4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (A : ℝ → ℕ → ℝ) (β_UV a_UV : ℝ) (ha_UV : 0 < a_UV)
    (I_CRIT : InterfaceICrit A) (I_BASE : InterfaceIBase A β_UV)
    (I_RUNG3 : InterfaceIRung3 A β_UV)
    (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsEuclideanFieldState4D ev)
    (evThermo : ℕ → MvPolynomial Sym ℝ →ₗ[ℝ] ℝ)
    (Ksup : MvPolynomial Sym ℝ → ℕ → ℝ)
    (η_vol : MvPolynomial Sym ℝ → ℕ → ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s)
    (N_vol : ℕ → ℕ → Fin 4 → ℕ) [∀ m K μ, NeZero (N_vol m K μ)]
    (a_vol β_vol : ℕ → ℕ → ℝ)
    (φ_vol : ∀ m K : ℕ, Site4D (N_vol m K) → (Link4D (N_vol m K) → G) → ℝ)
    (hcont : ∀ (m K : ℕ) (x : Site4D (N_vol m K)), Continuous (φ_vol m K x))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (m K : ℕ) (x : Site4D (N_vol m K)) (U : Link4D (N_vol m K) → G),
      |φ_vol m K x U| ≤ B)
    (hthermo : ∀ (m : ℕ) (p : MvPolynomial Sym ℝ),
      Tendsto (fun K : ℕ ↦ rungEv (N_vol m K) (a_vol m K) (φ_vol m K) s (β_vol m K) p)
        atTop (𝓝 (evThermo m p)))
    (hη : ∀ x ∈ (euclideanFieldDatum4D ev h).Pos, ∀ m : ℕ, Tendsto (η_vol x m) atTop (𝓝 0))
    (hvol_cluster : ∀ x ∈ (euclideanFieldDatum4D ev h).Pos, ∀ m R : ℕ,
      A (rungβ I_RUNG3 m) (rungN (2 * I_BASE.L_ss) m) ≤ 1 / 80 →
      ∀ᶠ K : ℕ in atTop,
        |rungEv (N_vol m K) (a_vol m K) (φ_vol m K) s (β_vol m K)
            (MvPolynomial.rename symRefl x *
              MvPolynomial.rename (symShift (a_UV / (13 : ℝ) ^ m * (R : ℝ))) x) -
          (rungEv (N_vol m K) (a_vol m K) (φ_vol m K) s (β_vol m K) x) ^ 2| ≤
          Ksup x m *
              (68 * A (rungβ I_RUNG3 m) (rungN (2 * I_BASE.L_ss) m)) ^
                ((R : ℝ) / (rungN (2 * I_BASE.L_ss) m : ℝ)) +
            η_vol x m K)
    (hK : ∀ x ∈ (euclideanFieldDatum4D ev h).Pos, ∃ K : ℝ, ∀ m : ℕ, Ksup x m ≤ K)
    (hlim : ∀ p : MvPolynomial Sym ℝ,
      Tendsto (fun m : ℕ ↦ evThermo m p) atTop (𝓝 ((euclideanFieldDatum4D ev h).ev p)))
    (x₁ x₂ x₃ x₄ : Sym)
    (hU4_ne : datumUrsell4 (euclideanFieldDatum4D ev h)
      (MvPolynomial.X x₁) (MvPolynomial.X x₂)
      (MvPolynomial.X x₃) (MvPolynomial.X x₄) ≠ 0) :
    ∃ Δ : ℝ,
      (euclideanFieldDatum4D ev h).HasMassGap Δ ∧
      (euclideanFieldDatum4D ev h).NotGeneralizedFree := by
  have hIE1 : InterfaceIE1 a_UV (euclideanFieldDatum4D ev h) evThermo Ksup :=
    interfaceIE1_of_thermo_rungEv_bounded a_UV ev h evThermo Ksup hs N_vol a_vol β_vol
      φ_vol hcont hB hbound hthermo hK hlim
  let evVol : ℕ → ℕ → MvPolynomial Sym ℝ →ₗ[ℝ] ℝ :=
    fun m K ↦ rungEvLinearMap4D (N_vol m K) (a_vol m K) (φ_vol m K) (hcont m K) hs (β_vol m K)
  have hIState : InterfaceIState A a_UV (rungβ I_RUNG3) (2 * I_BASE.L_ss)
      (euclideanFieldDatum4D ev h) evThermo Ksup :=
    interfaceIState_of_thermo_limit A a_UV (rungβ I_RUNG3) (2 * I_BASE.L_ss)
      (euclideanFieldDatum4D ev h) evThermo evVol Ksup η_vol hthermo hη hvol_cluster
  have hx_mem : ∀ y : Sym, MvPolynomial.X y ∈ (euclideanFieldDatum4D ev h).fields :=
    fun y ↦ Submodule.subset_span (R := ℝ) (M := MvPolynomial Sym ℝ) ⟨y, rfl⟩
  have hINT : (euclideanFieldDatum4D ev h).NotGeneralizedFree :=
    notGeneralizedFree_of_datumUrsell4_ne_zero (euclideanFieldDatum4D ev h)
      (hx_mem x₁) (hx_mem x₂) (hx_mem x₃) (hx_mem x₄) hU4_ne
  exact continuum_yang_mills_gap_and_nontriviality A β_UV a_UV ha_UV
    I_CRIT I_BASE I_RUNG3 (euclideanFieldDatum4D ev h) evThermo Ksup hIState hIE1 hINT

/-! ## Section 4 (`MGCI4`). Zero-Open-Hypothesis Foils & Concrete `SU(2)` Anchor -/

/-- **`MGCI4a` EXACT FINITE-TORUS PERIODICITY OBSTRUCTION
    (`not_interfaceIState_of_periodic_posVar`, `0` open hypotheses):**
    Because `MassGapChain.InterfaceIState.hcluster` quantifies over ALL `R : ℕ`, NO periodic
    state `evLat m` of period `P > 0` with strictly positive reflected variance on `x ∈ 𝔇.Pos`
    can satisfy `InterfaceIState` at a cold rung (`0 ≤ A ≤ 1 / 80`). This proves mathematically
    why `InterfaceIState` strictly requires taking the thermodynamic `K → ∞` limit (`MGCI3c`)
    before invoking `MassGapChain.massGap_of_cold_rungs`. -/
theorem not_interfaceIState_of_periodic_posVar
    (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (𝔇 : EuclideanDatum) (evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔇.Obs → ℕ → ℝ)
    (m : ℕ) (hA_nn : 0 ≤ A (β m) (rungN M m)) (hcold : A (β m) (rungN M m) ≤ 1 / 80)
    (x : 𝔇.Obs) (hx : x ∈ 𝔇.Pos)
    (P : ℕ) (hP : 0 < P)
    (hper : ∀ k : ℕ,
      evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * ((k * P : ℕ) : ℝ)) x) =
        evLat m (𝔇.refl x * x))
    (hvar : 0 < evLat m (𝔇.refl x * x) - (evLat m x) ^ 2) :
    ¬ InterfaceIState A a_UV β M 𝔇 evLat Ksup := by
  intro hI
  set v : ℝ := evLat m (𝔇.refl x * x) - (evLat m x) ^ 2
  set q : ℝ := 68 * A (β m) (rungN M m)
  have hq_nn : 0 ≤ q := by linarith
  have hq_lt1 : q < 1 := by linarith
  have hNm_pos : (0 : ℝ) < (rungN M m : ℝ) := by
    have hnat : 0 < rungN M m := by
      unfold rungN
      exact Nat.mul_pos (pow_pos (by norm_num) m) hM
    exact Nat.cast_pos.mpr hnat
  have hα_pos : 0 < (P : ℝ) / (rungN M m : ℝ) := div_pos (Nat.cast_pos.mpr hP) hNm_pos
  set r : ℝ := q ^ ((P : ℝ) / (rungN M m : ℝ))
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hq_nn _
  have hr_lt1 : r < 1 := Real.rpow_lt_one hq_nn hq_lt1 hα_pos
  have hle : ∀ k : ℕ, v ≤ Ksup x m * r ^ k := by
    intro k
    have hcl := hI.hcluster x hx m (k * P) hcold
    rw [hper k, abs_of_pos hvar] at hcl
    have hpow :
        q ^ (((k * P : ℕ) : ℝ) / (rungN M m : ℝ)) = r ^ k := by
      rw [← Real.rpow_natCast r k]
      dsimp only [r]
      rw [← Real.rpow_mul hq_nn]
      congr 1
      push_cast
      ring
    rwa [hpow] at hcl
  have hlim0 : Tendsto (fun k : ℕ ↦ Ksup x m * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).const_mul (Ksup x m)
  have hv_le0 : v ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Filter.Eventually.of_forall hle)
  linarith

/-- **`MGCI4b` TWO-SIDED GAUSSIAN VS. RADEMACHER `datumUrsell4` CONTROL
    (`gaussian_ursell4_zero_and_rademacher_nonzero_foil`, `0` open hypotheses):**
    1. On `ultralocalGaussianDatum`, `datumUrsell4 = 0` on ALL 4-tuples of fields;
    2. On `ultralocalTwoStateDatum`, `datumUrsell4` on `spinGen4D 0` equals `-2 ≠ 0`,
       yielding `ultralocalTwoStateDatum.NotGeneralizedFree` via `MGCI2b`. -/
theorem gaussian_ursell4_zero_and_rademacher_nonzero_foil :
    (∀ a₁ a₂ a₃ a₄ : ultralocalGaussianDatum.Obs,
      a₁ ∈ ultralocalGaussianDatum.fields → a₂ ∈ ultralocalGaussianDatum.fields →
      a₃ ∈ ultralocalGaussianDatum.fields → a₄ ∈ ultralocalGaussianDatum.fields →
      datumUrsell4 ultralocalGaussianDatum a₁ a₂ a₃ a₄ = 0) ∧
    (datumUrsell4 ultralocalTwoStateDatum (spinGen4D 0) (spinGen4D 0)
        (spinGen4D 0) (spinGen4D 0) = -2 ∧
      ultralocalTwoStateDatum.NotGeneralizedFree) := by
  refine ⟨?_, ?_⟩
  · intro a₁ a₂ a₃ a₄ h1 h2 h3 h4
    by_contra hne
    have hng : ultralocalGaussianDatum.NotGeneralizedFree :=
      notGeneralizedFree_of_datumUrsell4_ne_zero ultralocalGaussianDatum h1 h2 h3 h4 hne
    rcases hng with ⟨a, ha, hnotG⟩
    exact hnotG (ultralocalGaussianDatum_all_fields_isGaussian a ha)
  · have hval :
        datumUrsell4 ultralocalTwoStateDatum (spinGen4D 0) (spinGen4D 0)
          (spinGen4D 0) (spinGen4D 0) = -2 := by
      have hne1 : (1 : SpinSet4D) ≠ ⟨{(0 : Fin 4 → ℝ)}⟩ := by
        intro h
        have hpts := congrArg SpinSet4D.pts h
        simp at hpts
      have hev0 : ultralocalTwoStateDatum.ev (spinGen4D 0) = 0 := by
        change (MonoidAlgebra.single (⟨{(0 : Fin 4 → ℝ)}⟩ : SpinSet4D) (1 : ℝ)).coeff 1 = 0
        exact Finsupp.single_eq_of_ne hne1
      have hctr : ctrObs ultralocalTwoStateDatum (spinGen4D 0) = spinGen4D 0 := by
        unfold ctrObs
        rw [hev0, map_zero, sub_zero]
      have hsq : (spinGen4D 0) * (spinGen4D 0) = (1 : SpinObs4D) := by
        rw [spinGen4D, MonoidAlgebra.single_mul_single, SpinSet4D.mul_self_eq_one, mul_one]
        rfl
      have h4 : (spinGen4D 0) * (spinGen4D 0) * (spinGen4D 0) * (spinGen4D 0) =
          (1 : SpinObs4D) := by
        rw [mul_assoc (spinGen4D 0 * spinGen4D 0), hsq, mul_one]
      unfold datumUrsell4 rawUrsell4
      rw [hctr, h4, hsq, ultralocalTwoStateDatum.ev_one]
      norm_num
    refine ⟨hval, notGeneralizedFree_of_datumUrsell4_ne_zero ultralocalTwoStateDatum
      (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩)
      (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩) ?_⟩
    rw [hval]
    norm_num

/-- **`MGCI4c` CONCRETE `SU(2)` LATTICE-MEASURE ANCHOR & UNIFORM EQUICONTINUITY
    (`su2_massGapChain_anchor_and_rungEv_equicontinuity`, `0` open hypotheses):**
    Combines unconditional `InterfaceICrit (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq)`,
    `rungEvLinearMap4D` normalization, square-positivity, and reflection invariance on genuine
    `ymExpect4D SU2Group` (`plaqCellField`), and uniform time-shift equicontinuity across all
    finite 4D tori, spacings, and couplings. -/
theorem su2_massGapChain_anchor_and_rungEv_equicontinuity :
    InterfaceICrit (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) ∧
    (∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a β : ℝ), 0 < a →
      let E := rungEvLinearMap4D N a (plaqCellField su2GaugeCarrier.wilsonPlaq)
        (fun x ↦ continuous_plaqCellField su2GaugeCarrier.continuous_wilsonPlaq x)
        su2GaugeCarrier.continuous_wilsonPlaq β
      E 1 = 1 ∧
      (∀ p : MvPolynomial Sym ℝ, 0 ≤ E (p * p)) ∧
      (∀ p : MvPolynomial Sym ℝ, E (MvPolynomial.rename symRefl p) = E p)) ∧
    (∀ (a b : MvPolynomial Sym ℝ) (t₀ ε : ℝ), 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t - t₀| < δ →
        ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a_lat β : ℝ),
          |rungEv N a_lat (plaqCellField su2GaugeCarrier.wilsonPlaq)
              su2GaugeCarrier.wilsonPlaq β (a * MvPolynomial.rename (symShift t) b) -
            rungEv N a_lat (plaqCellField su2GaugeCarrier.wilsonPlaq)
              su2GaugeCarrier.wilsonPlaq β (a * MvPolynomial.rename (symShift t₀) b)| ≤ ε) := by
  have hs := su2GaugeCarrier.continuous_wilsonPlaq
  have habs : ∀ u : SU2Group, |su2GaugeCarrier.wilsonPlaq u| ≤ su2GaugeCarrier.wilsonPlaq 1 :=
    abs_wilsonPlaq_le su2GaugeCarrier
  have hs1 : 0 < su2GaugeCarrier.wilsonPlaq 1 := wilsonPlaq_one_pos su2GaugeCarrier
  refine ⟨su2GaugeCarrier.interfaceICrit_swapDefect4D, ?_, ?_⟩
  · intro N _ a β ha
    refine ⟨rungEv_one hs β, fun p ↦ rungEv_mul_self_nonneg hs β p, fun p ↦ ?_⟩
    exact rungEv_refl su2GaugeCarrier.wilsonPlaq_conj su2GaugeCarrier.wilsonPlaq_inv β ha
      (fun x U ↦ plaqCellField_cellRefl0 _ su2GaugeCarrier.wilsonPlaq_conj
        su2GaugeCarrier.wilsonPlaq_inv x U) p
  · intro a b t₀ ε hε
    have hev := eventually_abs_rungEv_shift_sub_le (G := SU2Group) zero_le_one a b t₀ hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun t ht N _ a_lat β ↦ ?_⟩
    have ht_dist : dist t t₀ < δ := by simpa [Real.dist_eq] using ht
    exact hδ_ball ht_dist N a_lat (plaqCellField su2GaugeCarrier.wilsonPlaq)
      (fun x ↦ continuous_plaqCellField hs x)
      (fun x U ↦ Aperanton.ClaySpecLatticeVariance4D.abs_plaqCellField_le_one habs hs1 x U)
      su2GaugeCarrier.wilsonPlaq hs β

end

end Aperanton.MassGapChainContinuumInterfaces4D
