/-
  Aperanton/WeierstrassIsogenyComposition.lean -- THE COMPOSITION OF TWO MAPS OF LATTICES IS THE
  COMPOSITION OF THEIR POINTS; A SUBSTITUTION AND ITS VALUES; THE NUMBER OF THE CLASSES OF A KERNEL
  IS MULTIPLICATIVE.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 43 (staked alone at `ad9ddd322f`), items WM0, SV, WM1, WM2, WM3.  It stands on
  `TwistComposition` of desk `agy-r2` (`substHom`, `compRight`, `uDeg_compRight`), which is not
  edited, and on the degree of section 42.

  What is proved (`H : IsMap L₁ L₂ lam n`, `H' : IsMap L₂ L₃ mu m`, `H'' : IsMap L₁ L₃ (mu * lam) k`).
   WM0  `IsMap.comp`: `mu * lam` is a map `Λ₁ → Λ₃` with `m * n`.
   SV   `substHom_mem`: if `u` is regular at `x₀` with the value `x₁` and `R` is regular at `x₁`,
        `substHom u R` is regular at `x₀` with the value of `R` at `x₁`.
   WM1  `IsMap.substHom_uR`: `substHom (uR lam) (uR mu) = uR (mu * lam)`;
        `IsMap.substHom_vR`: `substHom (uR lam) (vR mu) * vR lam = vR (mu * lam)`.
   WM2  `compRight_some`: the two coordinates of `compRight φ ψ`;
        `IsMap.compRight_pointT`: `compRight` of the point of `lam` applied to the point of `mu`
        is the point of `mu * lam`.
   WM3  `IsMap.card_kerSet_comp`: `card kerSet (mu * lam) = card kerSet mu * card kerSet lam`.

  Classical: `W = 0`; the claim is the build.  NOT proved here: the ring of the maps of one
  lattice with its norm; the reduction of a map.  The four-dimensional continuum gap is not
  proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.WeierstrassIsogenyDegree
public import Aperanton.TwistComposition

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Topology Polynomial
open scoped PeriodPair

namespace Aperanton.WeierstrassIsogeny

open Aperanton.WeierstrassAddition Aperanton.ReductionOfPoints Aperanton.EvaluationValuation
  Aperanton.WeierstrassUniformization Aperanton.TwistDegree Aperanton.TwistComposition

noncomputable section

/-! ## SV. A substitution and its values -/

section Subst

variable {K : Type*} [Field K]

/-- The constants, in the ring of the fractions regular at `x₀`. -/
def constE (x₀ : K) : K →+* evalSubring x₀ := (polyE x₀).comp Polynomial.C

lemma coe_constE (x₀ c : K) : ((constE x₀ c : evalSubring x₀) : RatFunc K) = RatFunc.C c := by
  show emb (C c) = RatFunc.C c
  exact RatFunc.algebraMap_C c

lemma evalG_constE (x₀ c : K) : evalG x₀ (constE x₀ c) = c := by
  show evalG x₀ (polyE x₀ (C c)) = c
  rw [evalG_polyE, eval_C]

/-- A polynomial in a fraction regular at `x₀` is regular at `x₀`, with its value. -/
lemma eval₂_mem (x₀ : K) (r : evalSubring x₀) (P : K[X]) :
    P.eval₂ RatFunc.C (r : RatFunc K) = ((P.eval₂ (constE x₀) r : evalSubring x₀) : RatFunc K) ∧
      evalG x₀ (P.eval₂ (constE x₀) r) = P.eval (evalG x₀ r) := by
  constructor
  · have h := Polynomial.hom_eval₂ P (constE x₀) (evalSubring x₀).subtype r
    have hc : (evalSubring x₀).subtype.comp (constE x₀) = RatFunc.C := by
      ext c
      exact coe_constE x₀ c
    rw [hc] at h
    exact h.symm
  · have h := Polynomial.hom_eval₂ P (constE x₀) (evalG x₀) r
    have hc : (evalG x₀).comp (constE x₀) = RingHom.id K := by
      ext c
      exact evalG_constE x₀ c
    rw [hc] at h
    rw [h, Polynomial.eval₂_id]

/-- A substitution does not depend on the proof that its fraction has positive degree. -/
lemma substHom_congr {u u' : RatFunc K} (h : u = u')
    (hd : 0 < max u.num.natDegree u.denom.natDegree)
    (hd' : 0 < max u'.num.natDegree u'.denom.natDegree) : substHom u hd = substHom u' hd' := by
  subst h
  rfl

/-- **SV, a substitution and its values.** If `u` is regular at `x₀` with the value `x₁` and `R`
is regular at `x₁`, then `substHom u R` is regular at `x₀`, with the value of `R` at `x₁`. -/
theorem substHom_mem {u : RatFunc K} (hdeg : 0 < max u.num.natDegree u.denom.natDegree) {x₀ : K}
    (r : evalSubring x₀) (hr : (r : RatFunc K) = u) {x₁ : K} (hx : evalG x₀ r = x₁)
    {R : RatFunc K} (s : evalSubring x₁) (hs : (s : RatFunc K) = R) :
    ∃ q : evalSubring x₀, (q : RatFunc K) = substHom u hdeg R ∧ evalG x₀ q = evalG x₁ s := by
  subst hr hx hs
  obtain ⟨g, h, hh, e⟩ := (mem_evalSubring (evalG x₀ r)).mp s.2
  obtain ⟨hg1, hg2⟩ := eval₂_mem x₀ r g
  obtain ⟨hh1, hh2⟩ := eval₂_mem x₀ r h
  have hunit : IsUnit (h.eval₂ (constE x₀) r) :=
    isUnit_of_evalG_ne_zero x₀ _ (by rw [hh2]; exact hh)
  obtain ⟨w, hw⟩ := hunit
  have e' : substHom (r : RatFunc K) hdeg (s : RatFunc K) *
      substHom (r : RatFunc K) hdeg (emb h) = substHom (r : RatFunc K) hdeg (emb g) := by
    rw [← map_mul, e]
  rw [substHom_emb, substHom_emb, hg1, hh1, ← hw] at e'
  have hw1 : ((w : evalSubring x₀) : RatFunc K) *
      (((w⁻¹ : (evalSubring x₀)ˣ) : evalSubring x₀) : RatFunc K) = 1 := by
    have h1 : (w : evalSubring x₀) * ((w⁻¹ : (evalSubring x₀)ˣ) : evalSubring x₀) = 1 :=
      w.mul_inv
    exact congrArg (fun t : evalSubring x₀ ↦ (t : RatFunc K)) h1
  refine ⟨g.eval₂ (constE x₀) r * ((w⁻¹ : (evalSubring x₀)ˣ) : evalSubring x₀), ?_, ?_⟩
  · show ((g.eval₂ (constE x₀) r : evalSubring x₀) : RatFunc K) *
        (((w⁻¹ : (evalSubring x₀)ˣ) : evalSubring x₀) : RatFunc K) = _
    rw [← e', mul_assoc, hw1, mul_one]
  · have hv : evalG x₀ ((w⁻¹ : (evalSubring x₀)ˣ) : evalSubring x₀) =
        (h.eval (evalG x₀ r))⁻¹ := by
      have h1 : evalG x₀ (w : evalSubring x₀) *
          evalG x₀ ((w⁻¹ : (evalSubring x₀)ˣ) : evalSubring x₀) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hw, hh2] at h1
      exact eq_inv_of_mul_eq_one_right h1
    rw [map_mul, hg2, hv, evalG_apply _ s hh e, div_eq_mul_inv]

/-- The two coordinates of a composition: `compRight φ (X₂, Y₂) = (σX₂·w⁻², σY₂·w⁻³)` with
`σ` the substitution of `X₁/f₁` and `w = Y₁/f₁²`. -/
theorem compRight_some [DecidableEq (RatFunc K)] {a₂ b₂ a₃ b₃ : K} (h2 : (2 : K) ≠ 0)
    (hd₃ : 4 * a₃ ^ 3 + 27 * b₃ ^ 2 ≠ 0) {f₁ : K[X]} (hf₁ : f₁ ≠ 0)
    {φ : (twist a₂ b₂ f₁).Point} (hφ : 0 < uDeg a₂ b₂ f₁ φ) {X₂ Y₂ : RatFunc K}
    (h₂ : (twist a₃ b₃ (X ^ 3 + C a₂ * X + C b₂)).Nonsingular X₂ Y₂) :
    ∃ hns, compRight h2 hd₃ hf₁ hφ (WeierstrassCurve.Affine.Point.some X₂ Y₂ h₂) =
      WeierstrassCurve.Affine.Point.some
        (substHom (compX1 hφ / emb f₁) (compU1Deg hφ) X₂ * (compY1 hφ / emb f₁ ^ 2)⁻¹ ^ 2)
        (substHom (compX1 hφ / emb f₁) (compU1Deg hφ) Y₂ * (compY1 hφ / emb f₁ ^ 2)⁻¹ ^ 3)
        hns := by
  obtain ⟨h', e⟩ := mapCurveHom_some h2 (compDiscR a₂ b₂ hd₃)
    (substHom (compX1 hφ / emb f₁) (compU1Deg hφ)) h₂
  exact ⟨nonsingular_scale (compDiscF1 h2 hd₃ hf₁) (compAEq a₃ hf₁ hφ) (compBEq b₃ hf₁ hφ)
      (mul_inv_cancel₀ (compW1Ne hf₁ hφ)) h',
    (congrArg (scaleHom (compDiscF1 h2 hd₃ hf₁) (compAEq a₃ hf₁ hφ) (compBEq b₃ hf₁ hφ)
      (mul_inv_cancel₀ (compW1Ne hf₁ hφ))) e).trans
      (scaleHom_some (compDiscF1 h2 hd₃ hf₁) (compAEq a₃ hf₁ hφ) (compBEq b₃ hf₁ hφ)
        (mul_inv_cancel₀ (compW1Ne hf₁ hφ)) h')⟩

end Subst

/-- Two points with the same coordinates are equal. -/
lemma point_some_congr {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    WeierstrassCurve.Affine.Point.some x y h = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

/-- The cubic of a pair of periods is not zero. -/
lemma cubicL_ne_zero (L : PeriodPair) : cubicL L ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_eval_cubicL_ne_zero L
  intro h
  rw [h, eval_zero] at hx₀
  exact hx₀ rfl

variable {L₁ L₂ L₃ : PeriodPair} {lam mu : ℂ} {n m k : ℕ}

/-- The fraction `v` is regular, with its value, at an abscissa that is not the value of `℘₁` at
a class of the kernel other than zero. -/
lemma exists_vR {x₀ : ℂ} (hx : ∀ p ∈ ker' L₁ L₂ lam n, x₀ - eU L₁ n p ≠ 0) :
    ∃ r : evalSubring x₀, (r : RatFunc ℂ) = vR L₁ L₂ lam n ∧
      evalG x₀ r = vval L₁ L₂ lam n x₀ := by
  obtain ⟨rv, hrv, hvv⟩ := exists_sum_div (ker' L₁ L₂ lam n)
    (fun p ↦ Nv (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) (fun p ↦ Dv (eU L₁ n p)) x₀
    (fun p hp ↦ by
      show (Dv (eU L₁ n p)).eval x₀ ≠ 0
      rw [eval_Dv]
      exact pow_ne_zero 3 (hx p hp))
  refine ⟨polyE x₀ (C (lam ^ 3)⁻¹) * (1 + rv), ?_, ?_⟩
  · unfold vR
    rw [← hrv]
    rfl
  · rw [map_mul, map_add, map_one, evalG_polyE, hvv, eval_C]
    rfl

namespace IsMap

/-- **WM0.** The product of two maps is a map, with the product of the two multiples. -/
theorem comp (H : IsMap L₁ L₂ lam n) (H' : IsMap L₂ L₃ mu m) :
    IsMap L₁ L₃ (mu * lam) (m * n) where
  ne := mul_ne_zero H'.ne H.ne
  pos := Nat.mul_pos H'.pos H.pos
  map := fun z hz ↦ by
    rw [mul_assoc]
    exact H'.map _ (H.map z hz)
  dual := fun s hs ↦ by
    have h1 : (m : ℂ) * (lam * s) ∈ L₂.lattice := H'.dual (lam * s) (by rwa [← mul_assoc])
    have h2 : (n : ℂ) * ((m : ℂ) * s) ∈ L₁.lattice := H.dual ((m : ℂ) * s) (by
      have e : lam * ((m : ℂ) * s) = (m : ℂ) * (lam * s) := by ring
      rwa [e])
    have e : ((m * n : ℕ) : ℂ) * s = (n : ℂ) * ((m : ℂ) * s) := by
      push_cast
      ring
    rwa [e]

/-- The pair `(0, 0)` is in the kernel. -/
lemma card_kerSet_pos (H : IsMap L₁ L₂ lam n) : 0 < (kerSet L₁ L₂ lam n).card := by
  apply Finset.card_pos.mpr
  refine ⟨(⟨0, H.pos⟩, ⟨0, H.pos⟩), ?_⟩
  rw [mem_kerSet, rep_zero L₁ H.pos, mul_zero]
  exact zero_mem _

lemma uR_deg_pos (H : IsMap L₁ L₂ lam n) :
    0 < max (uR L₁ L₂ lam n).num.natDegree (uR L₁ L₂ lam n).denom.natDegree := by
  rw [H.natDegree_uR]
  exact H.card_kerSet_pos

lemma uDeg_pointT_pos (H : IsMap L₁ L₂ lam n) :
    0 < uDeg (aL L₂) (bL L₂) (cubicL L₁) H.pointT := by
  rw [H.uDeg_pointT]
  exact H.card_kerSet_pos

/-- **WM1, the abscissa.** `u_μ ∘ u_λ = u_{μλ}`. -/
theorem substHom_uR (H : IsMap L₁ L₂ lam n) (H' : IsMap L₂ L₃ mu m)
    (H'' : IsMap L₁ L₃ (mu * lam) k) :
    substHom (uR L₁ L₂ lam n) H.uR_deg_pos (uR L₂ L₃ mu m) = uR L₁ L₃ (mu * lam) k := by
  rw [← sub_eq_zero]
  have hB : {z : ℂ | mu * lam * z ∈ L₃.lattice}.Countable := by
    have h := countable_affine L₃ (mu * lam) 0 H''.ne
    simpa using h
  refine eq_zero_of_infinite_zeros _ (infinite_image_compl L₁ hB) ?_
  rintro x ⟨z, hz, rfl⟩
  have hz3 : mu * lam * z ∉ L₃.lattice := hz
  have hz3' : mu * (lam * z) ∉ L₃.lattice := by rwa [← mul_assoc]
  have hz2 : lam * z ∉ L₂.lattice := fun h ↦ hz3' (H'.map _ h)
  obtain ⟨r1, hr1, hv1⟩ := exists_uR (L₁ := L₁) (L₂ := L₂) (lam := lam) (n := n)
    (x₀ := ℘[L₁] z) fun p hp ↦ H.weierstrassP_ne_eU hz2 hp
  have hx1 : evalG (℘[L₁] z) r1 = ℘[L₂] (lam * z) := by
    rw [hv1, ← H.weierstrassP_mul_eq_uval hz2]
  obtain ⟨r2, hr2, hv2⟩ := exists_uR (L₁ := L₂) (L₂ := L₃) (lam := mu) (n := m)
    (x₀ := ℘[L₂] (lam * z)) fun p hp ↦ H'.weierstrassP_ne_eU hz3' hp
  obtain ⟨q, hq, hvq⟩ := substHom_mem H.uR_deg_pos r1 hr1 hx1 r2 hr2
  obtain ⟨r3, hr3, hv3⟩ := exists_uR (L₁ := L₁) (L₂ := L₃) (lam := mu * lam) (n := k)
    (x₀ := ℘[L₁] z) fun p hp ↦ H''.weierstrassP_ne_eU hz3 hp
  refine ⟨q - r3, ?_, ?_⟩
  · rw [← hq, ← hr3]
    rfl
  · rw [map_sub, hvq, hv2, hv3, ← H'.weierstrassP_mul_eq_uval hz3',
      ← H''.weierstrassP_mul_eq_uval hz3, mul_assoc, sub_self]

/-- **WM1, the ordinate.** `(v_μ ∘ u_λ)·v_λ = v_{μλ}`. -/
theorem substHom_vR (H : IsMap L₁ L₂ lam n) (H' : IsMap L₂ L₃ mu m)
    (H'' : IsMap L₁ L₃ (mu * lam) k) :
    substHom (uR L₁ L₂ lam n) H.uR_deg_pos (vR L₂ L₃ mu m) * vR L₁ L₂ lam n =
      vR L₁ L₃ (mu * lam) k := by
  rw [← sub_eq_zero]
  have hB : ({z : ℂ | mu * lam * z + 0 ∈ L₃.lattice} ∪
      {z : ℂ | 2 * z + 0 ∈ L₁.lattice}).Countable :=
    (countable_affine L₃ (mu * lam) 0 H''.ne).union (countable_affine L₁ 2 0 two_ne_zero)
  refine eq_zero_of_infinite_zeros _ (infinite_image_compl L₁ hB) ?_
  rintro x ⟨z, hz, rfl⟩
  have hz3 : mu * lam * z ∉ L₃.lattice := fun h ↦ hz (Or.inl (by
    show mu * lam * z + 0 ∈ L₃.lattice
    rwa [add_zero]))
  have hz1 : 2 * z ∉ L₁.lattice := fun h ↦ hz (Or.inr (by
    show 2 * z + 0 ∈ L₁.lattice
    rwa [add_zero]))
  have hz3' : mu * (lam * z) ∉ L₃.lattice := by rwa [← mul_assoc]
  have hz2 : lam * z ∉ L₂.lattice := fun h ↦ hz3' (H'.map _ h)
  obtain ⟨r1, hr1, hv1⟩ := exists_uR (L₁ := L₁) (L₂ := L₂) (lam := lam) (n := n)
    (x₀ := ℘[L₁] z) fun p hp ↦ H.weierstrassP_ne_eU hz2 hp
  have hx1 : evalG (℘[L₁] z) r1 = ℘[L₂] (lam * z) := by
    rw [hv1, ← H.weierstrassP_mul_eq_uval hz2]
  obtain ⟨s2, hs2, hw2⟩ := exists_vR (L₁ := L₂) (L₂ := L₃) (lam := mu) (n := m)
    (x₀ := ℘[L₂] (lam * z)) fun p hp ↦ H'.weierstrassP_ne_eU hz3' hp
  obtain ⟨q, hq, hvq⟩ := substHom_mem H.uR_deg_pos r1 hr1 hx1 s2 hs2
  obtain ⟨s1, hs1, hw1⟩ := exists_vR (L₁ := L₁) (L₂ := L₂) (lam := lam) (n := n)
    (x₀ := ℘[L₁] z) fun p hp ↦ H.weierstrassP_ne_eU hz2 hp
  obtain ⟨s3, hs3, hw3⟩ := exists_vR (L₁ := L₁) (L₂ := L₃) (lam := mu * lam) (n := k)
    (x₀ := ℘[L₁] z) fun p hp ↦ H''.weierstrassP_ne_eU hz3 hp
  refine ⟨q * s1 - s3, ?_, ?_⟩
  · rw [← hq, ← hs1, ← hs3]
    rfl
  · rw [map_sub, map_mul, hvq, hw2, hw1, hw3]
    have e1 := H.derivWeierstrassP_mul_eq_vval hz2
    have e2 := H'.derivWeierstrassP_mul_eq_vval hz3'
    have e3 : ℘'[L₃] (mu * (lam * z)) / 2 =
        ℘'[L₁] z / 2 * vval L₁ L₃ (mu * lam) k (℘[L₁] z) := by
      have h := H''.derivWeierstrassP_mul_eq_vval hz3
      rwa [mul_assoc] at h
    have hy0 := half_deriv_ne_zero L₁ hz1
    have key : ℘'[L₁] z / 2 * (vval L₂ L₃ mu m (℘[L₂] (lam * z)) * vval L₁ L₂ lam n (℘[L₁] z) -
        vval L₁ L₃ (mu * lam) k (℘[L₁] z)) = 0 := by
      linear_combination (-vval L₂ L₃ mu m (℘[L₂] (lam * z))) * e1 - e2 + e3
    exact (mul_eq_zero.mp key).resolve_left hy0

open Classical in
/-- **WM2, the points.** `compRight` of the point of `lam`, applied to the point of `mu`, is the
point of `mu * lam`. -/
theorem compRight_pointT (H : IsMap L₁ L₂ lam n) (H' : IsMap L₂ L₃ mu m)
    (H'' : IsMap L₁ L₃ (mu * lam) k) :
    compRight two_ne_zero (disc_ne_zero L₃) (cubicL_ne_zero L₁) H.uDeg_pointT_pos H'.pointT =
      H''.pointT := by
  have hf₁ := cubicL_ne_zero L₁
  have hfe : emb (cubicL L₁) ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hf₁
  have hX1 : compX1 H.uDeg_pointT_pos = xP L₁ L₂ lam n ∧
      compY1 H.uDeg_pointT_pos = yP L₁ L₂ lam n := by
    have h := compPhiEq H.uDeg_pointT_pos
    unfold IsMap.pointT at h
    rw [WeierstrassCurve.Affine.Point.some.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have hu : compX1 H.uDeg_pointT_pos / emb (cubicL L₁) = uR L₁ L₂ lam n := by
    rw [hX1.1]
    unfold xP
    exact mul_div_cancel_right₀ _ hfe
  have hw : compY1 H.uDeg_pointT_pos / emb (cubicL L₁) ^ 2 = vR L₁ L₂ lam n := by
    rw [hX1.2]
    unfold yP
    rw [map_pow]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hfe)
  have hσ : substHom (compX1 H.uDeg_pointT_pos / emb (cubicL L₁))
      (compU1Deg H.uDeg_pointT_pos) = substHom (uR L₁ L₂ lam n) H.uR_deg_pos :=
    substHom_congr hu _ _
  have hvne : vR L₁ L₂ lam n ≠ 0 := by
    rw [← hw]
    exact compW1Ne hf₁ H.uDeg_pointT_pos
  have hs2 : substHom (uR L₁ L₂ lam n) H.uR_deg_pos (emb (cubicL L₂)) =
      emb (cubicL L₁) * vR L₁ L₂ lam n ^ 2 := by
    rw [← hσ, ← hw]
    exact compSigmaF2 hf₁ H.uDeg_pointT_pos
  have m1 := H.substHom_uR H' H''
  have m2 := H.substHom_vR H' H''
  obtain ⟨hns, e⟩ := compRight_some two_ne_zero (disc_ne_zero L₃) hf₁ H.uDeg_pointT_pos
    (X₂ := xP L₂ L₃ mu m) (Y₂ := yP L₂ L₃ mu m) (twistL_eq_twist L₂ L₃ ▸ H'.nonsingular_point)
  have hP' : H'.pointT = WeierstrassCurve.Affine.Point.some (xP L₂ L₃ mu m) (yP L₂ L₃ mu m)
      (twistL_eq_twist L₂ L₃ ▸ H'.nonsingular_point) := rfl
  rw [hP']
  refine e.trans (point_some_congr _ _ ?_ ?_)
  · rw [hσ, hw]
    unfold xP
    rw [map_mul, hs2, m1]
    field_simp
  · rw [hσ, hw]
    unfold yP
    rw [map_mul, map_pow, map_pow, hs2, ← m2]
    field_simp
    rw [map_pow]

open Classical in
/-- **WM3, the count is multiplicative.** -/
theorem card_kerSet_comp (H : IsMap L₁ L₂ lam n) (H' : IsMap L₂ L₃ mu m) :
    (kerSet L₁ L₃ (mu * lam) (m * n)).card =
      (kerSet L₂ L₃ mu m).card * (kerSet L₁ L₂ lam n).card := by
  have H'' := H.comp H'
  have h1 := uDeg_compRight two_ne_zero (disc_ne_zero L₃) (cubicL_ne_zero L₁) H.uDeg_pointT_pos
    H'.pointT
  rw [H.compRight_pointT H' H'', H''.uDeg_pointT, H.uDeg_pointT] at h1
  rw [h1]
  congr 1
  exact H'.uDeg_pointT

end IsMap

end

end Aperanton.WeierstrassIsogeny
