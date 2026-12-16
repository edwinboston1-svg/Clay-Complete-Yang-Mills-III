/-
  Aperanton/CMPointInseparable.lean -- THE SEAM: FOR A MULTIPLICATION `ω` IN THE MAXIMAL IDEAL OF THE
  PLACE, THE REDUCED ABSCISSA OF THE POINT OF `ω` IS `αx^p + β`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 49 (staked alone at `60a1009bf9`), items C1, C2, C3.  It stands on `RatFuncDerivative`
  (D0 to D5) and on `CMPointReduction` (F3).

   C1  `ratDeriv_uR`: for a multiplier `λ ≠ 0`, `ratDeriv (uR) = (C λ)·vR`: the cotangent identity.
   C2  `natDegree_denom_uR_lt`: the denominator of `uR` has smaller degree than its numerator;
       `IsMap.natDegree_denom_uR_lt_card`: it is smaller than the number of classes of the kernel.
   C3  `exists_affine_abscissa`: in the setting of F3, with `p` a prime and `w ∈ A`, `↑w = ω`,
       `residue w = 0`: the reduction of the point of `ω` is a point of abscissa
       `(C α·X^p + C β)·f̃` with `α ≠ 0`.

  The route of C3 (page 49.2): the reduced point is not zero (F3), so `u = uR` and `v = vR` are in
  the Gauss ring; `ratDeriv ũ = ω̃·ṽ = 0` (C1, D4); the residue field has characteristic `p`
  (`p = w(t − w)`); numerator and denominator of `ũ` are of the form `g(X^p)` (D3); the larger of
  their degrees is `p` (F3); the denominator has degree `< p` (C2, D5), so it is `1`, and the
  numerator is `αX^p + β`.

  Classical: `W = 0`; the claim is the build.  NOT proved here: that such a place and such a lattice
  exist for a given form ((F1), (F2), staked by desk `agy-r2`); the descent to `𝔽_p`.  The
  four-dimensional continuum gap is not proved.  No proof holes, no added postulates, no
  kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.RatFuncDerivative
public import Aperanton.CMPointReduction

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open Filter Topology Polynomial IsLocalRing
open scoped PeriodPair

namespace Aperanton.WeierstrassIsogeny

open Aperanton.WeierstrassAddition Aperanton.ReductionOfPoints Aperanton.EvaluationValuation
  Aperanton.TwistDegree Aperanton.TwistComposition Aperanton.ReductionOfComposition
  Aperanton.ReductionSqueeze Aperanton.RatFuncDerivative Aperanton.GaussValuation

noncomputable section

/-! ## The fractions of one class, as polynomials -/

/-- The numerator of the fraction of `u` at a class is of degree at most one. -/
lemma Nu_eq (a b e c : ℂ) : Nu a b e c = C (a + 3 * e ^ 2) * X + C (b - 2 * e ^ 3 + c) := by
  unfold Nu cubic
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

lemma Nv_eq (a b e c : ℂ) :
    Nv a b e c = C (-(a + 3 * e ^ 2)) * X + C (2 * e ^ 3 - b - 3 * c) := by
  unfold Nv cubic
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg]
  ring

lemma Du_ne_zero (e : ℂ) : Du e ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero e)

lemma Dv_ne_zero (e : ℂ) : Dv e ≠ 0 := pow_ne_zero 3 (X_sub_C_ne_zero e)

lemma natDegree_Du (e : ℂ) : (Du e).natDegree = 2 := by
  unfold Du
  rw [natDegree_pow, natDegree_X_sub_C]

lemma natDegree_Nu_le (a b e c : ℂ) : (Nu a b e c).natDegree ≤ 1 := by
  rw [Nu_eq]
  exact natDegree_linear_le

/-- The derivative of the fraction of `u` at a class is the fraction of `v`, when `c` is the value
of the cubic at `e`. -/
lemma ratDeriv_term (a b e : ℂ) :
    ratDeriv (algebraMap ℂ[X] (RatFunc ℂ) (Nu a b e (e ^ 3 + a * e + b)) /
        algebraMap ℂ[X] (RatFunc ℂ) (Du e)) =
      algebraMap ℂ[X] (RatFunc ℂ) (Nv a b e (e ^ 3 + a * e + b)) /
        algebraMap ℂ[X] (RatFunc ℂ) (Dv e) := by
  have hs : derivative (X - C e : ℂ[X]) = 1 := by
    rw [derivative_sub, derivative_X, derivative_C, sub_zero]
  have hNu' : derivative (Nu a b e (e ^ 3 + a * e + b)) = C (a + 3 * e ^ 2) := by
    rw [Nu_eq, derivative_add, derivative_mul, derivative_C, derivative_C, derivative_X, zero_mul,
      zero_add, mul_one, add_zero]
  have hDu' : derivative (Du e) = C 2 * (X - C e) := by
    unfold Du
    rw [derivative_sq, hs, mul_one]
  rw [ratDeriv_div _ _ (Du_ne_zero e), div_eq_div_iff
    (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (Du_ne_zero e)))
    (RatFunc.algebraMap_ne_zero (Dv_ne_zero e)), ← map_mul, ← map_mul]
  congr 1
  rw [hNu', hDu', Nu_eq, Nv_eq]
  unfold Du Dv
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg]
  ring

/-! ## C1. The cotangent identity -/

/-- **C1, the cotangent identity.** `u′ = λ·v`. -/
theorem ratDeriv_uR (L₁ L₂ : PeriodPair) {lam : ℂ} (hlam : lam ≠ 0) (n : ℕ) :
    ratDeriv (uR L₁ L₂ lam n) = emb (C lam) * vR L₁ L₂ lam n := by
  have hterm : ∀ p ∈ ker' L₁ L₂ lam n,
      ratDeriv (algebraMap ℂ[X] (RatFunc ℂ) (Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) /
        algebraMap ℂ[X] (RatFunc ℂ) (Du (eU L₁ n p))) =
      algebraMap ℂ[X] (RatFunc ℂ) (Nv (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) /
        algebraMap ℂ[X] (RatFunc ℂ) (Dv (eU L₁ n p)) := by
    intro p _
    have hc : cU L₁ n p = eU L₁ n p ^ 3 + aL L₁ * eU L₁ n p + bL L₁ := eval_cubic _ _ _
    rw [hc]
    exact ratDeriv_term _ _ _
  have hu : uR L₁ L₂ lam n = algebraMap ℂ[X] (RatFunc ℂ) (C (lam ^ 2)⁻¹) *
      (algebraMap ℂ[X] (RatFunc ℂ) X + ∑ p ∈ ker' L₁ L₂ lam n,
        algebraMap ℂ[X] (RatFunc ℂ) (Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) /
          algebraMap ℂ[X] (RatFunc ℂ) (Du (eU L₁ n p))) := rfl
  have hv : vR L₁ L₂ lam n = algebraMap ℂ[X] (RatFunc ℂ) (C (lam ^ 3)⁻¹) *
      (1 + ∑ p ∈ ker' L₁ L₂ lam n,
        algebraMap ℂ[X] (RatFunc ℂ) (Nv (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) /
          algebraMap ℂ[X] (RatFunc ℂ) (Dv (eU L₁ n p))) := rfl
  have he : emb (C lam) = algebraMap ℂ[X] (RatFunc ℂ) (C lam) := rfl
  rw [hu, hv, he, ratDeriv_C_mul, ratDeriv_add, ratDeriv_algebraMap, derivative_X, map_one,
    ratDeriv_sum, Finset.sum_congr rfl hterm, ← mul_assoc, ← map_mul, ← C_mul]
  congr 3
  field_simp

/-! ## C2. The pole at infinity -/

/-- A fraction that is zero or of negative degree. -/
private def Small (x : RatFunc ℂ) : Prop := x = 0 ∨ RatFunc.intDegree x ≤ -1

private lemma small_add {x y : RatFunc ℂ} (hx : Small x) (hy : Small y) : Small (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  rcases hy with hy0 | hy
  · rw [hy0, add_zero]
    exact hx
  rcases hx with hx0 | hx
  · rw [hx0, zero_add]
    exact Or.inr hy
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, RatFunc.intDegree_zero] at hy
    omega
  exact Or.inr ((RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy))

private lemma small_term (a b e c : ℂ) :
    Small (algebraMap ℂ[X] (RatFunc ℂ) (Nu a b e c) / algebraMap ℂ[X] (RatFunc ℂ) (Du e)) := by
  by_cases hN : Nu a b e c = 0
  · left
    rw [hN, map_zero, zero_div]
  · right
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hN)
      (RatFunc.algebraMap_ne_zero (Du_ne_zero e)), RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial, natDegree_Du]
    have h := natDegree_Nu_le a b e c
    omega

/-- **C2, the pole at infinity.** The denominator of `uR` has smaller degree than its numerator. -/
theorem natDegree_denom_uR_lt (L₁ L₂ : PeriodPair) {lam : ℂ} (hlam : lam ≠ 0) (n : ℕ) :
    (uR L₁ L₂ lam n).denom.natDegree < (uR L₁ L₂ lam n).num.natDegree := by
  have hu : uR L₁ L₂ lam n = algebraMap ℂ[X] (RatFunc ℂ) (C (lam ^ 2)⁻¹) *
      (algebraMap ℂ[X] (RatFunc ℂ) X + ∑ p ∈ ker' L₁ L₂ lam n,
        algebraMap ℂ[X] (RatFunc ℂ) (Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) /
          algebraMap ℂ[X] (RatFunc ℂ) (Du (eU L₁ n p))) := rfl
  have hS : Small (∑ p ∈ ker' L₁ L₂ lam n,
      algebraMap ℂ[X] (RatFunc ℂ) (Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) /
        algebraMap ℂ[X] (RatFunc ℂ) (Du (eU L₁ n p))) :=
    Finset.sum_induction _ Small (fun _ _ ↦ small_add) (Or.inl rfl)
      (fun p _ ↦ small_term _ _ _ _)
  obtain ⟨S, hSdef⟩ : ∃ S : RatFunc ℂ, S = ∑ p ∈ ker' L₁ L₂ lam n,
      algebraMap ℂ[X] (RatFunc ℂ) (Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) /
        algebraMap ℂ[X] (RatFunc ℂ) (Du (eU L₁ n p)) := ⟨_, rfl⟩
  rw [← hSdef] at hS hu
  have hX1 : RatFunc.intDegree (algebraMap ℂ[X] (RatFunc ℂ) X) = 1 := by
    rw [RatFunc.intDegree_polynomial, natDegree_X]
    rfl
  have hXne : algebraMap ℂ[X] (RatFunc ℂ) X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  -- `X + S` is not zero and has degree at least one
  have hT : algebraMap ℂ[X] (RatFunc ℂ) X + S ≠ 0 ∧
      1 ≤ RatFunc.intDegree (algebraMap ℂ[X] (RatFunc ℂ) X + S) := by
    rcases hS with hS0 | hS
    · rw [hS0, add_zero]
      exact ⟨hXne, hX1.ge⟩
    · have hSne : S ≠ 0 := by
        intro h0
        rw [h0, RatFunc.intDegree_zero] at hS
        omega
      have hne : algebraMap ℂ[X] (RatFunc ℂ) X + S ≠ 0 := by
        intro h0
        have hX : algebraMap ℂ[X] (RatFunc ℂ) X = -S := eq_neg_of_add_eq_zero_left h0
        rw [hX, RatFunc.intDegree_neg] at hX1
        omega
      refine ⟨hne, ?_⟩
      by_contra hlt
      have hle : RatFunc.intDegree (algebraMap ℂ[X] (RatFunc ℂ) X + S) ≤ 0 := by omega
      have hXeq : algebraMap ℂ[X] (RatFunc ℂ) X = (algebraMap ℂ[X] (RatFunc ℂ) X + S) + -S := by
        ring
      have hbound := RatFunc.intDegree_add_le (x := algebraMap ℂ[X] (RatFunc ℂ) X + S)
        (y := -S) (neg_ne_zero.mpr hSne) (by rw [← hXeq]; exact hXne)
      rw [← hXeq, hX1, RatFunc.intDegree_neg] at hbound
      have hmax := max_le hle (hS.trans (by norm_num : (-1 : ℤ) ≤ 0))
      omega
  have hC : algebraMap ℂ[X] (RatFunc ℂ) (C (lam ^ 2)⁻¹) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (C_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hlam)))
  have hdeg : 1 ≤ RatFunc.intDegree (uR L₁ L₂ lam n) := by
    rw [hu, RatFunc.intDegree_mul hC hT.1, RatFunc.intDegree_polynomial, natDegree_C]
    simpa using hT.2
  unfold RatFunc.intDegree at hdeg
  omega

/-- **C2.** The denominator of the fraction of a map has degree smaller than the number of the
classes of the kernel. -/
theorem IsMap.natDegree_denom_uR_lt_card {L₁ L₂ : PeriodPair} {lam : ℂ} {n : ℕ}
    (H : IsMap L₁ L₂ lam n) :
    (uR L₁ L₂ lam n).denom.natDegree < (kerSet L₁ L₂ lam n).card := by
  have h1 := natDegree_denom_uR_lt L₁ L₂ H.ne n
  have h2 := H.natDegree_uR
  omega

/-! ## The ordinate, on the twist of a spelled pair -/

/-- On the twist of a pair of `K` equal to the coercions of a pair of `A`, by its own cubic, the
ordinate of a point is in the Gauss ring when the abscissa is. -/
theorem y_mem_of_x_mem_sp {K : Type*} [Field K] (A : ValuationSubring K) {a b : A} {aK bK : K}
    (ha : (a : K) = aK) (hb : (b : K) = bK) {Xc Yc : RatFunc K}
    (h : (twist aK bK (X ^ 3 + C aK * X + C bK)).Nonsingular Xc Yc)
    (hX : Xc ∈ gaussSubring A) : Yc ∈ gaussSubring A := by
  subst ha hb
  exact ordinate_memG A (cubicA A a b) (cubicA_map_subtype A a b) h hX

/-! ## C3. The seam -/

section Seam

variable (A : ValuationSubring ℂ) {a b : A} (hg : Good A a b) (L : PeriodPair)
  (ha : (a : ℂ) = aL L) (hb : (b : ℂ) = bL L) {ω : ℂ}
  (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) {t : ℤ} {p : ℕ} [hpp : Fact p.Prime] (hp : 0 < p)
  (hlt : t ^ 2 < 4 * (p : ℤ)) (hq : ω ^ 2 - t * ω + p = 0)

include hq in
/-- The residue field has characteristic `p` when `ω` is in the maximal ideal. -/
theorem charP_residue_of_mem (w : A) (hw : (w : ℂ) = ω) (hw0 : residue A w = 0) :
    CharP (ResidueField A) p := by
  have e : ((p : ℕ) : A) = w * ((t : ℤ) - w) := by
    apply Subtype.ext
    show (((p : ℕ) : A) : ℂ) = (w : ℂ) * ((((t : ℤ) : A) : ℂ) - (w : ℂ))
    have hp' : (((p : ℕ) : A) : ℂ) = (p : ℂ) := map_natCast A.subtype p
    have ht' : ((((t : ℤ) : A)) : ℂ) = (t : ℂ) := map_intCast A.subtype t
    rw [hw, hp', ht']
    linear_combination hq
  have h0 : ((p : ℕ) : ResidueField A) = 0 := by
    rw [← map_natCast (residue A) p, e, map_mul, hw0, zero_mul]
  exact (CharP.charP_iff_prime_eq_zero hpp.out).mpr h0

open Classical in
include hlt in
/-- **C3, the seam.** For a multiplication `ω` in the maximal ideal of the place, the reduction of
the point of `ω` has abscissa `(C α·X^p + C β)·f̃`, `α ≠ 0`. -/
theorem exists_affine_abscissa (w : A) (hw : (w : ℂ) = ω) (hw0 : residue A w = 0) :
    ∃ (α β : ResidueField A) (Y : RatFunc (ResidueField A))
      (h : (twist (residue A a) (residue A b)
        (X ^ 3 + C (residue A a) * X + C (residue A b))).Nonsingular
          (emb (C α * X ^ p + C β) * emb (X ^ 3 + C (residue A a) * X + C (residue A b))) Y),
      α ≠ 0 ∧
        redTw A hg (cubicA A a b) (monic_cubicA A a b) ha hb (cubicA_map_subtype_sp A ha hb)
          (cubicA_map_residue A a b) (isMap_of_quadratic L hω hp hq).pointC =
          WeierstrassCurve.Affine.Point.some _ Y h := by
  have hchar : CharP (ResidueField A) p := charP_residue_of_mem A hq w hw hw0
  have H := isMap_of_quadratic L hω hp hq
  have hc : cubicL L = X ^ 3 + C (aL L) * X + C (bL L) := rfl
  have hdeg := uDeg_redTw_point A hg L ha hb hω hp hlt hq
  -- the point, with its two coordinates
  have hnsT : (twist (aL L) (bL L) (cubicL L)).Nonsingular (xP L L ω p) (yP L L ω p) :=
    twistL_eq_twist L L ▸ H.nonsingular_point
  have hnsC : (twist (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L))).Nonsingular
      (xP L L ω p) (yP L L ω p) := hnsT
  have eπ : (isMap_of_quadratic L hω hp hq).pointC =
      WeierstrassCurve.Affine.Point.some _ _ hnsC := rfl
  rw [eπ] at hdeg ⊢
  -- the abscissa is in the Gauss ring
  have hX : xP L L ω p ∈ gaussSubring A := by
    by_contra hX
    rw [redTw_some_of_notMem A hg (cubicA A a b) (monic_cubicA A a b) ha hb
      (cubicA_map_subtype_sp A ha hb) (cubicA_map_residue A a b) hnsC hX, uDeg_zero] at hdeg
    omega
  have hY : yP L L ω p ∈ gaussSubring A := y_mem_of_x_mem_sp A ha hb hnsC hX
  obtain ⟨hns, e⟩ := redTw_some_of_mem A hg (cubicA A a b) (monic_cubicA A a b) ha hb
    (cubicA_map_subtype_sp A ha hb) (cubicA_map_residue A a b) hnsC ⟨xP L L ω p, hX⟩
    ⟨yP L L ω p, hY⟩ rfl rfl
  rw [e] at hdeg ⊢
  -- `f` is a unit of the Gauss ring; `u = uR`, `v = vR` are in it
  have hrho : rho A (cubicA A a b) ≠ 0 := by
    rw [rho_apply]
    exact ((monic_cubicA A a b).map _).ne_zero
  have hiota : iota A (cubicA A a b) = emb (cubicL L) := by
    rw [iota_apply, cubicA_map_subtype_sp A ha hb, hc]
    rfl
  have hfe : emb (cubicL L) ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr (cubicL_ne_zero L)
  obtain ⟨vf, hvf⟩ := (isUnit_polyG A (cubicA A a b) hrho).exists_right_inv
  have hvfK : (vf : RatFunc ℂ) = (emb (cubicL L))⁻¹ := by
    have h1 : iota A (cubicA A a b) * (vf : RatFunc ℂ) = 1 := congrArg Subtype.val hvf
    rw [hiota] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hvfk : resG A vf = (algebraMap (ResidueField A)[X] (RatFunc (ResidueField A))
      (X ^ 3 + C (residue A a) * X + C (residue A b)))⁻¹ := by
    have h1 := congrArg (resG A) hvf
    rw [map_mul, map_one, resG_polyG, rho_apply, cubicA_map_residue] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hfk : algebraMap (ResidueField A)[X] (RatFunc (ResidueField A))
      (X ^ 3 + C (residue A a) * X + C (residue A b)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (monic_cubic_poly _ _).ne_zero
  -- `u`
  have hrU : (((⟨xP L L ω p, hX⟩ : gaussSubring A) * vf : gaussSubring A) : RatFunc ℂ) =
      uR L L ω p := by
    show xP L L ω p * (vf : RatFunc ℂ) = _
    rw [hvfK]
    unfold xP
    rw [mul_assoc, mul_inv_cancel₀ hfe, mul_one]
  -- `v`
  have hrV : (((⟨yP L L ω p, hY⟩ : gaussSubring A) * vf ^ 2 : gaussSubring A) : RatFunc ℂ) =
      vR L L ω p := by
    show yP L L ω p * (vf : RatFunc ℂ) ^ 2 = _
    rw [hvfK]
    unfold yP
    rw [map_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hfe, one_pow, mul_one]
  -- the reduced abscissa is `ũ·f̃`
  have hXt : resG A ⟨xP L L ω p, hX⟩ =
      resG A ((⟨xP L L ω p, hX⟩ : gaussSubring A) * vf) *
        algebraMap (ResidueField A)[X] (RatFunc (ResidueField A))
          (X ^ 3 + C (residue A a) * X + C (residue A b)) := by
    rw [map_mul, hvfk, mul_assoc, inv_mul_cancel₀ hfk, mul_one]
  -- the derivative of `ũ` is zero
  obtain ⟨q, hq1, hq2⟩ := ratDeriv_memG A ((⟨xP L L ω p, hX⟩ : gaussSubring A) * vf)
  have hqe : q = constG A w * ((⟨yP L L ω p, hY⟩ : gaussSubring A) * vf ^ 2) := by
    apply Subtype.ext
    show (q : RatFunc ℂ) = (constG A w : RatFunc ℂ) *
      (((⟨yP L L ω p, hY⟩ : gaussSubring A) * vf ^ 2 : gaussSubring A) : RatFunc ℂ)
    rw [hq1, hrU, hrV, coe_constG, hw, ratDeriv_uR L L H.ne p]
    exact congrArg (· * vR L L ω p) (RatFunc.algebraMap_C ω)
  have hder : ratDeriv (resG A ((⟨xP L L ω p, hX⟩ : gaussSubring A) * vf)) = 0 := by
    rw [← hq2, hqe, map_mul, resG_constG, hw0, map_zero, zero_mul]
  obtain ⟨hnum, hden⟩ := expand_contract_of_ratDeriv_eq_zero p hder
  -- name the reduced fraction
  obtain ⟨ut, hut⟩ : ∃ ut : RatFunc (ResidueField A),
      ut = resG A ((⟨xP L L ω p, hX⟩ : gaussSubring A) * vf) := ⟨_, rfl⟩
  rw [← hut] at hXt hnum hden
  -- its degree is `p`
  have hdeg' : max ut.num.natDegree ut.denom.natDegree = p := by
    have h1 : uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
        (WeierstrassCurve.Affine.Point.some _ _ hns) =
        max (resG A ⟨xP L L ω p, hX⟩ / algebraMap (ResidueField A)[X]
            (RatFunc (ResidueField A))
            (X ^ 3 + C (residue A a) * X + C (residue A b))).num.natDegree
          (resG A ⟨xP L L ω p, hX⟩ / algebraMap (ResidueField A)[X]
            (RatFunc (ResidueField A))
            (X ^ 3 + C (residue A a) * X + C (residue A b))).denom.natDegree := rfl
    rw [h1, hXt, mul_div_assoc, div_self hfk, mul_one] at hdeg
    exact hdeg
  -- the denominator has degree `< p`
  have hcard : (kerSet L L ω p).card = p := by
    have h1 := uDeg_pointT_of_quadratic L hω hp hlt hq
    rw [(isMap_of_quadratic L hω hp hq).uDeg_pointT] at h1
    exact h1
  have hdlt : ut.denom.natDegree < p := by
    have h1 := natDegree_denom_resG_le A ((⟨xP L L ω p, hX⟩ : gaussSubring A) * vf)
    rw [← hut, hrU] at h1
    have h2 := H.natDegree_denom_uR_lt_card
    omega
  -- so the denominator is `1`
  have hd0 : ut.denom.natDegree = 0 := by
    rw [← hden, natDegree_expand] at hdlt
    by_contra hne
    have h1 : 1 ≤ (contract p ut.denom).natDegree := by
      rw [← hden, natDegree_expand] at hne
      by_contra h0
      apply hne
      have : (contract p ut.denom).natDegree = 0 := by omega
      rw [this, zero_mul]
    nlinarith
  have hd1 : ut.denom = 1 := by
    have hmon := RatFunc.monic_denom ut
    have h1 := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have h2 : ut.denom.coeff 0 = 1 := by
      have h3 : ut.denom.leadingCoeff = 1 := hmon
      unfold Polynomial.leadingCoeff at h3
      rwa [hd0] at h3
    rw [h1, h2, map_one]
  -- and the numerator is `αX^p + β`
  have hnp : ut.num.natDegree = p := by
    rw [hd0] at hdeg'
    simpa using hdeg'
  have hn1 : (contract p ut.num).natDegree = 1 := by
    rw [← hnum, natDegree_expand] at hnp
    have hp1 : 0 < p := hp
    nlinarith [Nat.eq_of_mul_eq_mul_right hp1 (by rw [one_mul]; exact hnp :
      (contract p ut.num).natDegree * p = 1 * p)]
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hn1.le
  have hα : (contract p ut.num).coeff 1 ≠ 0 := by
    intro h0
    have h1 : (contract p ut.num).leadingCoeff = 0 := by
      unfold Polynomial.leadingCoeff
      rw [hn1]
      exact h0
    rw [Polynomial.leadingCoeff_eq_zero] at h1
    rw [h1, natDegree_zero] at hn1
    omega
  have hnum' : ut.num = C ((contract p ut.num).coeff 1) * X ^ p +
      C ((contract p ut.num).coeff 0) := by
    conv_lhs => rw [← hnum, hlin]
    rw [map_add, map_mul, expand_C, expand_C, expand_X]
  have hut' : ut = algebraMap (ResidueField A)[X] (RatFunc (ResidueField A))
      (C ((contract p ut.num).coeff 1) * X ^ p + C ((contract p ut.num).coeff 0)) := by
    have h1 := RatFunc.num_div_denom ut
    rw [hd1, map_one, div_one] at h1
    rw [← hnum']
    exact h1.symm
  have hXfin : resG A ⟨xP L L ω p, hX⟩ =
      emb (C ((contract p ut.num).coeff 1) * X ^ p + C ((contract p ut.num).coeff 0)) *
        emb (X ^ 3 + C (residue A a) * X + C (residue A b)) := by
    rw [hXt]
    conv_lhs => rw [hut']
    rfl
  have hns' : (twist (residue A a) (residue A b)
      (X ^ 3 + C (residue A a) * X + C (residue A b))).Nonsingular
      (emb (C ((contract p ut.num).coeff 1) * X ^ p + C ((contract p ut.num).coeff 0)) *
        emb (X ^ 3 + C (residue A a) * X + C (residue A b)))
      (resG A ⟨yP L L ω p, hY⟩) := by
    rw [← hXfin]
    exact hns
  exact ⟨_, _, _, hns', hα, point_some_congr hns hns' hXfin rfl⟩

end Seam

end

end Aperanton.WeierstrassIsogeny
