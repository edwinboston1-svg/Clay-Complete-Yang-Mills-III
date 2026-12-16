/-
  Aperanton/MapsOfTwoCurves.lean

  THE PAIRS BETWEEN TWO CURVES; THE SCALINGS; THE MAP OF THE REDUCED POINTS THAT A MAP OF LATTICES INDUCES.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 57, items T1 to T6, staked at f430beb1d7 before this file existed.  Seat bb5b99c7, 2026-11-17.

  WHAT THIS FILE PROVES.
    T1  `AgreesH φ e`: a point of the twist of the second curve by the cubic of the first, and an additive map of
        the points of the first curve to the second, equal outside a finite set; `agreesH_zero`, `AgreesH.add`,
        `AgreesH.neg`; `agrees_iff_agreesH`: `Agrees` of `MapsOfACurve` is the case of one curve.
    T2  `AgreesH.comp`: the composite of two pairs, three curves.
    T3  `AgreesH.unique_point`, `AgreesH.unique_map`, `AgreesH.eq_zero_of_uDeg`.
    T4  `scalePt`, `uDeg_scalePt`, `scaleMap`, `scaleMap_some`, `agreesH_scale`: the scalings as pairs.
    T5  `redMap`, `redMap_apply`, `redMap_unique`, `agreesH_redMap`: the map of the reduced points that a map of
        two lattices induces is a pair with the reduction of its point.
    T6  `redEnd`, `redEnd_apply`, `degMap_redEnd`: for one lattice the induced map is in `pairRing`, with the
        degree of the map; `redEnd_order_apply`, `degMap_redEnd_quadratic`, `normTrace_redEnd_quadratic`: for a
        multiplication `ω`, the member `m + j·π` at a reduced point, its degree `p` and its trace `t`.

  WHAT IT DOES NOT PROVE.  The comparison of kernels; that the reduced point of `ω` on a model over `𝔽_p` is the
  Frobenius point; anything about `DeuringLiftAt`.  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.ReductionOfLatticeMaps

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open Polynomial IsLocalRing
open scoped PeriodPair

namespace Aperanton.MapsOfTwoCurves

open Aperanton.ReductionOfPoints Aperanton.EvaluationValuation Aperanton.TwistDegree
  Aperanton.TwistComposition Aperanton.ReductionOfComposition Aperanton.ReductionOfValues
  Aperanton.WeierstrassAddition Aperanton.WeierstrassUniformization Aperanton.WeierstrassIsogeny
  Aperanton.MapsOfACurve Aperanton.ReductionOfLatticeMaps

noncomputable section

/-! ### A. Two identities of a scalar and its inverse -/

theorem scale_aux4 {L : Type*} [Field L] {a a' v : L} (hv : v ≠ 0) (ha : a' = v ^ 4 * a) :
    a = a' * v⁻¹ ^ 4 := by
  have h : v ^ 4 * v⁻¹ ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hv, one_pow]
  rw [ha]
  linear_combination -a * h

theorem scale_aux6 {L : Type*} [Field L] {b b' v : L} (hv : v ≠ 0) (hb : b' = v ^ 6 * b) :
    b = b' * v⁻¹ ^ 6 := by
  have h : v ^ 6 * v⁻¹ ^ 6 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hv, one_pow]
  rw [hb]
  linear_combination -b * h

variable {F : Type*} [Field F]

/-! ### A2. T4: the point of a scaling -/

/-- The pair `(v² x f, v³ f²)` is a point of the twist of `(v⁴a, v⁶b)` by the cubic `f` of `(a, b)`. -/
theorem nonsingular_scalePt {a b a' b' : F} (h2 : (2 : F) ≠ 0)
    (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) (v : F) (ha : a' = v ^ 4 * a) (hb : b' = v ^ 6 * b) :
    (twist a' b' (X ^ 3 + C a * X + C b)).Nonsingular
      (emb (C (v ^ 2) * (X * (X ^ 3 + C a * X + C b))))
      (emb (C (v ^ 3) * (X ^ 3 + C a * X + C b) ^ 2)) := by
  have hΔ : (twist a' b' (X ^ 3 + C a * X + C b)).Δ ≠ 0 :=
    compDiscF1 h2 hd' (monic_cubic_poly a b).ne_zero
  refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_
  show (short (emb (C a') * emb (X ^ 3 + C a * X + C b) ^ 2)
    (emb (C b') * emb (X ^ 3 + C a * X + C b) ^ 3)).Equation _ _
  rw [equation_short]
  subst ha hb
  have hpoly : (C (v ^ 3) * (X ^ 3 + C a * X + C b : F[X]) ^ 2) ^ 2 =
      (C (v ^ 2) * (X * (X ^ 3 + C a * X + C b))) ^ 3 +
        C (v ^ 4 * a) * (X ^ 3 + C a * X + C b) ^ 2 * (C (v ^ 2) * (X * (X ^ 3 + C a * X + C b))) +
          C (v ^ 6 * b) * (X ^ 3 + C a * X + C b) ^ 3 := by
    simp only [map_mul, map_pow]
    ring
  have hm := congrArg (emb (K := F)) hpoly
  simp only [map_pow, map_add, map_mul] at hm ⊢
  exact hm

/-- **T4, the point of a scaling:** `(v² x f, v³ f²)`. -/
def scalePt {a b a' b' : F} (h2 : (2 : F) ≠ 0) (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) (v : F)
    (ha : a' = v ^ 4 * a) (hb : b' = v ^ 6 * b) : (twist a' b' (X ^ 3 + C a * X + C b)).Point :=
  WeierstrassCurve.Affine.Point.some _ _ (nonsingular_scalePt h2 hd' v ha hb)

/-- **T4.** The point of a scaling has degree one. -/
theorem uDeg_scalePt {a b a' b' : F} (h2 : (2 : F) ≠ 0) (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0)
    (v : F) (hv : v ≠ 0) (ha : a' = v ^ 4 * a) (hb : b' = v ^ 6 * b) :
    uDeg a' b' (X ^ 3 + C a * X + C b) (scalePt h2 hd' v ha hb) = 1 := by
  have hf : emb (X ^ 3 + C a * X + C b : F[X]) ≠ 0 :=
    (map_ne_zero_iff _ emb_injective).mpr (monic_cubic_poly a b).ne_zero
  have e : emb (C (v ^ 2) * (X * (X ^ 3 + C a * X + C b))) / emb (X ^ 3 + C a * X + C b : F[X]) =
      algebraMap F[X] (RatFunc F) (C (v ^ 2) * X) := by
    rw [← mul_assoc, map_mul, mul_div_cancel_right₀ _ hf]
    rfl
  have h1 : uDeg a' b' (X ^ 3 + C a * X + C b) (scalePt h2 hd' v ha hb) =
      max (emb (C (v ^ 2) * (X * (X ^ 3 + C a * X + C b))) /
          emb (X ^ 3 + C a * X + C b : F[X])).num.natDegree
        (emb (C (v ^ 2) * (X * (X ^ 3 + C a * X + C b))) /
          emb (X ^ 3 + C a * X + C b : F[X])).denom.natDegree := rfl
  rw [h1, e, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_C_mul_X _ (pow_ne_zero 2 hv), natDegree_one]
  exact max_eq_left (Nat.zero_le 1)

variable [DecidableEq F]

/-- An additive map of the points of one curve to another that vanishes at the generic points is zero. -/
theorem eq_zero_of_generic₂ [IsAlgClosed F] {a₁ b₁ a₂ b₂ : F} (h2 : (2 : F) ≠ 0)
    (hd₁ : 4 * a₁ ^ 3 + 27 * b₁ ^ 2 ≠ 0) (S : Finset F)
    (e : (short a₁ b₁).Point →+ (short a₂ b₂).Point)
    (h : ∀ P, IsGeneric a₁ b₁ S P → e P = 0) : e = 0 := by
  ext P
  obtain ⟨Q, hQ, hL⟩ := MapsOfACurve.exists_generic h2 hd₁ S {P}
  have h1 := (hL P (Finset.mem_singleton_self P)).1
  have h3 : e P = e (P - Q) + e Q := by rw [← map_add, sub_add_cancel]
  rw [h3, h _ h1, h _ hQ, add_zero]
  rfl

/-- **T4, the map of a scaling:** `(x, y) ↦ (x v², y v³)`, a homomorphism of groups. -/
def scaleMap {a b a' b' : F} (h2 : (2 : F) ≠ 0) (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) (v : F)
    (hv : v ≠ 0) (ha : a' = v ^ 4 * a) (hb : b' = v ^ 6 * b) :
    (short a b).Point →+ (short a' b').Point :=
  scaleHom (u := v⁻¹) (v := v) (short_Δ_ne_zero h2 hd') (scale_aux4 hv ha) (scale_aux6 hv hb)
    (inv_mul_cancel₀ hv)

theorem scaleMap_some {a b a' b' : F} (h2 : (2 : F) ≠ 0) (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0)
    (v : F) (hv : v ≠ 0) (ha : a' = v ^ 4 * a) (hb : b' = v ^ 6 * b) {x y : F}
    (h : (short a b).Nonsingular x y) :
    ∃ h', scaleMap h2 hd' v hv ha hb (WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some (x * v ^ 2) (y * v ^ 3) h' :=
  ⟨_, scaleHom_some (short_Δ_ne_zero h2 hd') (scale_aux4 hv ha) (scale_aux6 hv hb)
    (inv_mul_cancel₀ hv) h⟩

variable [DecidableEq (RatFunc F)]

/-! ### B. T1: pairs between two curves -/

/-- **T1, pairs between two curves.** A point `φ` of the twist of `(a₂, b₂)` by the cubic of `(a₁, b₁)` and an
additive map `e` of the points of the first curve to the second agree when `e (x₀, y₀)` is the value of `φ` at
`(x₀, y₀)` for every point with `y₀ ≠ 0` and `x₀` outside a finite set. -/
abbrev AgreesH {a₁ b₁ a₂ b₂ : F} (h2 : (2 : F) ≠ 0) (hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0)
    (φ : (twist a₂ b₂ (X ^ 3 + C a₁ * X + C b₁)).Point)
    (e : (short a₁ b₁).Point →+ (short a₂ b₂).Point) : Prop :=
  ∃ S : Finset F, ∀ (x₀ y₀ : F) (h : (short a₁ b₁).Nonsingular x₀ y₀)
    (hy : y₀ ^ 2 = (X ^ 3 + C a₁ * X + C b₁ : F[X]).eval x₀) (hy0 : y₀ ≠ 0), x₀ ∉ S →
    e (WeierstrassCurve.Affine.Point.some x₀ y₀ h) =
      valTw h2 hd₂ (X ^ 3 + C a₁ * X + C b₁) hy hy0 φ

/-- `Agrees` of `MapsOfACurve` is `AgreesH` at one curve. -/
theorem agrees_iff_agreesH {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (φ : (twist a b (X ^ 3 + C a * X + C b)).Point) (e : AddMonoid.End (short a b).Point) :
    Agrees h2 hd φ e ↔ AgreesH h2 hd φ e := Iff.rfl

theorem agreesH_zero {a₁ b₁ a₂ b₂ : F} (h2 : (2 : F) ≠ 0) (hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0) :
    AgreesH (a₁ := a₁) (b₁ := b₁) h2 hd₂ 0 0 := by
  refine ⟨∅, fun x₀ y₀ h hy hy0 _ => ?_⟩
  rw [map_zero]
  rfl

theorem AgreesH.add {a₁ b₁ a₂ b₂ : F} {h2 : (2 : F) ≠ 0} {hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0}
    {φ φ' : (twist a₂ b₂ (X ^ 3 + C a₁ * X + C b₁)).Point}
    {e e' : (short a₁ b₁).Point →+ (short a₂ b₂).Point} (h : AgreesH h2 hd₂ φ e)
    (h' : AgreesH h2 hd₂ φ' e') : AgreesH h2 hd₂ (φ + φ') (e + e') := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  refine ⟨S ∪ S', fun x₀ y₀ hp hy hy0 hx => ?_⟩
  show e (WeierstrassCurve.Affine.Point.some x₀ y₀ hp) +
    e' (WeierstrassCurve.Affine.Point.some x₀ y₀ hp) = _
  rw [map_add, hS x₀ y₀ hp hy hy0 (fun h => hx (Finset.mem_union_left _ h)),
    hS' x₀ y₀ hp hy hy0 (fun h => hx (Finset.mem_union_right _ h))]

theorem AgreesH.neg {a₁ b₁ a₂ b₂ : F} {h2 : (2 : F) ≠ 0} {hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0}
    {φ : (twist a₂ b₂ (X ^ 3 + C a₁ * X + C b₁)).Point}
    {e : (short a₁ b₁).Point →+ (short a₂ b₂).Point} (h : AgreesH h2 hd₂ φ e) :
    AgreesH h2 hd₂ (-φ) (-e) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun x₀ y₀ hp hy hy0 hx => ?_⟩
  show -(e (WeierstrassCurve.Affine.Point.some x₀ y₀ hp)) = _
  rw [map_neg, hS x₀ y₀ hp hy hy0 hx]

/-! ### C. T2: composites -/

/-- **T2, composites.** The composite of two pairs is a pair, with the composite of the two points. -/
theorem AgreesH.comp {a₁ b₁ a₂ b₂ a₃ b₃ : F} {h2 : (2 : F) ≠ 0}
    {hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0} {hd₃ : 4 * a₃ ^ 3 + 27 * b₃ ^ 2 ≠ 0}
    {φ : (twist a₂ b₂ (X ^ 3 + C a₁ * X + C b₁)).Point}
    {ψ : (twist a₃ b₃ (X ^ 3 + C a₂ * X + C b₂)).Point}
    {e : (short a₁ b₁).Point →+ (short a₂ b₂).Point}
    {e' : (short a₂ b₂).Point →+ (short a₃ b₃).Point} (h : AgreesH h2 hd₂ φ e)
    (h' : AgreesH h2 hd₃ ψ e') (hφ : 0 < uDeg a₂ b₂ (X ^ 3 + C a₁ * X + C b₁) φ) :
    AgreesH h2 hd₃ (compRight h2 hd₃ (monic_cubic_poly a₁ b₁).ne_zero hφ ψ) (e'.comp e) := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  obtain ⟨S'', hS''⟩ := exists_finset_value_notMem h2 hd₂ (X ^ 3 + C a₁ * X + C b₁) hφ
    (S' ∪ (X ^ 3 + C a₂ * X + C b₂ : F[X]).roots.toFinset)
  refine ⟨S ∪ S'', fun x₀ y₀ hp hy hy0 hx => ?_⟩
  obtain ⟨x₁, y₁, hp₁, hv, hx₁⟩ := hS'' x₀ y₀ hy hy0 (fun h => hx (Finset.mem_union_right _ h))
  have hy₁ := sq_eq_eval hp₁
  have hy1 : y₁ ≠ 0 := by
    intro h0
    apply hx₁
    apply Finset.mem_union_right
    rw [Multiset.mem_toFinset, mem_roots (monic_cubic_poly a₂ b₂).ne_zero]
    show (X ^ 3 + C a₂ * X + C b₂ : F[X]).eval x₁ = 0
    rw [← hy₁, h0]
    exact zero_pow two_ne_zero
  show e' (e (WeierstrassCurve.Affine.Point.some x₀ y₀ hp)) = _
  rw [hS x₀ y₀ hp hy hy0 (fun h => hx (Finset.mem_union_left _ h)), hv,
    hS' x₁ y₁ hp₁ hy₁ hy1 (fun h => hx₁ (Finset.mem_union_left _ h))]
  exact (valTw_compRight h2 hd₂ hd₃ (monic_cubic_poly a₁ b₁).ne_zero hφ ψ hy hy0 hp₁ hv hy₁
    hy1).symm

/-! ### D. T3: each determines the other -/

/-- **T3.** An additive map that agrees with a point is determined by it. -/
theorem AgreesH.unique_map [IsAlgClosed F] {a₁ b₁ a₂ b₂ : F} {h2 : (2 : F) ≠ 0}
    {hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0} (hd₁ : 4 * a₁ ^ 3 + 27 * b₁ ^ 2 ≠ 0)
    {φ : (twist a₂ b₂ (X ^ 3 + C a₁ * X + C b₁)).Point}
    {e e' : (short a₁ b₁).Point →+ (short a₂ b₂).Point} (h : AgreesH h2 hd₂ φ e)
    (h' : AgreesH h2 hd₂ φ e') : e = e' := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  have h0 : e - e' = 0 := by
    refine eq_zero_of_generic₂ h2 hd₁ (S ∪ S') _ ?_
    rintro P ⟨x, y, hp, rfl, hy0, hx⟩
    show e (WeierstrassCurve.Affine.Point.some x y hp) -
      e' (WeierstrassCurve.Affine.Point.some x y hp) = 0
    rw [hS x y hp (sq_eq_eval hp) hy0 (fun h => hx (Finset.mem_union_left _ h)),
      hS' x y hp (sq_eq_eval hp) hy0 (fun h => hx (Finset.mem_union_right _ h)), sub_self]
  exact sub_eq_zero.mp h0

/-- **T3.** A point that agrees with an additive map is determined by it. -/
theorem AgreesH.unique_point [IsAlgClosed F] {a₁ b₁ a₂ b₂ : F} {h2 : (2 : F) ≠ 0}
    {hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0} (hd₁ : 4 * a₁ ^ 3 + 27 * b₁ ^ 2 ≠ 0)
    {φ φ' : (twist a₂ b₂ (X ^ 3 + C a₁ * X + C b₁)).Point}
    {e : (short a₁ b₁).Point →+ (short a₂ b₂).Point} (h : AgreesH h2 hd₂ φ e)
    (h' : AgreesH h2 hd₂ φ' e) : φ = φ' := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  by_contra hne
  rcases eq_zero_or_some (φ - φ') with h0 | ⟨U, V, hns, hUV⟩
  · exact hne (sub_eq_zero.mp h0)
  · obtain ⟨Q, hQ, -⟩ := MapsOfACurve.exists_generic h2 hd₁ (S ∪ S' ∪ U.denom.roots.toFinset) ∅
    obtain ⟨x, y, hp, rfl, hy0, hx⟩ := hQ
    have hxS : x ∉ S := fun h => hx (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hxS' : x ∉ S' := fun h => hx (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hden : U.denom.eval x ≠ 0 := fun h0 =>
      hx (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((mem_roots (RatFunc.denom_ne_zero U)).mpr h0)))
    have hval : valTw h2 hd₂ (X ^ 3 + C a₁ * X + C b₁) (sq_eq_eval hp) hy0 (φ - φ') = 0 := by
      rw [map_sub, ← hS x y hp (sq_eq_eval hp) hy0 hxS, ← hS' x y hp (sq_eq_eval hp) hy0 hxS',
        sub_self]
    rw [hUV] at hval
    exact valTw_ne_zero_of_mem h2 hd₂ _ (sq_eq_eval hp) hy0 hns (regular_of_denom hden) hval

/-- **T3.** A pair whose point has degree zero is the pair of zeros. -/
theorem AgreesH.eq_zero_of_uDeg [IsAlgClosed F] {a₁ b₁ a₂ b₂ : F} {h2 : (2 : F) ≠ 0}
    {hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0} (hd₁ : 4 * a₁ ^ 3 + 27 * b₁ ^ 2 ≠ 0)
    {φ : (twist a₂ b₂ (X ^ 3 + C a₁ * X + C b₁)).Point}
    {e : (short a₁ b₁).Point →+ (short a₂ b₂).Point} (h : AgreesH h2 hd₂ φ e)
    (h0 : uDeg a₂ b₂ (X ^ 3 + C a₁ * X + C b₁) φ = 0) : φ = 0 ∧ e = 0 := by
  obtain ⟨S, hS⟩ := h
  rcases eq_zero_or_some φ with rfl | ⟨U, V, hns, rfl⟩
  · refine ⟨rfl, eq_zero_of_generic₂ h2 hd₁ S e ?_⟩
    rintro P ⟨x, y, hp, rfl, hy0, hx⟩
    rw [hS x y hp (sq_eq_eval hp) hy0 hx, map_zero]
  · exfalso
    obtain ⟨c, hU, hV⟩ := eq_of_uDeg_eq_zero (natDegree_cub a₁ b₁) hns h0
    subst hU hV
    have key : ∀ P, IsGeneric a₁ b₁ S P →
        ∃ h', e P = WeierstrassCurve.Affine.Point.some c 0 h' := by
      rintro P ⟨x, y, hp, rfl, hy0, hx⟩
      obtain ⟨h', e'⟩ := valTw_const h2 hd₂ (X ^ 3 + C a₁ * X + C b₁) hns (sq_eq_eval hp) hy0
      exact ⟨h', (hS x y hp (sq_eq_eval hp) hy0 hx).trans e'⟩
    obtain ⟨Q₁, hQ₁, -⟩ := MapsOfACurve.exists_generic h2 hd₁ S ∅
    obtain ⟨Q, hQ, hL⟩ := MapsOfACurve.exists_generic h2 hd₁ S {Q₁}
    obtain ⟨k1, e1⟩ := key _ hQ₁
    obtain ⟨k2, e2⟩ := key _ hQ
    obtain ⟨k3, e3⟩ := key _ (hL Q₁ (Finset.mem_singleton_self _)).1
    have hsum : e Q₁ = e (Q₁ - Q) + e Q := by rw [← map_add, sub_add_cancel]
    have hzero : WeierstrassCurve.Affine.Point.some c 0 k3 +
        WeierstrassCurve.Affine.Point.some c 0 k2 = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [negY_short, neg_zero])
    rw [e1, e3, e2, hzero] at hsum
    exact WeierstrassCurve.Affine.Point.some_ne_zero k1 hsum

/-! ### E. T4: the scaling is a pair -/

/-- **T4.** The point of a scaling agrees with the map of the scaling, at every point with ordinate not zero. -/
theorem agreesH_scale {a b a' b' : F} (h2 : (2 : F) ≠ 0) (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0)
    (v : F) (hv : v ≠ 0) (ha : a' = v ^ 4 * a) (hb : b' = v ^ 6 * b) :
    AgreesH h2 hd' (scalePt h2 hd' v ha hb) (scaleMap h2 hd' v hv ha hb) := by
  refine ⟨∅, fun x₀ y₀ h hy hy0 _ => ?_⟩
  obtain ⟨h', e⟩ := valTw_some h2 hd' (X ^ 3 + C a * X + C b) hy hy0
    (nonsingular_scalePt h2 hd' v ha hb)
    (polyE x₀ (C (v ^ 2) * (X * (X ^ 3 + C a * X + C b))))
    (polyE x₀ (C (v ^ 3) * (X ^ 3 + C a * X + C b) ^ 2)) rfl rfl
  obtain ⟨h'', es⟩ := scaleMap_some h2 hd' v hv ha hb h
  have e0 : y₀ * y₀⁻¹ = 1 := mul_inv_cancel₀ hy0
  rw [es]
  show _ = valTw h2 hd' (X ^ 3 + C a * X + C b) hy hy0
    (WeierstrassCurve.Affine.Point.some _ _ (nonsingular_scalePt h2 hd' v ha hb))
  rw [e]
  refine point_some_congr h'' h' ?_ ?_
  · rw [evalG_polyE, eval_mul, eval_C, eval_mul, eval_X, ← hy]
    linear_combination (-(v ^ 2 * x₀) * (y₀ * y₀⁻¹ + 1)) * e0
  · rw [evalG_polyE, eval_mul, eval_C, eval_pow, ← hy]
    linear_combination (-(v ^ 3 * y₀) * ((y₀ * y₀⁻¹) ^ 2 + y₀ * y₀⁻¹ + 1)) * e0

/-! ### F. T5: the map of the reduced points -/

section Reduction

variable (A : ValuationSubring ℂ) [IsAlgClosed (ResidueField A)] {a₁ b₁ a₂ b₂ : A}

open Classical in
/-- There is an additive map of the reduced points that sends the reduction of the point of `z` to the reduction
of the point of `λz`. -/
theorem exists_redMap (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam : ℂ} {n : ℕ} (H : IsMap L₁ L₂ lam n) :
    ∃ e : (short (residue A a₁) (residue A b₁)).Point →+
        (short (residue A a₂) (residue A b₂)).Point,
      ∀ z : ℂ, e (redSp A hg₁ ha₁ hb₁ (ptL L₁ z)) = redSp A hg₂ ha₂ hb₂ (ptL L₂ (lam * z)) := by
  have hsurj : Function.Surjective ((redSp A hg₁ ha₁ hb₁).comp (ptHom L₁)) :=
    (redSp_surjective A hg₁ ha₁ hb₁).comp (ptL_surjective L₁)
  have hker : ((redSp A hg₁ ha₁ hb₁).comp (ptHom L₁)).ker ≤
      ((redSp A hg₂ ha₂ hb₂).comp ((ptHom L₂).comp (AddMonoidHom.mulLeft lam))).ker := by
    intro z hz
    rw [AddMonoidHom.mem_ker] at hz ⊢
    exact redSp_ptL_mul_eq_zero A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H hz
  refine ⟨((redSp A hg₁ ha₁ hb₁).comp (ptHom L₁)).liftOfRightInverse (Function.surjInv hsurj)
    (Function.rightInverse_surjInv hsurj)
    ⟨(redSp A hg₂ ha₂ hb₂).comp ((ptHom L₂).comp (AddMonoidHom.mulLeft lam)), hker⟩, fun z => ?_⟩
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hsurj)
    ⟨(redSp A hg₂ ha₂ hb₂).comp ((ptHom L₂).comp (AddMonoidHom.mulLeft lam)), hker⟩ z

open Classical in
/-- **T5, the map of the reduced points** that a map of two lattices induces. -/
def redMap (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam : ℂ} {n : ℕ} (H : IsMap L₁ L₂ lam n) :
    (short (residue A a₁) (residue A b₁)).Point →+ (short (residue A a₂) (residue A b₂)).Point :=
  Classical.choose (exists_redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H)

open Classical in
/-- **T5.** `redMap H` sends the reduction of the point of `z` to the reduction of the point of `λz`. -/
theorem redMap_apply (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam : ℂ} {n : ℕ} (H : IsMap L₁ L₂ lam n) (z : ℂ) :
    redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H (redSp A hg₁ ha₁ hb₁ (ptL L₁ z)) =
      redSp A hg₂ ha₂ hb₂ (ptL L₂ (lam * z)) :=
  Classical.choose_spec (exists_redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H) z

open Classical in
/-- **T5.** An additive map with the property of `redMap H` is `redMap H`. -/
theorem redMap_unique (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam : ℂ} {n : ℕ} (H : IsMap L₁ L₂ lam n)
    (e : (short (residue A a₁) (residue A b₁)).Point →+
      (short (residue A a₂) (residue A b₂)).Point)
    (he : ∀ z : ℂ, e (redSp A hg₁ ha₁ hb₁ (ptL L₁ z)) = redSp A hg₂ ha₂ hb₂ (ptL L₂ (lam * z))) :
    e = redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H := by
  ext Q
  obtain ⟨P, rfl⟩ := redSp_surjective A hg₁ ha₁ hb₁ Q
  obtain ⟨z, rfl⟩ := ptL_surjective L₁ P
  rw [he, redMap_apply]

open Classical in
/-- **T5.** The map of the reduced points is a pair with the reduction of the point of the map, at every point
with ordinate not zero. -/
theorem agreesH_redMap (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam : ℂ} {n : ℕ} (H : IsMap L₁ L₂ lam n) :
    AgreesH (hg₂.two_ne_zero (residue A)) (hg₂.disc_ne_zero (residue A))
      (redTw A hg₂ (cubicA A a₁ b₁) (monic_cubicA A a₁ b₁) ha₂ hb₂
        (cubicA_map_subtype_sp A ha₁ hb₁) (cubicA_map_residue A a₁ b₁) H.pointT)
      (redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H) := by
  refine ⟨∅, fun x₀ y₀ h hy hy0 _ => ?_⟩
  obtain ⟨P, hP⟩ := redSp_surjective A hg₁ ha₁ hb₁ (WeierstrassCurve.Affine.Point.some x₀ y₀ h)
  obtain ⟨z, rfl⟩ := ptL_surjective L₁ P
  have h1 : redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H (WeierstrassCurve.Affine.Point.some x₀ y₀ h) =
      redSp A hg₂ ha₂ hb₂ (ptL L₂ (lam * z)) := by
    rw [← hP]
    exact redMap_apply A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H z
  exact h1.trans (redSp_ptL_mul A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H h hP hy0)

/-! ### G. T6: one lattice -/

variable {a b : A}

open Classical in
/-- **T6.** For one lattice with one good model, the map of the reduced points is in the ring of
`MapsOfACurve`. -/
def redEnd (hg : Good A a b) (L : PeriodPair) (ha : (a : ℂ) = aL L) (hb : (b : ℂ) = bL L)
    {lam : ℂ} {n : ℕ} (H : IsMap L L lam n) :
    pairRing (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)) :=
  ⟨redMap A hg hg L L ha hb ha hb H,
    (mem_pairRing (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A))).mpr
      ⟨_, agreesH_redMap A hg hg L L ha hb ha hb H⟩⟩

open Classical in
/-- **T6.** The member of the ring at the reduction of the point of `z`. -/
theorem redEnd_apply (hg : Good A a b) (L : PeriodPair) (ha : (a : ℂ) = aL L)
    (hb : (b : ℂ) = bL L) {lam : ℂ} {n : ℕ} (H : IsMap L L lam n) (z : ℂ) :
    (redEnd A hg L ha hb H : AddMonoid.End (short (residue A a) (residue A b)).Point)
        (redSp A hg ha hb (ptL L z)) = redSp A hg ha hb (ptL L (lam * z)) :=
  redMap_apply A hg hg L L ha hb ha hb H z

open Classical in
/-- **T6.** The degree of the member of the ring is the degree of the map. -/
theorem degMap_redEnd (hg : Good A a b) (L : PeriodPair) (ha : (a : ℂ) = aL L)
    (hb : (b : ℂ) = bL L) {lam : ℂ} {n : ℕ} (H : IsMap L L lam n) :
    degMap (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)) (redEnd A hg L ha hb H) =
      (uDeg (aL L) (bL L) (cubicL L) H.pointT : ℤ) := by
  rw [degMap_eq (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)) (redEnd A hg L ha hb H)
    (agreesH_redMap A hg hg L L ha hb ha hb H), uDeg_redTw_pointT A hg hg L L ha hb ha hb H]

open Classical in
/-- **T6, at a multiplication.** For `ω` with `ωΛ ⊂ Λ`, `ω² − tω + p = 0`, `π` the member of the ring of `ω`:
for all integers `m`, `j` the member `m + j·π` sends the reduction of the point of `z` to the reduction of the
point of `(m + jω)z`. -/
theorem redEnd_order_apply (hg : Good A a b) (L : PeriodPair) (ha : (a : ℂ) = aL L)
    (hb : (b : ℂ) = bL L) {ω : ℂ} (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) {t : ℤ} {p : ℕ}
    (hp : 0 < p) (hq : ω ^ 2 - t * ω + p = 0) (m j : ℤ) (z : ℂ) :
    (((m : pairRing (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A))) +
        (j : pairRing (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A))) *
          redEnd A hg L ha hb (isMap_of_quadratic L hω hp hq) :
        pairRing (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A))) :
      AddMonoid.End (short (residue A a) (residue A b)).Point) (redSp A hg ha hb (ptL L z)) =
      redSp A hg ha hb (ptL L (((m : ℂ) + j * ω) * z)) := by
  have h1 : ptL L (((m : ℂ) + j * ω) * z) = m • ptL L z + j • ptL L (ω * z) := by
    have e : ((m : ℂ) + j * ω) * z = m • z + j • (ω * z) := by
      simp only [zsmul_eq_mul]
      ring
    rw [e]
    exact (map_add (ptHom L) _ _).trans (by rw [map_zsmul, map_zsmul]; rfl)
  rw [h1, map_add, map_zsmul, map_zsmul, Subring.coe_add, Subring.coe_mul, Subring.coe_intCast,
    Subring.coe_intCast]
  show (m : AddMonoid.End (short (residue A a) (residue A b)).Point) (redSp A hg ha hb (ptL L z)) +
    (j : AddMonoid.End (short (residue A a) (residue A b)).Point)
      ((redEnd A hg L ha hb (isMap_of_quadratic L hω hp hq) :
        AddMonoid.End (short (residue A a) (residue A b)).Point) (redSp A hg ha hb (ptL L z))) = _
  rw [AddMonoid.End.intCast_apply, AddMonoid.End.intCast_apply, redEnd_apply]

open Classical in
/-- **T6.** The member of the ring of `ω` has degree `p`. -/
theorem degMap_redEnd_quadratic (hg : Good A a b) (L : PeriodPair) (ha : (a : ℂ) = aL L)
    (hb : (b : ℂ) = bL L) {ω : ℂ} (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) {t : ℤ} {p : ℕ}
    (hp : 0 < p) (hlt : t ^ 2 < 4 * (p : ℤ)) (hq : ω ^ 2 - t * ω + p = 0) :
    degMap (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A))
      (redEnd A hg L ha hb (isMap_of_quadratic L hω hp hq)) = p := by
  rw [degMap_redEnd, uDeg_pointT_of_quadratic L hω hp hlt hq]

open Classical in
/-- **T6.** The member of the ring of `ω` has trace `t`. -/
theorem normTrace_redEnd_quadratic (hg : Good A a b) (L : PeriodPair) (ha : (a : ℂ) = aL L)
    (hb : (b : ℂ) = bL L) {ω : ℂ} (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) {t : ℤ} {p : ℕ}
    (hp : 0 < p) (hlt : t ^ 2 < 4 * (p : ℤ)) (hq : ω ^ 2 - t * ω + p = 0) :
    normTrace (degMap (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)))
      (redEnd A hg L ha hb (isMap_of_quadratic L hω hp hq)) = t := by
  -- the point of `π + 1` is the reduction of `ι + π`
  have hag : Agrees (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) ha hb (cubicA_map_subtype_sp A ha hb)
        (cubicA_map_residue A a b)
        ((1 : ℤ) • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb) +
          (1 : ℤ) • (isMap_of_quadratic L hω hp hq).pointC))
      ((redEnd A hg L ha hb (isMap_of_quadratic L hω hp hq) + 1 :
        pairRing (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A))) :
        AddMonoid.End (short (residue A a) (residue A b)).Point) := by
    have h1 := (agreesH_redMap A hg hg L L ha hb ha hb (isMap_of_quadratic L hω hp hq)).add
      (agrees_one (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)))
    rw [one_zsmul, one_zsmul, map_add, redTw_idTw A hg ha hb, add_comm]
    exact h1
  have hN : degMap (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A))
      (redEnd A hg L ha hb (isMap_of_quadratic L hω hp hq) + 1) = 1 + t + p := by
    rw [degMap_eq _ _ _ hag]
    have h := uDeg_redTw_order A hg L ha hb hω hp hlt hq 1 1
    rw [h]
    ring
  unfold normTrace
  rw [hN, degMap_redEnd_quadratic A hg L ha hb hω hp hlt hq]
  ring

end Reduction

end

end Aperanton.MapsOfTwoCurves
