/-
  Aperanton/MapsOfACurve.lean

  THE RING OF THE MAPS OF A CURVE OVER A FIELD, BY PAIRS THAT AGREE OUTSIDE A FINITE SET.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 53, items M0 to M7, staked at 9f7164d3f5 before this file existed.  Seat bb5b99c7, 2026-11-17.

  `F` a field with `2 ≠ 0`, `(a, b)` with `4a³ + 27b² ≠ 0`, `f = x³ + a x + b`, `G` the group of the points of
  `y² = f(x)` over `F`, `Tw` the group of the points of the twist of `(a, b)` by `f` over `F(x)`.

  WHAT THIS FILE PROVES.
    M0  `Agrees φ e`: a point `φ` of `Tw` and an additive map `e` of `G` agree when `e (x₀, y₀)` is the value of
        `φ` at `(x₀, y₀)` for every point with `y₀ ≠ 0` and `x₀` outside a finite set.
    M1  `valTw_compRight`: the value of a composite is the value of the second at the value of the first (three curves).
    M2  `exists_finset_value_notMem`: a point of positive degree takes its values in a finite set of abscissae only
        on a finite set of abscissae.
    M3  `Agrees.eq_zero_of_uDeg`: a pair whose point has degree zero is the pair of zeros.
    M4  `Agrees.unique_point`, `Agrees.unique_map`: each member of a pair determines the other.
    M5  `pairRing`: the additive maps of `G` that agree with some point, a subring of the endomorphisms of `G`.
    M6  `degMap` with `degMap_one`, `degMap_par`, `degMap_mul`, `degMap_eq_zero`.
    M7  `rank_centralizer`, `rank_centralizer_points`: the instance of `TwistComposition.comm_disc_smul_eq` in
        `pairRing`, and the same equality between the points of the twist.
  M1 and M2 over every field; M3 to M7 over an algebraically closed one.

  WHAT IT DOES NOT PROVE.  That any map other than the integers is in the ring; the degree of the reduction of a
  map of two lattices; anything about `DeuringLiftAt`.  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.ReductionOfValues
public import Aperanton.WeierstrassIsogenyComposition

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open Polynomial

namespace Aperanton.MapsOfACurve

open Aperanton.ReductionOfPoints Aperanton.TwistDegree Aperanton.TwistComposition
  Aperanton.ReductionOfComposition Aperanton.ReductionOfValues Aperanton.EvaluationValuation

noncomputable section

variable {F : Type*} [Field F]

/-! ### A. Fractions, polynomials, points: what needs no decision of equality -/

/-- `A w⁻² w² A⁻¹ = 1`. -/
theorem mul_inv_sq_cancel {L : Type*} [Field L] {A w : L} (hA : A ≠ 0) (hw : w ≠ 0) :
    A * w⁻¹ ^ 2 * w ^ 2 * A⁻¹ = 1 := by
  rw [inv_pow, mul_assoc A, inv_mul_cancel₀ (pow_ne_zero 2 hw), mul_one, mul_inv_cancel₀ hA]

/-- `n - (n y² / d) y⁻² d = 0`. -/
theorem sub_div_mul_inv_sq {L : Type*} [Field L] {n d y : L} (hd : d ≠ 0) (hy : y ≠ 0) :
    n - n * y ^ 2 / d * y⁻¹ ^ 2 * d = 0 := by
  have e0 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have e1 : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  rw [div_eq_mul_inv]
  linear_combination (-n * (d * d⁻¹) * (y * y⁻¹ + 1)) * e0 - n * e1

/-- A fraction that is not regular at `x₁` has an inverse that is, with the value zero. -/
theorem inv_value_zero {x₁ : F} {R : RatFunc F} (hR : R ∉ evalSubring x₁) :
    ∃ s : evalSubring x₁, (s : RatFunc F) = R⁻¹ ∧ evalG x₁ s = 0 := by
  have hinv : R⁻¹ ∈ evalSubring x₁ := ((evalSubring x₁).mem_or_inv_mem R).resolve_left hR
  refine ⟨⟨R⁻¹, hinv⟩, rfl, ?_⟩
  by_contra h0
  obtain ⟨t, ht⟩ := (isUnit_of_evalG_ne_zero x₁ _ h0).exists_right_inv
  have ht' : R⁻¹ * (t : RatFunc F) = 1 := congrArg Subtype.val ht
  have e : (t : RatFunc F) = R := (eq_inv_of_mul_eq_one_right ht').trans (inv_inv R)
  exact hR (by rw [← e]; exact t.2)

/-- A fraction whose reduced denominator does not vanish at `x₀` is regular at `x₀`. -/
theorem regular_of_denom {x₀ : F} {R : RatFunc F} (hden : R.denom.eval x₀ ≠ 0) :
    R ∈ evalSubring x₀ := by
  have h : emb R.num / emb R.denom = R := RatFunc.num_div_denom R
  rw [div_eq_iff (emb_ne_zero x₀ hden)] at h
  exact (mem_evalSubring x₀).mpr ⟨R.num, R.denom, hden, h.symm⟩

/-- A fraction in lowest terms of positive degree is not a constant. -/
theorem sub_C_mul_ne_zero {N D : F[X]} (hcop : IsCoprime N D)
    (hdeg : 0 < max N.natDegree D.natDegree) (c : F) : N - C c * D ≠ 0 := by
  intro h0
  have hN : N = C c * D := sub_eq_zero.mp h0
  have hDu : IsUnit D := by
    rw [hN] at hcop
    exact hcop.isUnit_of_dvd' (Dvd.intro_left _ rfl) dvd_rfl
  have hD0 : D.natDegree = 0 := natDegree_eq_zero_of_isUnit hDu
  have hN0 : N.natDegree = 0 := by
    rw [hN]
    exact Nat.eq_zero_of_le_zero ((natDegree_C_mul_le c D).trans hD0.le)
  rw [hN0, hD0] at hdeg
  simp at hdeg

/-- The cubic has degree three. -/
theorem natDegree_cub (a b : F) : (X ^ 3 + C a * X + C b : F[X]).natDegree = 3 := by
  have h1 : (C a * X + C b : F[X]).natDegree < (X ^ 3 : F[X]).natDegree := by
    rw [natDegree_X_pow]
    have h : (C a * X + C b : F[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le a X).trans natDegree_X_le)
        (by rw [natDegree_C]; exact Nat.zero_le 1))
    omega
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

/-- A point of a curve is zero or has coordinates. -/
theorem eq_zero_or_some {L : Type*} [Field L] {W : WeierstrassCurve.Affine L} (P : W.Point) :
    P = 0 ∨ ∃ x y h, P = WeierstrassCurve.Affine.Point.some x y h := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h => exact Or.inr ⟨x, y, h, rfl⟩

/-- A point of a curve, with its coordinates renamed. -/
theorem nonsingular_congr {L : Type*} [Field L] {W : WeierstrassCurve.Affine L} {x y x' y' : L}
    (h : W.Nonsingular x y) (hx : x = x') (hy : y = y') : W.Nonsingular x' y' := by
  subst hx hy
  exact h

/-- The discriminant of `TwistDegree` is not zero. -/
theorem asDisc_ne {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    asDisc a b ≠ 0 := by
  unfold asDisc
  have h16 : (-16 : F) = -(2 ^ 4) := by norm_num
  rw [h16]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h2)) hd

/-- **A point of the twist of degree zero** by a polynomial of degree three is a constant point of order two:
`(c f, 0)`.  (`f³` is not a square in `F(x)`.) -/
theorem eq_of_uDeg_eq_zero {a b : F} {f : F[X]} (hf3 : f.natDegree = 3) {U V : RatFunc F}
    (h : (twist a b f).Nonsingular U V)
    (h0 : uDeg a b f (WeierstrassCurve.Affine.Point.some U V h) = 0) :
    ∃ c : F, U = emb (C c * f) ∧ V = 0 := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (n := 2) (by rw [hf3]; norm_num)
  have hfe : emb f ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hf0
  have h0' : max (U / emb f).num.natDegree (U / emb f).denom.natDegree = 0 := h0
  obtain ⟨hn, hdn⟩ := Nat.max_eq_zero_iff.mp h0'
  have hden : (U / emb f).denom = 1 := eq_one_of_monic_natDegree_zero (RatFunc.monic_denom _) hdn
  have hnum : (U / emb f).num = C ((U / emb f).num.coeff 0) := eq_C_of_natDegree_eq_zero hn
  have hu : emb (U / emb f).num / emb (U / emb f).denom = U / emb f := RatFunc.num_div_denom _
  rw [hden, map_one, div_one, hnum] at hu
  obtain ⟨c, hc⟩ : ∃ c : F, emb (C c) = U / emb f := ⟨_, hu⟩
  have hU : U = emb (C c * f) := by rw [map_mul, hc, div_mul_cancel₀ _ hfe]
  have hE := (equation_short (emb (C a) * emb f ^ 2) (emb (C b) * emb f ^ 3) U V).mp h.1
  have hV2 : V ^ 2 = emb (C (c ^ 3 + a * c + b) * f ^ 3) := by
    rw [hE, hU]
    simp only [map_mul, map_pow, map_add]
    ring
  by_cases hg : c ^ 3 + a * c + b = 0
  · refine ⟨c, hU, ?_⟩
    rw [hg, map_zero, zero_mul, map_zero] at hV2
    exact (pow_eq_zero_iff two_ne_zero).mp hV2
  · exfalso
    have hne : (C (c ^ 3 + a * c + b) * f ^ 3 : F[X]) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hg) (pow_ne_zero 3 hf0)
    have hV0 : V ≠ 0 := by
      intro e
      rw [e, zero_pow two_ne_zero] at hV2
      exact (map_ne_zero_iff _ emb_injective).mpr hne hV2.symm
    have h1 : RatFunc.intDegree (V ^ 2) = RatFunc.intDegree V + RatFunc.intDegree V := by
      rw [sq, RatFunc.intDegree_mul hV0 hV0]
    have h3 : RatFunc.intDegree (emb (C (c ^ 3 + a * c + b) * f ^ 3)) =
        ((C (c ^ 3 + a * c + b) * f ^ 3 : F[X]).natDegree : ℤ) := RatFunc.intDegree_polynomial
    have h2 : RatFunc.intDegree (emb (C (c ^ 3 + a * c + b) * f ^ 3)) = 9 := by
      rw [h3, natDegree_C_mul hg, natDegree_pow, hf3]
      norm_num
    rw [hV2, h2] at h1
    omega

/-- A point `(x, y)` of the curve satisfies `y² = f(x)`. -/
theorem sq_eq_eval {a b x y : F} (h : (short a b).Nonsingular x y) :
    y ^ 2 = (X ^ 3 + C a * X + C b : F[X]).eval x := by
  rw [(equation_short a b x y).mp h.1]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- A point of the curve with ordinate not zero and abscissa outside `S`. -/
abbrev IsGeneric (a b : F) (S : Finset F) (P : (short a b).Point) : Prop :=
  ∃ x y, ∃ h : (short a b).Nonsingular x y,
    P = WeierstrassCurve.Affine.Point.some x y h ∧ y ≠ 0 ∧ x ∉ S

/-- The coordinates of a point. -/
def coords {a b : F} : (short a b).Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

theorem coords_injective {a b : F} : Function.Injective (coords (a := a) (b := b)) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hq => simp [coords] at h
  | some x y hp =>
    cases Q with
    | zero => simp [coords] at h
    | some x' y' hq =>
      simp only [coords, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- **The points that are not generic are finitely many.** -/
theorem finite_not_generic (a b : F) (S : Finset F) :
    {P : (short a b).Point | ¬IsGeneric a b S P}.Finite := by
  classical
  have hf0 : (X ^ 3 + C a * X + C b : F[X]) ≠ 0 := (monic_cubic_poly a b).ne_zero
  obtain ⟨T, hT⟩ : ∃ T : Finset (F × F), T =
      (S ∪ (X ^ 3 + C a * X + C b : F[X]).roots.toFinset).biUnion fun x =>
        ((X ^ 2 - C ((X ^ 3 + C a * X + C b : F[X]).eval x) : F[X]).roots.toFinset).image
          fun y => (x, y) := ⟨_, rfl⟩
  have hfin : (insert none (some '' (T : Set (F × F))) : Set (Option (F × F))).Finite :=
    (T.finite_toSet.image _).insert _
  refine (hfin.preimage coords_injective.injOn).subset ?_
  intro P hP
  rw [Set.mem_preimage, Set.mem_insert_iff, Set.mem_image]
  rcases eq_zero_or_some P with rfl | ⟨x, y, h, rfl⟩
  · exact Or.inl rfl
  · have hy2 := sq_eq_eval h
    refine Or.inr ⟨(x, y), ?_, rfl⟩
    rw [Finset.mem_coe, hT, Finset.mem_biUnion]
    refine ⟨x, ?_, Finset.mem_image.mpr ⟨y, ?_, rfl⟩⟩
    · by_contra hx
      refine hP ⟨x, y, h, rfl, fun hy0 => hx ?_, fun hxS => hx (Finset.mem_union_left _ hxS)⟩
      apply Finset.mem_union_right
      rw [Multiset.mem_toFinset, mem_roots hf0]
      show (X ^ 3 + C a * X + C b : F[X]).eval x = 0
      rw [← hy2, hy0]
      exact zero_pow two_ne_zero
    · rw [Multiset.mem_toFinset, mem_roots (monic_X_pow_sub_C _ two_ne_zero).ne_zero]
      show (X ^ 2 - C ((X ^ 3 + C a * X + C b : F[X]).eval x) : F[X]).eval y = 0
      rw [eval_sub, eval_pow, eval_X, eval_C, hy2, sub_self]

/-- Over an algebraically closed field the curve has infinitely many points. -/
theorem infinite_points [IsAlgClosed F] (a b : F) (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : Infinite (short a b).Point := by
  have hΔ := short_Δ_ne_zero h2 hd
  have hex : ∀ x : F, ∃ y : F, y ^ 2 = x ^ 3 + a * x + b := fun x =>
    IsAlgClosed.exists_pow_nat_eq _ zero_lt_two
  choose y hy using hex
  have hns : ∀ x, (short a b).Nonsingular x (y x) := fun x =>
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      ((equation_short a b x (y x)).mpr (hy x))
  refine Infinite.of_injective
    (fun x => WeierstrassCurve.Affine.Point.some x (y x) (hns x)) ?_
  intro x x' h
  rw [WeierstrassCurve.Affine.Point.some.injEq] at h
  exact h.1

/-! ### B. Generic points -/

variable [DecidableEq F]

/-- **A generic point, with prescribed translates generic.**  For a finite set `S` of abscissae and a finite set
`L` of points there is a generic point `Q` with `P - Q` and `P + Q` generic for every `P` of `L`. -/
theorem exists_generic [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (S : Finset F) (L : Finset (short a b).Point) :
    ∃ Q : (short a b).Point, IsGeneric a b S Q ∧
      ∀ P ∈ L, IsGeneric a b S (P - Q) ∧ IsGeneric a b S (P + Q) := by
  have := infinite_points a b h2 hd
  have hB := finite_not_generic a b S
  have hfin : ({R : (short a b).Point | ¬IsGeneric a b S R} ∪
      ⋃ P ∈ (L : Set (short a b).Point),
        ((fun Q : (short a b).Point => P - Q) ⁻¹' {R | ¬IsGeneric a b S R} ∪
          (fun Q : (short a b).Point => P + Q) ⁻¹' {R | ¬IsGeneric a b S R})).Finite :=
    hB.union (Set.Finite.biUnion L.finite_toSet fun P _ =>
      (hB.preimage sub_right_injective.injOn).union (hB.preimage (add_right_injective P).injOn))
  obtain ⟨Q, hQ⟩ := hfin.infinite_compl.nonempty
  refine ⟨Q, Classical.byContradiction fun h => hQ (Or.inl h), fun P hP =>
    ⟨Classical.byContradiction fun h => hQ (Or.inr ?_),
      Classical.byContradiction fun h => hQ (Or.inr ?_)⟩⟩
  · exact Set.mem_biUnion (Finset.mem_coe.mpr hP) (Or.inl h)
  · exact Set.mem_biUnion (Finset.mem_coe.mpr hP) (Or.inr h)

/-- An additive map of the points that vanishes at the generic points is zero. -/
theorem eq_zero_of_generic [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (S : Finset F) (e : AddMonoid.End (short a b).Point)
    (h : ∀ P, IsGeneric a b S P → e P = 0) : e = 0 := by
  apply AddMonoid.End.ext
  intro P
  obtain ⟨Q, hQ, hL⟩ := exists_generic h2 hd S {P}
  have h1 := (hL P (Finset.mem_singleton_self P)).1
  have h3 : e P = e (P - Q) + e Q := by rw [← map_add, sub_add_cancel]
  rw [AddMonoid.End.zero_apply, h3, h _ h1, h _ hQ, add_zero]

/-! ### C. Values -/

variable [DecidableEq (RatFunc F)]

/-- The value of a point whose abscissa is regular at `x₀` is not zero. -/
theorem valTw_ne_zero_of_mem {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (f : F[X]) {x₀ y₀ : F} (hy : y₀ ^ 2 = f.eval x₀) (hy0 : y₀ ≠ 0) {U V : RatFunc F}
    (h : (twist a b f).Nonsingular U V) (hU : U ∈ evalSubring x₀) :
    valTw h2 hd f hy hy0 (WeierstrassCurve.Affine.Point.some U V h) ≠ 0 := by
  obtain ⟨h', e⟩ := valTw_some h2 hd f hy hy0 h ⟨U, hU⟩ ⟨V, ordinate_regular f h hU⟩ rfl rfl
  rw [e]
  exact WeierstrassCurve.Affine.Point.some_ne_zero h'

/-- A point whose value has coordinates has regular coordinates, with those values. -/
theorem coords_of_valTw_some {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (f : F[X]) {x₀ y₀ : F} (hy : y₀ ^ 2 = f.eval x₀) (hy0 : y₀ ≠ 0) {U V : RatFunc F}
    (h : (twist a b f).Nonsingular U V) {x₁ y₁ : F} (h₁ : (short a b).Nonsingular x₁ y₁)
    (e : valTw h2 hd f hy hy0 (WeierstrassCurve.Affine.Point.some U V h) =
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) :
    ∃ (hU : U ∈ evalSubring x₀) (hV : V ∈ evalSubring x₀),
      evalG x₀ ⟨U, hU⟩ * y₀⁻¹ ^ 2 = x₁ ∧ evalG x₀ ⟨V, hV⟩ * y₀⁻¹ ^ 3 = y₁ := by
  by_cases hU : U ∈ evalSubring x₀
  · have hV := ordinate_regular f h hU
    obtain ⟨h', e'⟩ := valTw_some h2 hd f hy hy0 h ⟨U, hU⟩ ⟨V, hV⟩ rfl rfl
    rw [e', WeierstrassCurve.Affine.Point.some.injEq] at e
    exact ⟨hU, hV, e.1, e.2⟩
  · rw [valTw_of_notMem h2 hd f hy hy0 h hU] at e
    exact absurd e.symm (WeierstrassCurve.Affine.Point.some_ne_zero h₁)

/-- **M1, the value of a composite.**  Where the value of `φ` at `(x₀, y₀)` is a point `(x₁, y₁)` with `y₁ ≠ 0`,
the value of `ψ ∘ φ` at `(x₀, y₀)` is the value of `ψ` at `(x₁, y₁)`. -/
theorem valTw_compRight {a₂ b₂ a₃ b₃ : F} (h2 : (2 : F) ≠ 0)
    (hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0) (hd₃ : 4 * a₃ ^ 3 + 27 * b₃ ^ 2 ≠ 0)
    {f₁ : F[X]} (hf₁ : f₁ ≠ 0) {φ : (twist a₂ b₂ f₁).Point} (hφ : 0 < uDeg a₂ b₂ f₁ φ)
    (ψ : (twist a₃ b₃ (X ^ 3 + C a₂ * X + C b₂)).Point)
    {x₀ y₀ : F} (hy : y₀ ^ 2 = f₁.eval x₀) (hy0 : y₀ ≠ 0)
    {x₁ y₁ : F} (h₁ : (short a₂ b₂).Nonsingular x₁ y₁)
    (hv : valTw h2 hd₂ f₁ hy hy0 φ = WeierstrassCurve.Affine.Point.some x₁ y₁ h₁)
    (hy₁ : y₁ ^ 2 = (X ^ 3 + C a₂ * X + C b₂ : F[X]).eval x₁) (hy1 : y₁ ≠ 0) :
    valTw h2 hd₃ f₁ hy hy0 (compRight h2 hd₃ hf₁ hφ ψ) =
      valTw h2 hd₃ (X ^ 3 + C a₂ * X + C b₂) hy₁ hy1 ψ := by
  have hv' : valTw h2 hd₂ f₁ hy hy0
      (WeierstrassCurve.Affine.Point.some (compX1 hφ) (compY1 hφ) (compH1 hφ)) =
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ :=
    (congrArg (fun P => valTw h2 hd₂ f₁ hy hy0 P) (compPhiEq hφ)).symm.trans hv
  obtain ⟨hX₁, hY₁, ex, ey⟩ := coords_of_valTw_some h2 hd₂ f₁ hy hy0 (compH1 hφ) h₁ hv'
  -- the polynomial `f₁` is a unit at `x₀`
  obtain ⟨Fi, hFi⟩ := (isUnit_polyE x₀ f₁ (eval_ne_zero_of_sq hy hy0)).exists_right_inv
  have hFi' : emb f₁ * (Fi : RatFunc F) = 1 := congrArg Subtype.val hFi
  have hFic : (Fi : RatFunc F) = (emb f₁)⁻¹ := eq_inv_of_mul_eq_one_right hFi'
  have hFiv : evalG x₀ Fi = (y₀ ^ 2)⁻¹ := by
    have h1 : evalG x₀ (polyE x₀ f₁) * evalG x₀ Fi = 1 := by rw [← map_mul, hFi, map_one]
    rw [evalG_polyE, ← hy] at h1
    exact eq_inv_of_mul_eq_one_right h1
  -- `u = X₁ / f₁` is regular at `x₀`, with the value `x₁`
  obtain ⟨r, hr, hrv⟩ : ∃ r : evalSubring x₀,
      (r : RatFunc F) = compX1 hφ / emb f₁ ∧ evalG x₀ r = x₁ := by
    refine ⟨⟨compX1 hφ, hX₁⟩ * Fi, ?_, ?_⟩
    · show compX1 hφ * (Fi : RatFunc F) = _
      rw [hFic, div_eq_mul_inv]
    · rw [map_mul, hFiv, ← ex, inv_pow]
  -- `w = Y₁ / f₁²` is regular at `x₀`, with the value `y₁ / y₀`
  obtain ⟨wE, hwEc, hwEv⟩ : ∃ w : evalSubring x₀,
      (w : RatFunc F) = compY1 hφ / emb f₁ ^ 2 ∧ evalG x₀ w = y₁ * y₀⁻¹ := by
    refine ⟨⟨compY1 hφ, hY₁⟩ * Fi ^ 2, ?_, ?_⟩
    · show compY1 hφ * (Fi : RatFunc F) ^ 2 = _
      rw [hFic, inv_pow, div_eq_mul_inv]
    · rw [map_mul, map_pow, hFiv, ← ey]
      ring
  have hwE0 : evalG x₀ wE ≠ 0 := by
    rw [hwEv]
    exact mul_ne_zero hy1 (inv_ne_zero hy0)
  obtain ⟨wi, hwi⟩ := (isUnit_of_evalG_ne_zero x₀ wE hwE0).exists_right_inv
  have hwi' : (wE : RatFunc F) * (wi : RatFunc F) = 1 := congrArg Subtype.val hwi
  have hwic : (wi : RatFunc F) = (compY1 hφ / emb f₁ ^ 2)⁻¹ := by
    rw [← hwEc]
    exact eq_inv_of_mul_eq_one_right hwi'
  have hwiv : evalG x₀ wi = y₀ * y₁⁻¹ := by
    have h1 : evalG x₀ wE * evalG x₀ wi = 1 := by rw [← map_mul, hwi, map_one]
    rw [hwEv] at h1
    rw [eq_inv_of_mul_eq_one_right h1, mul_inv, inv_inv, mul_comm]
  rcases eq_zero_or_some ψ with rfl | ⟨X₂, Y₂, h₂, rfl⟩
  · simp only [map_zero]
  · obtain ⟨hns, ec⟩ := WeierstrassIsogeny.compRight_some h2 hd₃ hf₁ hφ h₂
    rw [ec]
    by_cases hX₂ : X₂ ∈ evalSubring x₁
    · -- `ψ` is regular at the value of `φ`
      have hY₂ := ordinate_regular (X ^ 3 + C a₂ * X + C b₂) h₂ hX₂
      obtain ⟨qX, hqX, vqX⟩ := WeierstrassIsogeny.substHom_mem (compU1Deg hφ) r hr hrv
        (R := X₂) ⟨X₂, hX₂⟩ rfl
      obtain ⟨qY, hqY, vqY⟩ := WeierstrassIsogeny.substHom_mem (compU1Deg hφ) r hr hrv
        (R := Y₂) ⟨Y₂, hY₂⟩ rfl
      obtain ⟨hL, eL⟩ := valTw_some h2 hd₃ f₁ hy hy0 hns (qX * wi ^ 2) (qY * wi ^ 3)
        (by show _ = (qX : RatFunc F) * (wi : RatFunc F) ^ 2; rw [hqX, hwic])
        (by show _ = (qY : RatFunc F) * (wi : RatFunc F) ^ 3; rw [hqY, hwic])
      obtain ⟨hR, eR⟩ := valTw_some h2 hd₃ (X ^ 3 + C a₂ * X + C b₂) hy₁ hy1 h₂
        ⟨X₂, hX₂⟩ ⟨Y₂, hY₂⟩ rfl rfl
      rw [eL, eR]
      have e0 : y₀ * y₀⁻¹ = 1 := mul_inv_cancel₀ hy0
      refine WeierstrassIsogeny.point_some_congr hL hR ?_ ?_
      · rw [map_mul, map_pow, vqX, hwiv]
        linear_combination (evalG x₁ ⟨X₂, hX₂⟩ * y₁⁻¹ ^ 2 * (y₀ * y₀⁻¹ + 1)) * e0
      · rw [map_mul, map_pow, vqY, hwiv]
        linear_combination
          (evalG x₁ ⟨Y₂, hY₂⟩ * y₁⁻¹ ^ 3 * ((y₀ * y₀⁻¹) ^ 2 + y₀ * y₀⁻¹ + 1)) * e0
    · -- `ψ` has a pole at the value of `φ`: both values are zero
      rw [valTw_of_notMem h2 hd₃ (X ^ 3 + C a₂ * X + C b₂) hy₁ hy1 h₂ hX₂]
      apply valTw_of_notMem h2 hd₃ f₁ hy hy0 hns
      intro hmem
      obtain ⟨s, hs, hs0⟩ := inv_value_zero hX₂
      obtain ⟨q, hq, vq⟩ := WeierstrassIsogeny.substHom_mem (compU1Deg hφ) r hr hrv
        (R := X₂⁻¹) s hs
      have hX₂0 : X₂ ≠ 0 := fun e => hX₂ (by rw [e]; exact (evalSubring x₁).zero_mem)
      have hσ0 : substHom (compX1 hφ / emb f₁) (compU1Deg hφ) X₂ ≠ 0 :=
        (_root_.map_ne_zero _).mpr hX₂0
      have hone : (⟨_, hmem⟩ : evalSubring x₀) * wE ^ 2 * q = 1 := by
        apply Subtype.ext
        show substHom (compX1 hφ / emb f₁) (compU1Deg hφ) X₂ * (compY1 hφ / emb f₁ ^ 2)⁻¹ ^ 2 *
          (wE : RatFunc F) ^ 2 * (q : RatFunc F) = 1
        rw [hwEc, hq, map_inv₀]
        exact mul_inv_sq_cancel hσ0 (compW1Ne hf₁ hφ)
      have h1 : evalG x₀ ((⟨_, hmem⟩ : evalSubring x₀) * wE ^ 2 * q) = evalG x₀ 1 := by rw [hone]
      rw [map_mul, vq, hs0, mul_zero, map_one] at h1
      exact zero_ne_one h1

/-- **M2, finite fibres.**  For a point of positive degree and a finite set `T` there is a finite set outside
which the value of the point is a point whose abscissa is not in `T`. -/
theorem exists_finset_value_notMem {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (f : F[X]) {φ : (twist a b f).Point}
    (hφ : 0 < uDeg a b f φ) (T : Finset F) :
    ∃ S : Finset F, ∀ (x₀ y₀ : F) (hy : y₀ ^ 2 = f.eval x₀) (hy0 : y₀ ≠ 0), x₀ ∉ S →
      ∃ (x₁ y₁ : F) (h₁ : (short a b).Nonsingular x₁ y₁),
        valTw h2 hd f hy hy0 φ = WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ ∧ x₁ ∉ T := by
  obtain ⟨U, V, hns, rfl⟩ := exists_some_of_uDeg_pos hφ
  have hφ' : 0 < max (U / emb f).num.natDegree (U / emb f).denom.natDegree := hφ
  have hne := sub_C_mul_ne_zero (RatFunc.isCoprime_num_denom (U / emb f)) hφ'
  have hD0 : (U / emb f).denom ≠ 0 := RatFunc.denom_ne_zero _
  refine ⟨(U / emb f).denom.roots.toFinset ∪
    T.biUnion (fun c => ((U / emb f).num - C c * (U / emb f).denom).roots.toFinset), ?_⟩
  intro x₀ y₀ hy hy0 hx
  have hD : (U / emb f).denom.eval x₀ ≠ 0 := fun h0 =>
    hx (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots hD0).mpr h0)))
  have hf0 : f.eval x₀ ≠ 0 := eval_ne_zero_of_sq hy hy0
  have hDe : emb (U / emb f).denom ≠ 0 := emb_ne_zero x₀ hD
  have hfe : emb f ≠ 0 := emb_ne_zero x₀ hf0
  have hu : emb (U / emb f).num / emb (U / emb f).denom = U / emb f := RatFunc.num_div_denom _
  have key : U * emb (U / emb f).denom = emb ((U / emb f).num * f) := by
    rw [map_mul]
    exact ((div_eq_div_iff hDe hfe).mp hu).symm
  have hUmem : U ∈ evalSubring x₀ := (mem_evalSubring x₀).mpr ⟨_, _, hD, key⟩
  obtain ⟨h', e⟩ := valTw_some h2 hd f hy hy0 hns ⟨U, hUmem⟩ ⟨V, ordinate_regular f hns hUmem⟩
    rfl rfl
  refine ⟨_, _, h', e, ?_⟩
  intro hmemT
  apply hx
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hmemT, ?_⟩)
  rw [Multiset.mem_toFinset, mem_roots (hne _)]
  show ((U / emb f).num - C (evalG x₀ ⟨U, hUmem⟩ * y₀⁻¹ ^ 2) * (U / emb f).denom).eval x₀ = 0
  rw [eval_sub, eval_mul, eval_C, evalG_apply x₀ ⟨U, hUmem⟩ hD key, eval_mul, ← hy]
  exact sub_div_mul_inv_sq hD hy0

/-- The value of a constant point of order two: `(c, 0)` at every point. -/
theorem valTw_const {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (f : F[X])
    {c : F} (h : (twist a b f).Nonsingular (emb (C c * f)) 0) {x₀ y₀ : F}
    (hy : y₀ ^ 2 = f.eval x₀) (hy0 : y₀ ≠ 0) :
    ∃ h', valTw h2 hd f hy hy0 (WeierstrassCurve.Affine.Point.some _ _ h) =
      WeierstrassCurve.Affine.Point.some c 0 h' := by
  obtain ⟨h', e⟩ := valTw_some h2 hd f hy hy0 h (polyE x₀ (C c * f)) 0 rfl rfl
  have ex : evalG x₀ (polyE x₀ (C c * f)) * y₀⁻¹ ^ 2 = c := by
    rw [evalG_polyE, eval_mul, eval_C, ← hy]
    linear_combination (c * (y₀ * y₀⁻¹ + 1)) * mul_inv_cancel₀ hy0
  have ey : evalG x₀ (0 : evalSubring x₀) * y₀⁻¹ ^ 3 = 0 := by rw [map_zero, zero_mul]
  exact ⟨nonsingular_congr h' ex ey, e.trans (WeierstrassIsogeny.point_some_congr _ _ ex ey)⟩

/-! ### D. M0: agreement -/

/-- **M0, agreement.**  A point `φ` of the twist and an additive map `e` of the points of the curve agree when
`e (x₀, y₀)` is the value of `φ` at `(x₀, y₀)` for every point with `y₀ ≠ 0` and `x₀` outside a finite set. -/
abbrev Agrees {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (φ : (twist a b (X ^ 3 + C a * X + C b)).Point) (e : AddMonoid.End (short a b).Point) : Prop :=
  ∃ S : Finset F, ∀ (x₀ y₀ : F) (h : (short a b).Nonsingular x₀ y₀)
    (hy : y₀ ^ 2 = (X ^ 3 + C a * X + C b : F[X]).eval x₀) (hy0 : y₀ ≠ 0), x₀ ∉ S →
    e (WeierstrassCurve.Affine.Point.some x₀ y₀ h) =
      valTw h2 hd (X ^ 3 + C a * X + C b) hy hy0 φ

/-- The zero point agrees with the zero map. -/
theorem agrees_zero {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Agrees h2 hd 0 0 := by
  refine ⟨∅, fun x₀ y₀ h hy hy0 _ => ?_⟩
  rw [AddMonoid.End.zero_apply, map_zero]

/-- The identity point agrees with the identity. -/
theorem agrees_one {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Agrees h2 hd (idTw h2 hd) 1 := by
  refine ⟨∅, fun x₀ y₀ h hy hy0 _ => ?_⟩
  obtain ⟨h', e⟩ := valTw_some h2 hd (X ^ 3 + C a * X + C b) hy hy0 (nonsingular_idTw h2 hd)
    (polyE x₀ (X * (X ^ 3 + C a * X + C b))) (polyE x₀ ((X ^ 3 + C a * X + C b) ^ 2)) rfl rfl
  have e0 : y₀ * y₀⁻¹ = 1 := mul_inv_cancel₀ hy0
  rw [AddMonoid.End.one_apply]
  show _ = valTw h2 hd (X ^ 3 + C a * X + C b) hy hy0
    (WeierstrassCurve.Affine.Point.some _ _ (nonsingular_idTw h2 hd))
  rw [e]
  refine WeierstrassIsogeny.point_some_congr h h' ?_ ?_
  · rw [evalG_polyE, eval_mul, eval_X, ← hy]
    linear_combination (-x₀ * (y₀ * y₀⁻¹ + 1)) * e0
  · rw [evalG_polyE, eval_pow, ← hy]
    linear_combination (-y₀ * ((y₀ * y₀⁻¹) ^ 2 + y₀ * y₀⁻¹ + 1)) * e0

theorem Agrees.add {a b : F} {h2 : (2 : F) ≠ 0} {hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0}
    {φ₁ φ₂ : (twist a b (X ^ 3 + C a * X + C b)).Point} {e₁ e₂ : AddMonoid.End (short a b).Point}
    (h₁ : Agrees h2 hd φ₁ e₁) (h₂ : Agrees h2 hd φ₂ e₂) : Agrees h2 hd (φ₁ + φ₂) (e₁ + e₂) := by
  obtain ⟨S₁, hS₁⟩ := h₁
  obtain ⟨S₂, hS₂⟩ := h₂
  refine ⟨S₁ ∪ S₂, fun x₀ y₀ h hy hy0 hx => ?_⟩
  show e₁ (WeierstrassCurve.Affine.Point.some x₀ y₀ h) +
    e₂ (WeierstrassCurve.Affine.Point.some x₀ y₀ h) = _
  rw [map_add, hS₁ x₀ y₀ h hy hy0 (fun h' => hx (Finset.mem_union_left _ h')),
    hS₂ x₀ y₀ h hy hy0 (fun h' => hx (Finset.mem_union_right _ h'))]

theorem Agrees.neg {a b : F} {h2 : (2 : F) ≠ 0} {hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0}
    {φ : (twist a b (X ^ 3 + C a * X + C b)).Point} {e : AddMonoid.End (short a b).Point}
    (h : Agrees h2 hd φ e) : Agrees h2 hd (-φ) (-e) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun x₀ y₀ h hy hy0 hx => ?_⟩
  show -(e (WeierstrassCurve.Affine.Point.some x₀ y₀ h)) = _
  rw [map_neg, hS x₀ y₀ h hy hy0 hx]

/-- An additive map that agrees with a point at the generic points is determined by it.
**M4, second half.** -/
theorem Agrees.unique_map [IsAlgClosed F] {a b : F} {h2 : (2 : F) ≠ 0}
    {hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0} {φ : (twist a b (X ^ 3 + C a * X + C b)).Point}
    {e e' : AddMonoid.End (short a b).Point} (h : Agrees h2 hd φ e) (h' : Agrees h2 hd φ e') :
    e = e' := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  have h0 : e - e' = 0 := by
    refine eq_zero_of_generic h2 hd (S ∪ S') _ ?_
    rintro P ⟨x, y, hp, rfl, hy0, hx⟩
    show e (WeierstrassCurve.Affine.Point.some x y hp) -
      e' (WeierstrassCurve.Affine.Point.some x y hp) = 0
    rw [hS x y hp (sq_eq_eval hp) hy0 (fun h => hx (Finset.mem_union_left _ h)),
      hS' x y hp (sq_eq_eval hp) hy0 (fun h => hx (Finset.mem_union_right _ h)), sub_self]
  exact sub_eq_zero.mp h0

/-- A point that agrees with an additive map is determined by it.  **M4, first half.** -/
theorem Agrees.unique_point [IsAlgClosed F] {a b : F} {h2 : (2 : F) ≠ 0}
    {hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0} {φ φ' : (twist a b (X ^ 3 + C a * X + C b)).Point}
    {e : AddMonoid.End (short a b).Point} (h : Agrees h2 hd φ e) (h' : Agrees h2 hd φ' e) :
    φ = φ' := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  by_contra hne
  rcases eq_zero_or_some (φ - φ') with h0 | ⟨U, V, hns, hUV⟩
  · exact hne (sub_eq_zero.mp h0)
  · obtain ⟨Q, hQ, -⟩ := exists_generic h2 hd (S ∪ S' ∪ U.denom.roots.toFinset) ∅
    obtain ⟨x, y, hp, rfl, hy0, hx⟩ := hQ
    have hxS : x ∉ S := fun h => hx (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hxS' : x ∉ S' := fun h => hx (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hden : U.denom.eval x ≠ 0 := fun h0 =>
      hx (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((mem_roots (RatFunc.denom_ne_zero U)).mpr h0)))
    have hval : valTw h2 hd (X ^ 3 + C a * X + C b) (sq_eq_eval hp) hy0 (φ - φ') = 0 := by
      rw [map_sub, ← hS x y hp (sq_eq_eval hp) hy0 hxS, ← hS' x y hp (sq_eq_eval hp) hy0 hxS',
        sub_self]
    rw [hUV] at hval
    exact valTw_ne_zero_of_mem h2 hd _ (sq_eq_eval hp) hy0 hns (regular_of_denom hden) hval

/-- **M3, no constant.**  A pair whose point has degree zero is the pair of zeros. -/
theorem Agrees.eq_zero_of_uDeg [IsAlgClosed F] {a b : F} {h2 : (2 : F) ≠ 0}
    {hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0} {φ : (twist a b (X ^ 3 + C a * X + C b)).Point}
    {e : AddMonoid.End (short a b).Point} (h : Agrees h2 hd φ e)
    (h0 : uDeg a b (X ^ 3 + C a * X + C b) φ = 0) : φ = 0 ∧ e = 0 := by
  obtain ⟨S, hS⟩ := h
  rcases eq_zero_or_some φ with rfl | ⟨U, V, hns, rfl⟩
  · refine ⟨rfl, eq_zero_of_generic h2 hd S e ?_⟩
    rintro P ⟨x, y, hp, rfl, hy0, hx⟩
    rw [hS x y hp (sq_eq_eval hp) hy0 hx, map_zero]
  · exfalso
    obtain ⟨c, hU, hV⟩ := eq_of_uDeg_eq_zero (natDegree_cub a b) hns h0
    subst hU hV
    have key : ∀ P, IsGeneric a b S P →
        ∃ h', e P = WeierstrassCurve.Affine.Point.some c 0 h' := by
      rintro P ⟨x, y, hp, rfl, hy0, hx⟩
      obtain ⟨h', e'⟩ := valTw_const h2 hd (X ^ 3 + C a * X + C b) hns (sq_eq_eval hp) hy0
      exact ⟨h', (hS x y hp (sq_eq_eval hp) hy0 hx).trans e'⟩
    obtain ⟨Q₁, hQ₁, -⟩ := exists_generic h2 hd S ∅
    obtain ⟨Q, hQ, hL⟩ := exists_generic h2 hd S {Q₁}
    obtain ⟨k1, e1⟩ := key _ hQ₁
    obtain ⟨k2, e2⟩ := key _ hQ
    obtain ⟨k3, e3⟩ := key _ (hL Q₁ (Finset.mem_singleton_self _)).1
    have hsum : e Q₁ = e (Q₁ - Q) + e Q := by rw [← map_add, sub_add_cancel]
    have hzero : WeierstrassCurve.Affine.Point.some c 0 k3 +
        WeierstrassCurve.Affine.Point.some c 0 k2 = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [negY_short, neg_zero])
    rw [e1, e3, e2, hzero] at hsum
    exact WeierstrassCurve.Affine.Point.some_ne_zero k1 hsum

/-- **The composite of two pairs** whose second point has positive degree: `e₁ ∘ e₂` agrees with `φ₁ ∘ φ₂`. -/
theorem Agrees.comp {a b : F} {h2 : (2 : F) ≠ 0} {hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0}
    {φ₁ φ₂ : (twist a b (X ^ 3 + C a * X + C b)).Point} {e₁ e₂ : AddMonoid.End (short a b).Point}
    (h₁ : Agrees h2 hd φ₁ e₁) (h₂ : Agrees h2 hd φ₂ e₂)
    (hφ₂ : 0 < uDeg a b (X ^ 3 + C a * X + C b) φ₂) :
    Agrees h2 hd (compRight h2 hd (monic_cubic_poly a b).ne_zero hφ₂ φ₁) (e₁ * e₂) := by
  obtain ⟨S₁, hS₁⟩ := h₁
  obtain ⟨S₂, hS₂⟩ := h₂
  obtain ⟨S', hS'⟩ := exists_finset_value_notMem h2 hd (X ^ 3 + C a * X + C b) hφ₂
    (S₁ ∪ (X ^ 3 + C a * X + C b : F[X]).roots.toFinset)
  refine ⟨S₂ ∪ S', fun x₀ y₀ hp hy hy0 hx => ?_⟩
  obtain ⟨x₁, y₁, hp₁, hv, hx₁⟩ := hS' x₀ y₀ hy hy0 (fun h => hx (Finset.mem_union_right _ h))
  have hy₁ := sq_eq_eval hp₁
  have hy1 : y₁ ≠ 0 := by
    intro h0
    apply hx₁
    apply Finset.mem_union_right
    rw [Multiset.mem_toFinset, mem_roots (monic_cubic_poly a b).ne_zero]
    show (X ^ 3 + C a * X + C b : F[X]).eval x₁ = 0
    rw [← hy₁, h0]
    exact zero_pow two_ne_zero
  show e₁ (e₂ (WeierstrassCurve.Affine.Point.some x₀ y₀ hp)) = _
  rw [hS₂ x₀ y₀ hp hy hy0 (fun h => hx (Finset.mem_union_left _ h)), hv,
    hS₁ x₁ y₁ hp₁ hy₁ hy1 (fun h => hx₁ (Finset.mem_union_left _ h))]
  exact (valTw_compRight h2 hd hd (monic_cubic_poly a b).ne_zero hφ₂ φ₁ hy hy0 hp₁ hv hy₁
    hy1).symm

/-! ### E. M5: the ring -/

/-- **M5, the ring.**  The additive maps of the points of the curve that agree with a point of the twist: a
subring of the endomorphisms of the group of points. -/
def pairRing [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Subring (AddMonoid.End (short a b).Point) where
  carrier := {e | ∃ φ, Agrees h2 hd φ e}
  mul_mem' := by
    rintro e₁ e₂ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩
    rcases Nat.eq_zero_or_pos (uDeg a b (X ^ 3 + C a * X + C b) φ₂) with h0 | hpos
    · obtain ⟨-, rfl⟩ := h₂.eq_zero_of_uDeg h0
      exact ⟨0, by rw [mul_zero]; exact agrees_zero h2 hd⟩
    · exact ⟨_, h₁.comp h₂ hpos⟩
  one_mem' := ⟨_, agrees_one h2 hd⟩
  add_mem' := by
    rintro e₁ e₂ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩
    exact ⟨_, h₁.add h₂⟩
  zero_mem' := ⟨0, agrees_zero h2 hd⟩
  neg_mem' := by
    rintro e ⟨φ, h⟩
    exact ⟨_, h.neg⟩

theorem mem_pairRing [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {e : AddMonoid.End (short a b).Point} :
    e ∈ pairRing h2 hd ↔ ∃ φ, Agrees h2 hd φ e := Iff.rfl

/-- The point of the twist that agrees with a member of the ring. -/
def pt [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (e : pairRing h2 hd) : (twist a b (X ^ 3 + C a * X + C b)).Point :=
  Classical.choose ((mem_pairRing h2 hd).mp e.2)

theorem agrees_pt [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (e : pairRing h2 hd) : Agrees h2 hd (pt h2 hd e) e :=
  Classical.choose_spec ((mem_pairRing h2 hd).mp e.2)

theorem pt_eq [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (e : pairRing h2 hd) {φ : (twist a b (X ^ 3 + C a * X + C b)).Point}
    (h : Agrees h2 hd φ e) : pt h2 hd e = φ :=
  (agrees_pt h2 hd e).unique_point h

/-- The point of a member of the ring, as a homomorphism of groups. -/
def ptHom [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    pairRing h2 hd →+ (twist a b (X ^ 3 + C a * X + C b)).Point where
  toFun := pt h2 hd
  map_zero' := pt_eq h2 hd 0 (agrees_zero h2 hd)
  map_add' x y := pt_eq h2 hd (x + y) ((agrees_pt h2 hd x).add (agrees_pt h2 hd y))

/-! ### F. M6: the degree -/

/-- **M6, the degree** of a member of the ring: the degree of the point that agrees with it. -/
def degMap [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (e : pairRing h2 hd) : ℤ :=
  (uDeg a b (X ^ 3 + C a * X + C b) (pt h2 hd e) : ℤ)

theorem degMap_eq [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (e : pairRing h2 hd)
    {φ : (twist a b (X ^ 3 + C a * X + C b)).Point} (h : Agrees h2 hd φ e) :
    degMap h2 hd e = (uDeg a b (X ^ 3 + C a * X + C b) φ : ℤ) := by
  unfold degMap
  rw [pt_eq h2 hd e h]

theorem degMap_zero [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : degMap h2 hd 0 = 0 := by
  rw [degMap_eq h2 hd 0 (agrees_zero h2 hd), uDeg_zero, Nat.cast_zero]

theorem degMap_one [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : degMap h2 hd 1 = 1 := by
  rw [degMap_eq h2 hd 1 (agrees_one h2 hd), uDeg_idTw, Nat.cast_one]

theorem degMap_par [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x y : pairRing h2 hd) :
    degMap h2 hd (x + y) + degMap h2 hd (x - y) = 2 * degMap h2 hd x + 2 * degMap h2 hd y := by
  have h := parallelogram a b (X ^ 3 + C a * X + C b) (asDisc_ne h2 hd)
    (monic_cubic_poly a b).ne_zero (pt h2 hd x) (pt h2 hd y)
  have e1 : pt h2 hd (x + y) = pt h2 hd x + pt h2 hd y := map_add (ptHom h2 hd) x y
  have e2 : pt h2 hd (x - y) = pt h2 hd x - pt h2 hd y := map_sub (ptHom h2 hd) x y
  unfold degMap
  rw [e1, e2]
  exact_mod_cast h

theorem degMap_mul [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x y : pairRing h2 hd) :
    degMap h2 hd (x * y) = degMap h2 hd x * degMap h2 hd y := by
  rcases Nat.eq_zero_or_pos (uDeg a b (X ^ 3 + C a * X + C b) (pt h2 hd y)) with h0 | hpos
  · have hy : y = 0 := Subtype.ext ((agrees_pt h2 hd y).eq_zero_of_uDeg h0).2
    rw [hy, mul_zero, degMap_zero, mul_zero]
  · rw [degMap_eq h2 hd (x * y) ((agrees_pt h2 hd x).comp (agrees_pt h2 hd y) hpos),
      uDeg_compRight, Nat.cast_mul]
    rfl

theorem degMap_eq_zero [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x : pairRing h2 hd) : degMap h2 hd x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' : ((uDeg a b (X ^ 3 + C a * X + C b) (pt h2 hd x) : ℕ) : ℤ) = 0 := h
    have h0 : uDeg a b (X ^ 3 + C a * X + C b) (pt h2 hd x) = 0 := by exact_mod_cast h'
    exact Subtype.ext ((agrees_pt h2 hd x).eq_zero_of_uDeg h0).2
  · rintro rfl
    exact degMap_zero h2 hd

/-! ### G. M7: the rank of a centralizer -/

/-- **M7, the rank of a centralizer.**  For two members of the ring that commute, `(4N(π) - T(π)²)·α` is an
integer combination of `π` and `1`: the instance of `TwistComposition.comm_disc_smul_eq` with `N = degMap`. -/
theorem rank_centralizer [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {π α : pairRing h2 hd} (hcomm : π * α = α * π) :
    (4 * degMap h2 hd π - (normTrace (degMap h2 hd) π) ^ 2) • α =
      (2 * normForm (degMap h2 hd) π α -
          normTrace (degMap h2 hd) π * normTrace (degMap h2 hd) α) • π +
        (2 * normTrace (degMap h2 hd) α * degMap h2 hd π -
          normTrace (degMap h2 hd) π * normForm (degMap h2 hd) π α) • (1 : pairRing h2 hd) :=
  comm_disc_smul_eq (degMap_par h2 hd) (degMap_one h2 hd) (degMap_mul h2 hd)
    (degMap_eq_zero h2 hd) hcomm

/-- **M7, between the points of the twist.**  The same equality between the points that agree with `α`, with
`π` and with the identity. -/
theorem rank_centralizer_points [IsAlgClosed F] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {π α : pairRing h2 hd} (hcomm : π * α = α * π)
    {φπ φα : (twist a b (X ^ 3 + C a * X + C b)).Point}
    (hπ : Agrees h2 hd φπ π) (hα : Agrees h2 hd φα α) :
    (4 * degMap h2 hd π - (normTrace (degMap h2 hd) π) ^ 2) • φα =
      (2 * normForm (degMap h2 hd) π α -
          normTrace (degMap h2 hd) π * normTrace (degMap h2 hd) α) • φπ +
        (2 * normTrace (degMap h2 hd) α * degMap h2 hd π -
          normTrace (degMap h2 hd) π * normForm (degMap h2 hd) π α) • idTw h2 hd := by
  have h := congrArg (fun x => ptHom h2 hd x) (rank_centralizer h2 hd hcomm)
  simp only [map_add, map_zsmul] at h
  have e1 : ptHom h2 hd α = φα := pt_eq h2 hd α hα
  have e2 : ptHom h2 hd π = φπ := pt_eq h2 hd π hπ
  have e3 : ptHom h2 hd 1 = idTw h2 hd := pt_eq h2 hd 1 (agrees_one h2 hd)
  rw [e1, e2, e3] at h
  exact h

end

end Aperanton.MapsOfACurve
