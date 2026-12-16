/-
  Aperanton/ReductionOfLatticeMaps.lean

  THE REDUCTION KEEPS THE DEGREE OF EVERY MAP OF TWO LATTICES.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 55, items DK1 to DK8, staked at 01a7c7e7d4 before this file existed.  Seat bb5b99c7, 2026-11-17.

  WHAT THIS FILE PROVES.
    DK1  `redSp_of_sq`: a point with abscissa in `A` has ordinate in `A` and reduces to the point of the residues;
         `redSp_surjective`: over an algebraically closed field the reduction of the points is onto.
    DK2  `exists_const_of_uDeg_redTw_eq_zero`: if the reduction of a point of a twist has degree zero, the
         reduction of its value is one constant outside a finite set of abscissae.
    DK3  `valTw_pointT`: the value of the point of a map of lattices at the point of `z` is the point of `λz`.
    DK4  `uDeg_redTw_pointT_pos`: the reduction of the point of a map of two lattices has positive degree.
    DK5  `IsMap.back`, `compRight_back`: the map back, and its composite with the map is `n•ι`;
         `uDeg_zsmul_idTw`, `uDeg_redTw_zsmul_idTw`: the degree of `m•ι` is `m²`, before and after the reduction.
    DK6  `uDeg_redTw_pointT`: the reduction keeps the degree of the point of a map of two lattices.
    DK7  `redSp_ptL_mul`: the reduction of the point of `λz` is the value of the reduced point at the reduction
         of the point of `z`, where the reduced ordinate is not zero.
    DK8  `redSp_ptL_mul_eq_zero`: a map of lattices keeps the kernel of the reduction.

  The route (page 55.1, 55.3).  Positivity by values: a reduction of degree zero would make the additive map
  `z ↦ red (point of λz)` equal to one constant on a set that, with its translates, covers `ℂ`; it would vanish,
  and every point of the second curve would reduce to zero.  Then the squeeze by the map back: the product of the
  two reduced degrees is `n²`, the product of the two degrees is `n²`, and neither degree rises.

  WHAT IT DOES NOT PROVE.  That the map of the reduced points is in the ring of `MapsOfACurve`; anything about
  `DeuringLiftAt`.  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.MapsOfACurve
public import Aperanton.CMPointInseparable

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open Polynomial IsLocalRing
open scoped PeriodPair

namespace Aperanton.ReductionOfLatticeMaps

open Aperanton.ReductionOfPoints Aperanton.GaussValuation Aperanton.TwistDegree
  Aperanton.TwistComposition Aperanton.ReductionOfComposition Aperanton.ReductionOfValues
  Aperanton.WeierstrassAddition Aperanton.WeierstrassUniformization Aperanton.WeierstrassIsogeny

noncomputable section

/-! ### A. Arithmetic -/

/-- Two factors that do not rise and whose product is kept, the product being positive, are kept. -/
theorem eq_of_le_of_mul_eq {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) (h : b * a = d * c)
    (hpos : 0 < d * c) : a = c := by
  rcases Nat.lt_or_ge a c with hlt | hge
  · exfalso
    have h2 : d * (a + 1) ≤ d * c := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_add, Nat.mul_one] at h2
    have h1 : b * a ≤ d * a := Nat.mul_le_mul_right a hb
    have hd : d = 0 := by omega
    rw [hd, Nat.zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · exact le_antisymm ha hge

/-! ### B. DK1: the lift of a point -/

section General

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- The cubic of a pair of `A` does not vanish outside `A`. -/
theorem cubic_ne_zero_of_notMem {a b : A} {x : K} (hx : x ∉ A) :
    x ^ 3 + (a : K) * x + (b : K) ≠ 0 := by
  intro h0
  obtain ⟨ξ, hξ, hξ0⟩ := exists_inv_coe (residue A) hx
  have hx0 : x ≠ 0 := ne_zero_of_notMem hx
  have hξx : (ξ : K) * x = 1 := by rw [hξ, inv_mul_cancel₀ hx0]
  have hK : (1 : K) + (a : K) * (ξ : K) ^ 2 + (b : K) * (ξ : K) ^ 3 = 0 := by
    linear_combination (ξ : K) ^ 3 * h0 -
      (((ξ : K) * x) ^ 2 + (ξ : K) * x + 1 + (a : K) * (ξ : K) ^ 2) * hξx
  have hA : (1 + a * ξ ^ 2 + b * ξ ^ 3 : A) = 0 := Subtype.ext hK
  have h1 : residue A (1 + a * ξ ^ 2 + b * ξ ^ 3) = 1 := by
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hξ0, map_one]
    ring
  rw [hA, map_zero] at h1
  exact zero_ne_one h1

variable [DecidableEq K] [DecidableEq (ResidueField A)]

/-- **DK1 (i).** A point with abscissa in `A` has its ordinate in `A`, and reduces to the point of the residues. -/
theorem redSp_of_sq {a b : A} (hg : Good A a b) {aK bK : K} (ha : (a : K) = aK) (hb : (b : K) = bK)
    (x₀ : A) {y₀ : K} (hy : y₀ ^ 2 = (x₀ : K) ^ 3 + aK * x₀ + bK) :
    ∃ (hm : y₀ ∈ A) (h : (short aK bK).Nonsingular (x₀ : K) y₀)
      (h' : (short (residue A a) (residue A b)).Nonsingular (residue A x₀) (residue A ⟨y₀, hm⟩)),
      redSp A hg ha hb (WeierstrassCurve.Affine.Point.some _ _ h) =
        WeierstrassCurve.Affine.Point.some _ _ h' := by
  subst ha hb
  have hm : y₀ ∈ A := by
    apply mem_of_sq_mem A
    rw [hy]
    exact add_mem (add_mem (pow_mem x₀.2 3) (mul_mem a.2 x₀.2)) b.2
  have hns : (short (a : K) (b : K)).Nonsingular (x₀ : K) y₀ :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero (hg.Δ_ne_zero A.subtype)).mp
      ((equation_short _ _ _ _).mpr hy)
  obtain ⟨h', e⟩ := redSp_some_of_mem A hg rfl rfl hns x₀ ⟨y₀, hm⟩ rfl rfl
  exact ⟨hm, hns, h', e⟩

/-- **DK1 (ii).** Over an algebraically closed field the reduction of the points is onto. -/
theorem redSp_surjective [IsAlgClosed K] {a b : A} (hg : Good A a b) {aK bK : K}
    (ha : (a : K) = aK) (hb : (b : K) = bK) : Function.Surjective (redSp A hg ha hb) := by
  intro Q
  rcases MapsOfACurve.eq_zero_or_some Q with rfl | ⟨xq, yq, hq, rfl⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨x₀, rfl⟩ := residue_surjective xq
    obtain ⟨y₀, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((x₀ : K) ^ 3 + aK * x₀ + bK) zero_lt_two
    obtain ⟨hm, hns, h', e⟩ := redSp_of_sq A hg ha hb x₀ hy
    have hq2 := (equation_short _ _ _ _).mp hq.1
    have h2 := (equation_short _ _ _ _).mp h'.1
    have hfac : (residue A ⟨y₀, hm⟩ - yq) * (residue A ⟨y₀, hm⟩ + yq) = 0 := by
      linear_combination h2 - hq2
    rcases mul_eq_zero.mp hfac with h1 | h1
    · refine ⟨WeierstrassCurve.Affine.Point.some _ _ hns, ?_⟩
      rw [e]
      exact point_some_congr _ _ rfl (sub_eq_zero.mp h1)
    · refine ⟨-WeierstrassCurve.Affine.Point.some _ _ hns, ?_⟩
      rw [map_neg, e, WeierstrassCurve.Affine.Point.neg_some]
      refine point_some_congr _ _ rfl ?_
      rw [negY_short]
      linear_combination -h1

/-! ### C. DK2: a reduction of degree zero has constant values -/

variable [DecidableEq (RatFunc K)] [DecidableEq (RatFunc (ResidueField A))]

/-- **DK2.** If the reduction of a point of a twist has degree zero, there are a finite set of the residue field
and a point of the reduced curve such that the reduction of the value of the point is that point, at every
`(x₀, y₀)` with coordinates in `A`, reduced ordinate not zero and reduced abscissa outside the set. -/
theorem exists_const_of_uDeg_redTw_eq_zero {a b : A} (hg : Good A a b) (f : A[X]) (hf : f.Monic)
    {aK bK : K} (ha : (a : K) = aK) (hb : (b : K) = bK) {fK : K[X]} {fk : (ResidueField A)[X]}
    (hK : f.map A.subtype = fK) (hk : f.map (residue A) = fk) (hf3 : fk.natDegree = 3)
    (h2K : (2 : K) ≠ 0) (hdK : 4 * aK ^ 3 + 27 * bK ^ 2 ≠ 0) (φ : (twist aK bK fK).Point)
    (h0 : uDeg (residue A a) (residue A b) fk (redTw A hg f hf ha hb hK hk φ) = 0) :
    ∃ (S : Finset (ResidueField A)) (T : (short (residue A a) (residue A b)).Point),
      ∀ (x₀ y₀ : A) (hy : (y₀ : K) ^ 2 = fK.eval (x₀ : K)) (hy0K : (y₀ : K) ≠ 0),
        residue A y₀ ≠ 0 → residue A x₀ ∉ S →
          redSp A hg ha hb (valTw h2K hdK fK hy hy0K φ) = T := by
  classical
  subst ha hb
  have h2k : (2 : ResidueField A) ≠ 0 := hg.two_ne_zero (residue A)
  have hdk : 4 * residue A a ^ 3 + 27 * residue A b ^ 2 ≠ 0 := hg.disc_ne_zero (residue A)
  rcases MapsOfACurve.eq_zero_or_some φ with rfl | ⟨U, V, h, rfl⟩
  · exact ⟨∅, 0, fun x₀ y₀ hy hy0K _ _ => by rw [map_zero, map_zero]⟩
  · by_cases hU : U ∈ gaussSubring A
    · -- the reduced point has coordinates; of degree zero it is a constant point of order two
      obtain ⟨g, q, hq, e⟩ := (mem_gaussSubring A).mp hU
      have hVm : V ∈ gaussSubring A := ordinate_memG A f hK h hU
      obtain ⟨hns, er⟩ := redTw_some_of_mem A hg f hf rfl rfl hK hk h ⟨U, hU⟩ ⟨V, hVm⟩ rfl rfl
      rw [er] at h0
      obtain ⟨c, hc, hV0⟩ := MapsOfACurve.eq_of_uDeg_eq_zero hf3 hns h0
      have hns' := MapsOfACurve.nonsingular_congr hns hc hV0
      refine ⟨(rho A q).roots.toFinset,
        if hT : (short (residue A a) (residue A b)).Nonsingular c 0 then
          WeierstrassCurve.Affine.Point.some c 0 hT else 0, ?_⟩
      intro x₀ y₀ hy hy0K hy0 hx
      have hqx : (rho A q).eval (residue A x₀) ≠ 0 := fun h0' =>
        hx (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h0'))
      have hyk := sq_residue A hK hk hy
      rw [red_val_of_loc A hg f hf rfl rfl hK hk h2K hdK h2k hdk x₀ y₀ hy hy0K hyk hy0 h
        ⟨g, q, hqx, e⟩, er, point_some_congr hns hns' hc hV0]
      obtain ⟨h', ev⟩ := MapsOfACurve.valTw_const h2k hdk fk hns' hyk hy0
      rw [ev, dite_eq_left h']
    · -- the abscissa is outside the Gauss ring: its inverse is in it, with reduction zero
      have hinv : U⁻¹ ∈ gaussSubring A := ((gaussSubring A).mem_or_inv_mem U).resolve_left hU
      obtain ⟨g, q, hq, e⟩ := (mem_gaussSubring A).mp hinv
      have hU0 : U ≠ 0 := fun e0 => hU (by rw [e0]; exact (gaussSubring A).zero_mem)
      have e' : U * iota A g = iota A q := by
        rw [← e, ← mul_assoc, mul_inv_cancel₀ hU0, one_mul]
      have hg0 : rho A g = 0 := by
        by_contra hgne
        exact hU ((mem_gaussSubring A).mpr ⟨q, g, hgne, e'⟩)
      refine ⟨(rho A q).roots.toFinset, 0, ?_⟩
      intro x₀ y₀ hy hy0K hy0 hx
      have hqx : (rho A q).eval (residue A x₀) ≠ 0 := fun h0' =>
        hx (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h0'))
      have hyk := sq_residue A hK hk hy
      exact (red_val_of_pole A hg f hf rfl rfl hK hk h2K hdK h2k hdk x₀ y₀ hy hy0K hyk hy0 h g q
        hqx (by rw [hg0, eval_zero]) e').1

end General

/-! ### D. DK5, first half: the degree of `m•ι` -/

/-- The degree of `m•ι` is `m²`. -/
theorem uDeg_zsmul_idTw {F : Type*} [Field F] [DecidableEq (RatFunc F)] {a b : F} (h2 : (2 : F) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (m : ℤ) :
    (uDeg a b (X ^ 3 + C a * X + C b) (m • idTw h2 hd) : ℤ) = m ^ 2 := by
  have hpar : ∀ P Q : (twist a b (X ^ 3 + C a * X + C b)).Point,
      (uDeg a b (X ^ 3 + C a * X + C b) (P + Q) : ℤ) +
          (uDeg a b (X ^ 3 + C a * X + C b) (P - Q) : ℤ) =
        2 * (uDeg a b (X ^ 3 + C a * X + C b) P : ℤ) +
          2 * (uDeg a b (X ^ 3 + C a * X + C b) Q : ℤ) := by
    intro P Q
    exact_mod_cast parallelogram a b (X ^ 3 + C a * X + C b) (MapsOfACurve.asDisc_ne h2 hd)
      (monic_cubic_poly a b).ne_zero P Q
  have h := ReductionSqueeze.quad_two (fun P => (uDeg a b (X ^ 3 + C a * X + C b) P : ℤ)) hpar
    (idTw h2 hd) (idTw h2 hd) m 0
  simp only [zero_zsmul, add_zero] at h
  rw [h, uDeg_idTw]
  push_cast
  ring

/-- The reduction of `m•ι` has degree `m²`, for a good pair over any valuation ring and every integer `m`. -/
theorem uDeg_redTw_zsmul_idTw {K : Type*} [Field K] (A : ValuationSubring K)
    [DecidableEq (RatFunc K)] [DecidableEq (RatFunc (ResidueField A))] {a b : A} (hg : Good A a b)
    {aK bK : K} (ha : (a : K) = aK) (hb : (b : K) = bK) (m : ℤ) :
    (uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) ha hb (cubicA_map_subtype_sp A ha hb)
        (cubicA_map_residue A a b)
        (m • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb))) : ℤ) = m ^ 2 := by
  rw [map_zsmul, redTw_idTw A hg ha hb, uDeg_zsmul_idTw]

/-! ### E. DK3, DK5: the values of the point of a map; the map back -/

section Back

variable {L₁ L₂ : PeriodPair} {lam : ℂ} {n : ℕ}

/-- **DK5, the map back.** `n/λ` is a map of the second lattice to the first, with the same `n`. -/
theorem _root_.Aperanton.WeierstrassIsogeny.IsMap.back (H : IsMap L₁ L₂ lam n) :
    IsMap L₂ L₁ ((n : ℂ) / lam) n where
  ne := div_ne_zero (Nat.cast_ne_zero.mpr H.pos.ne') H.ne
  pos := H.pos
  map := fun z hz => by
    have h := H.dual (z / lam) (by rw [mul_div_cancel₀ z H.ne]; exact hz)
    have e : (n : ℂ) / lam * z = (n : ℂ) * (z / lam) := by ring
    rw [e]
    exact h
  dual := fun s hs => by
    have h := H.map _ hs
    have e : lam * ((n : ℂ) / lam * s) = (n : ℂ) * s := by
      rw [← mul_assoc, mul_div_cancel₀ _ H.ne]
    rwa [e] at h

open Classical in
/-- The point on the twist of `TwistDegree` is the cast of the point of section 40: two lattices. -/
lemma pointT_eq_castHom₂ (H : IsMap L₁ L₂ lam n) :
    H.pointT = castHom (twistL_eq_twist L₁ L₂) H.point := by
  obtain ⟨h', e⟩ := castHom_some (twistL_eq_twist L₁ L₂) H.nonsingular_point
  have e' : castHom (twistL_eq_twist L₁ L₂) H.point =
      WeierstrassCurve.Affine.Point.some _ _ h' := e
  rw [e']
  rfl

open Classical in
/-- **DK3, the values of the point of a map, on the twist of `TwistDegree`.** For `2z ∉ Λ₁` the value of
`H.pointT` at `(℘₁(z), ℘₁′(z)/2)` is the point of `λz`. -/
theorem valTw_pointT (H : IsMap L₁ L₂ lam n) {z : ℂ} (hz : 2 * z ∉ L₁.lattice) :
    valTw two_ne_zero (disc_ne_zero L₂) (cubicL L₁) (sq_half_deriv L₁ (notMem_of_two_mul L₁ hz))
      (half_deriv_ne_zero L₁ hz) H.pointT = ptL L₂ (lam * z) := by
  rw [← H.valueAt_point hz, pointT_eq_castHom₂ H]
  obtain ⟨h₂, e₂⟩ := castHom_some (twistL_eq_twist L₁ L₂) H.nonsingular_point
  have e₂' : castHom (twistL_eq_twist L₁ L₂) H.point =
      WeierstrassCurve.Affine.Point.some _ _ h₂ := e₂
  rw [e₂']
  obtain ⟨h₃, e₃⟩ := castHom_some
    (EvaluationValuation.curveK_eq_twist (x₀ := ℘[L₁] z) (aL L₂) (bL L₂) (cubicL L₁)).symm h₂
  show EvaluationValuation.evalAt two_ne_zero (disc_ne_zero L₂) (cubicL L₁)
    (sq_half_deriv L₁ (notMem_of_two_mul L₁ hz)) (half_deriv_ne_zero L₁ hz)
    (castHom (EvaluationValuation.curveK_eq_twist (x₀ := ℘[L₁] z) (aL L₂) (bL L₂)
      (cubicL L₁)).symm (WeierstrassCurve.Affine.Point.some _ _ h₂)) = _
  rw [e₃]
  rfl

open Classical in
/-- **DK5, the composite with the map back** is `n•ι`, `ι` the identity point of the first curve. -/
theorem compRight_back (H : IsMap L₁ L₂ lam n) :
    compRight two_ne_zero (disc_ne_zero L₁) (cubicL_ne_zero L₁) H.uDeg_pointT_pos H.back.pointT =
      ((n : ℤ) • idTw two_ne_zero (disc_ne_zero L₁) :
        (twist (aL L₁) (bL L₁) (X ^ 3 + C (aL L₁) * X + C (bL L₁))).Point) := by
  have H'' := H.comp H.back
  rw [H.compRight_pointT H.back H'']
  have h := IsMap.pointC_eq_of_eq (isMap_one L₁) H'' (n : ℤ) 0 (by
    rw [div_mul_cancel₀ _ H.ne]
    push_cast
    ring)
  rw [pointC_one, zero_zsmul, add_zero] at h
  exact h

end Back

/-! ### F. DK4, DK6, DK7, DK8: the reduction of the point of a map of two lattices -/

section Reduction

variable (A : ValuationSubring ℂ)

open Classical in
/-- The ordinate of the point of `z` is in `A` when its abscissa is. -/
lemma half_deriv_mem {a b : A} (L : PeriodPair) (ha : (a : ℂ) = aL L) (hb : (b : ℂ) = bL L) {z : ℂ}
    (hz : z ∉ L.lattice) (hxm : ℘[L] z ∈ A) : ℘'[L] z / 2 ∈ A := by
  apply mem_of_sq_mem A
  rw [(equation_short _ _ _ _).mp (nonsingular_pt L hz).1, ← ha, ← hb]
  exact add_mem (add_mem (pow_mem hxm 3) (mul_mem a.2 hxm)) b.2

open Classical in
/-- A point of `z` whose reduction has coordinates: `z` is off the lattice, `℘(z)` and `℘′(z)/2` are in `A`,
and their residues are those coordinates. -/
lemma coords_of_redSp_ptL {a b : A} (hg : Good A a b) (L : PeriodPair) (ha : (a : ℂ) = aL L)
    (hb : (b : ℂ) = bL L) {z : ℂ} {xq yq : ResidueField A}
    (hq : (short (residue A a) (residue A b)).Nonsingular xq yq)
    (e : redSp A hg ha hb (ptL L z) = WeierstrassCurve.Affine.Point.some xq yq hq) :
    ∃ (_ : z ∉ L.lattice) (hxm : ℘[L] z ∈ A) (hym : ℘'[L] z / 2 ∈ A),
      residue A ⟨℘[L] z, hxm⟩ = xq ∧ residue A ⟨℘'[L] z / 2, hym⟩ = yq := by
  have hz : z ∉ L.lattice := by
    intro hz
    rw [ptL_of_mem L hz, map_zero] at e
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ e.symm
  rw [ptL_of_notMem L hz] at e
  have hxm : ℘[L] z ∈ A := by
    by_contra hx
    rw [redSp_some_of_notMem A hg ha hb _ hx] at e
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ e.symm
  have hym := half_deriv_mem A L ha hb hz hxm
  obtain ⟨h', e'⟩ := redSp_some_of_mem A hg ha hb (nonsingular_pt L hz) ⟨℘[L] z, hxm⟩
    ⟨℘'[L] z / 2, hym⟩ rfl rfl
  rw [e', WeierstrassCurve.Affine.Point.some.injEq] at e
  exact ⟨hz, hxm, hym, e.1, e.2⟩

/-- An ordinate whose residue is not zero is not at a point of order two. -/
lemma two_mul_notMem_of_residue_ne_zero (L : PeriodPair) {z : ℂ} (hym : ℘'[L] z / 2 ∈ A)
    (hy0 : residue A (⟨℘'[L] z / 2, hym⟩ : A) ≠ 0) : 2 * z ∉ L.lattice := by
  intro h2
  apply hy0
  have hd := derivWeierstrassP_eq_zero_of_two_mul_mem L h2
  have h0y : (⟨℘'[L] z / 2, hym⟩ : A) = 0 := Subtype.ext (by
    show ℘'[L] z / 2 = 0
    rw [hd, zero_div])
  rw [h0y, map_zero]

variable [IsAlgClosed (ResidueField A)] {a₁ b₁ a₂ b₂ : A}

open Classical in
/-- **DK4, positivity.** The reduction of the point of a map of two lattices has positive degree. -/
theorem uDeg_redTw_pointT_pos (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam : ℂ} {n : ℕ} (H : IsMap L₁ L₂ lam n) :
    0 < uDeg (residue A a₂) (residue A b₂) (X ^ 3 + C (residue A a₁) * X + C (residue A b₁))
      (redTw A hg₂ (cubicA A a₁ b₁) (monic_cubicA A a₁ b₁) ha₂ hb₂
        (cubicA_map_subtype_sp A ha₁ hb₁) (cubicA_map_residue A a₁ b₁) H.pointT) := by
  by_contra hnot
  have h0 := Nat.eq_zero_of_not_pos hnot
  obtain ⟨S, T, hST⟩ := exists_const_of_uDeg_redTw_eq_zero A hg₂ (cubicA A a₁ b₁)
    (monic_cubicA A a₁ b₁) ha₂ hb₂ (cubicA_map_subtype_sp A ha₁ hb₁) (cubicA_map_residue A a₁ b₁)
    (MapsOfACurve.natDegree_cub _ _) two_ne_zero (disc_ne_zero L₂) H.pointT h0
  -- the additive map `z ↦ red (point of λz)`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ →+ (short (residue A a₂) (residue A b₂)).Point,
      ∀ z, ψ z = redSp A hg₂ ha₂ hb₂ (ptL L₂ (lam * z)) :=
    ⟨(redSp A hg₂ ha₂ hb₂).comp ((ptHom L₂).comp (AddMonoidHom.mulLeft lam)), fun z => rfl⟩
  -- it is `T` where the point of `z` reduces to a generic point
  have hA : ∀ z, MapsOfACurve.IsGeneric (residue A a₁) (residue A b₁) S
      (redSp A hg₁ ha₁ hb₁ (ptL L₁ z)) → ψ z = T := by
    rintro z ⟨xq, yq, hq, e, hyq, hxq⟩
    obtain ⟨hz, hxm, hym, ex, ey⟩ := coords_of_redSp_ptL A hg₁ L₁ ha₁ hb₁ hq e
    have hy0 : residue A (⟨℘'[L₁] z / 2, hym⟩ : A) ≠ 0 := by
      rw [ey]
      exact hyq
    have hx : residue A (⟨℘[L₁] z, hxm⟩ : A) ∉ S := by
      rw [ex]
      exact hxq
    have h2z := two_mul_notMem_of_residue_ne_zero A L₁ hym hy0
    have h := hST ⟨℘[L₁] z, hxm⟩ ⟨℘'[L₁] z / 2, hym⟩ (sq_half_deriv L₁ hz)
      (half_deriv_ne_zero L₁ h2z) hy0 hx
    rw [hψ]
    exact (congrArg (fun P => redSp A hg₂ ha₂ hb₂ P) (valTw_pointT H h2z)).symm.trans h
  -- so it is zero everywhere
  have hB : ∀ z : ℂ, ψ z = 0 := by
    intro z
    obtain ⟨Q, hQ, hL⟩ := MapsOfACurve.exists_generic (hg₁.two_ne_zero (residue A))
      (hg₁.disc_ne_zero (residue A)) S {redSp A hg₁ ha₁ hb₁ (ptL L₁ z)}
    obtain ⟨P', hP'⟩ := redSp_surjective A hg₁ ha₁ hb₁ Q
    obtain ⟨z', rfl⟩ := ptL_surjective L₁ P'
    have h1 : ψ z' = T := hA z' (by rw [hP']; exact hQ)
    have h2 : ψ (z + z') = T := hA (z + z') (by
      rw [ptL_add, map_add, hP']
      exact (hL _ (Finset.mem_singleton_self _)).2)
    have h3 : ψ (z + z') = ψ z + ψ z' := map_add ψ z z'
    rw [h1, h2] at h3
    have h4 : ψ z + T = 0 + T := by
      rw [zero_add]
      exact h3.symm
    exact add_right_cancel h4
  -- and a point of the second curve does not reduce to zero
  obtain ⟨Q₂, hQ₂, -⟩ := MapsOfACurve.exists_generic (hg₂.two_ne_zero (residue A))
    (hg₂.disc_ne_zero (residue A)) ∅ ∅
  obtain ⟨x, y, hq, rfl, -, -⟩ := hQ₂
  obtain ⟨P₂, hP₂⟩ := redSp_surjective A hg₂ ha₂ hb₂ (WeierstrassCurve.Affine.Point.some x y hq)
  obtain ⟨w, rfl⟩ := ptL_surjective L₂ P₂
  have hw := hB (w / lam)
  rw [hψ, mul_div_cancel₀ w H.ne, hP₂] at hw
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ hw

open Classical in
/-- **DK6, the theorem.** The reduction keeps the degree of the point of a map of two lattices. -/
theorem uDeg_redTw_pointT (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam : ℂ} {n : ℕ} (H : IsMap L₁ L₂ lam n) :
    uDeg (residue A a₂) (residue A b₂) (X ^ 3 + C (residue A a₁) * X + C (residue A b₁))
        (redTw A hg₂ (cubicA A a₁ b₁) (monic_cubicA A a₁ b₁) ha₂ hb₂
          (cubicA_map_subtype_sp A ha₁ hb₁) (cubicA_map_residue A a₁ b₁) H.pointT) =
      uDeg (aL L₂) (bL L₂) (cubicL L₁) H.pointT := by
  have hpos := uDeg_redTw_pointT_pos A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H
  have hn : 0 < n := H.pos
  -- the composite with the map back is `n•ι`
  have hc : compRight (two_ne_zero_coe A hg₁) (disc_ne_zero_sp A hg₁ ha₁ hb₁)
      (map_subtype_ne_zero A (monic_cubicA A a₁ b₁) (cubicA_map_subtype_sp A ha₁ hb₁))
      H.uDeg_pointT_pos H.back.pointT =
      ((n : ℤ) • idTw (two_ne_zero_coe A hg₁) (disc_ne_zero_sp A hg₁ ha₁ hb₁)) := compRight_back H
  -- RM: the degrees of the reductions multiply
  have hRM := uDeg_redTw_compRight A hg₂ hg₁ (cubicA A a₁ b₁) (monic_cubicA A a₁ b₁) ha₂ hb₂ ha₁
    hb₁ (cubicA_map_subtype_sp A ha₁ hb₁) (cubicA_map_residue A a₁ b₁) H.pointT
    H.uDeg_pointT_pos hpos H.back.pointT
  have hred := Nat.cast_injective (R := ℤ)
    ((uDeg_redTw_zsmul_idTw A hg₁ ha₁ hb₁ (n : ℤ)).trans (Nat.cast_pow n 2).symm)
  rw [hc, hred] at hRM
  -- the degrees multiply, before the reduction
  have hup := uDeg_compRight (two_ne_zero_coe A hg₁) (disc_ne_zero_sp A hg₁ ha₁ hb₁)
    (map_subtype_ne_zero A (monic_cubicA A a₁ b₁) (cubicA_map_subtype_sp A ha₁ hb₁))
    H.uDeg_pointT_pos H.back.pointT
  have hup2 := Nat.cast_injective (R := ℤ)
    ((uDeg_zsmul_idTw (two_ne_zero_coe A hg₁) (disc_ne_zero_sp A hg₁ ha₁ hb₁) (n : ℤ)).trans
      (Nat.cast_pow n 2).symm)
  rw [hc, hup2] at hup
  exact eq_of_le_of_mul_eq
    (uDeg_redTw_le A hg₂ (cubicA A a₁ b₁) (monic_cubicA A a₁ b₁) ha₂ hb₂
      (cubicA_map_subtype_sp A ha₁ hb₁) (cubicA_map_residue A a₁ b₁) H.pointT)
    (uDeg_redTw_le A hg₁ (cubicA A a₂ b₂) (monic_cubicA A a₂ b₂) ha₁ hb₁
      (cubicA_map_subtype_sp A ha₂ hb₂) (cubicA_map_residue A a₂ b₂) H.back.pointT)
    (hRM.symm.trans hup) (by have h := pow_pos hn 2; rw [hup] at h; exact h)

open Classical in
/-- **DK7, the values after the reduction.** If the point of `z` reduces to a point `(x̃, ỹ)` with `ỹ ≠ 0`, the
reduction of the point of `λz` is the value of the reduction of `H.pointT` at `(x̃, ỹ)`. -/
theorem redSp_ptL_mul (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam : ℂ} {n : ℕ} (H : IsMap L₁ L₂ lam n) {z : ℂ}
    {xq yq : ResidueField A} (hq : (short (residue A a₁) (residue A b₁)).Nonsingular xq yq)
    (e : redSp A hg₁ ha₁ hb₁ (ptL L₁ z) = WeierstrassCurve.Affine.Point.some xq yq hq)
    (hyq : yq ≠ 0) :
    redSp A hg₂ ha₂ hb₂ (ptL L₂ (lam * z)) =
      valTw (hg₂.two_ne_zero (residue A)) (hg₂.disc_ne_zero (residue A))
        (X ^ 3 + C (residue A a₁) * X + C (residue A b₁)) (MapsOfACurve.sq_eq_eval hq) hyq
        (redTw A hg₂ (cubicA A a₁ b₁) (monic_cubicA A a₁ b₁) ha₂ hb₂
          (cubicA_map_subtype_sp A ha₁ hb₁) (cubicA_map_residue A a₁ b₁) H.pointT) := by
  obtain ⟨hz, hxm, hym, rfl, rfl⟩ := coords_of_redSp_ptL A hg₁ L₁ ha₁ hb₁ hq e
  have h2z := two_mul_notMem_of_residue_ne_zero A L₁ hym hyq
  have hV5 := red_val_eq_val_redTw A hg₂ (cubicA A a₁ b₁) (monic_cubicA A a₁ b₁) ha₂ hb₂
    (cubicA_map_subtype_sp A ha₁ hb₁) (cubicA_map_residue A a₁ b₁) two_ne_zero (disc_ne_zero L₂)
    (hg₂.two_ne_zero (residue A)) (hg₂.disc_ne_zero (residue A)) ⟨℘[L₁] z, hxm⟩
    ⟨℘'[L₁] z / 2, hym⟩ (sq_half_deriv L₁ hz) (half_deriv_ne_zero L₁ h2z)
    (MapsOfACurve.sq_eq_eval hq) hyq H.pointT H.uDeg_pointT_pos
    (uDeg_redTw_pointT A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H)
  exact (congrArg (fun P => redSp A hg₂ ha₂ hb₂ P) (valTw_pointT H h2z)).symm.trans hV5

open Classical in
/-- **DK8, the kernel of the reduction.** If the point of `z` reduces to zero, the point of `λz` reduces to
zero. -/
theorem redSp_ptL_mul_eq_zero (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam : ℂ} {n : ℕ} (H : IsMap L₁ L₂ lam n) {z : ℂ}
    (e : redSp A hg₁ ha₁ hb₁ (ptL L₁ z) = 0) : redSp A hg₂ ha₂ hb₂ (ptL L₂ (lam * z)) = 0 := by
  by_cases hz : z ∈ L₁.lattice
  · rw [ptL_of_mem L₂ (H.map z hz), map_zero]
  · rw [ptL_of_notMem L₁ hz] at e
    -- the abscissa is outside `A`
    have hxn : ℘[L₁] z ∉ A := by
      intro hxm
      have hym := half_deriv_mem A L₁ ha₁ hb₁ hz hxm
      obtain ⟨h', e'⟩ := redSp_some_of_mem A hg₁ ha₁ hb₁ (nonsingular_pt L₁ hz) ⟨℘[L₁] z, hxm⟩
        ⟨℘'[L₁] z / 2, hym⟩ rfl rfl
      rw [e'] at e
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ e
    -- so the ordinate is not zero
    have hy0 : ℘'[L₁] z / 2 ≠ 0 := by
      intro h0
      have hy := (equation_short _ _ _ _).mp (nonsingular_pt L₁ hz).1
      rw [h0, ← ha₁, ← hb₁] at hy
      exact cubic_ne_zero_of_notMem A hxn (by rw [← hy]; exact zero_pow two_ne_zero)
    have h2z : 2 * z ∉ L₁.lattice := fun h2 =>
      hy0 (by rw [derivWeierstrassP_eq_zero_of_two_mul_mem L₁ h2, zero_div])
    -- the pole at infinity of the abscissa of the point of the map
    have eu : xP L₁ L₂ lam n / EvaluationValuation.emb (cubicL L₁) = uR L₁ L₂ lam n := by
      unfold xP
      exact mul_div_cancel_right₀ _
        ((map_ne_zero_iff _ EvaluationValuation.emb_injective).mpr (cubicL_ne_zero L₁))
    have hpole : (uRep (aL L₂) (bL L₂) (X ^ 3 + C (aL L₁) * X + C (bL L₁)) H.pointT 1).natDegree <
        (uRep (aL L₂) (bL L₂) (X ^ 3 + C (aL L₁) * X + C (bL L₁)) H.pointT 0).natDegree := by
      show (xP L₁ L₂ lam n / EvaluationValuation.emb (cubicL L₁)).denom.natDegree <
        (xP L₁ L₂ lam n / EvaluationValuation.emb (cubicL L₁)).num.natDegree
      rw [eu]
      exact natDegree_denom_uR_lt L₁ L₂ H.ne n
    have hV6 := red_val_eq_zero_of_notMem A hg₂ (cubicA A a₁ b₁) (monic_cubicA A a₁ b₁) ha₂ hb₂
      (cubicA_map_subtype_sp A ha₁ hb₁) (cubicA_map_residue A a₁ b₁) two_ne_zero
      (disc_ne_zero L₂) hxn (sq_half_deriv L₁ hz) (half_deriv_ne_zero L₁ h2z) H.pointT
      (uDeg_redTw_pointT A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H) hpole
    exact (congrArg (fun P => redSp A hg₂ ha₂ hb₂ P) (valTw_pointT H h2z)).symm.trans hV6

end Reduction

end

end Aperanton.ReductionOfLatticeMaps
