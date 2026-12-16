/-
  Aperanton/CMPointReduction.lean -- THE POINTS OF `ℤ + ℤω` FOR A LATTICE WITH THE MULTIPLICATION BY
  `ω`, AND (F3): THE REDUCTION OF THE POINT OF `ω` HAS DEGREE `p`, THAT OF `ι − ω` HAS DEGREE
  `p + 1 − t`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 47 (staked alone at `4eddd26f9e`), items ZN, ZV, ZD, ZC, F3.  It stands on sections 40 to
  44 (the point of a map of lattices, its values, its degree, the composition) and on
  `ReductionSqueeze` (SQ).

  `L` a pair of periods, `ω` with `ωΛ ⊂ Λ`, `ω² − tω + p = 0`, `0 < p`, `t² < 4p`; `π` the point of
  `ω`, `ι` the identity point of `(aL L, bL L)`.
   ZN  `isMap_nat`: a natural number `m > 0` is a map of a lattice to itself with `n = m`.
   PC  `IsMap.pointC`: the point of a map of a lattice to itself, on the twist by the cubic written
       out (the same point as `IsMap.pointT`).
   ZV  `IsMap.pointC_eq_of_eq`: if `μ = m + jω` with `m, j` integers and `H : IsMap L L μ k`, then
       `H.pointC = m•ι' + j•π`, `ι'` the point of `1`; `pointC_one`: the point of `1` is `ι`.
   ZD  `uDeg_order`: for integers `m, j` with `j ≠ 0`: `uDeg (m•ι + j•π) = m² + mjt + j²p`, by the
       index of `(m + jω)Λ` in `Λ`.
   ZC  `compRight_order`: for every integer `s`:
       `compRight (s•ι − π) ((s − t)•ι + π) = (s² − st + p)•ι`.
   F3  `uDeg_redTw_order`: `A` a valuation subring of `ℂ`, `(a, b)` good with `↑a = aL L`,
       `↑b = bL L`: for all integers `m, n`: `uDeg (redTw (m•ι + n•π)) = m² + mnt + n²p`;
       `uDeg_redTw_point` (`= p` at `π`), `uDeg_redTw_one_sub_point` (`= p + 1 − t` at `ι − π`).

  Classical: `W = 0`; the claim is the build.  NOT proved here: that a valuation subring of `ℂ`
  over `p` and a lattice with `↑a = aL L`, `↑b = bL L`, `(a, b)` good, exist for a given form (the
  nodes (F1), (F2) of the page's 45.1); the Frobenius (F4).  The four-dimensional continuum gap is
  not proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.ReductionSqueeze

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
  Aperanton.ReductionSqueeze

noncomputable section

/-! ## ZN. The natural numbers -/

/-- **ZN.** A natural number `m > 0` is a map of a lattice to itself, with `n = m`. -/
theorem isMap_nat (L : PeriodPair) {m : ℕ} (hm : 0 < m) : IsMap L L (m : ℂ) m where
  ne := Nat.cast_ne_zero.mpr hm.ne'
  pos := hm
  map := fun z hz ↦ by
    rw [← nsmul_eq_mul]
    exact nsmul_mem hz m
  dual := fun s hs ↦ hs

/-! ## PC, ZV. The point of a map of a lattice to itself, and a point by its values -/

section Points

variable {L : PeriodPair} {lam : ℂ} {n : ℕ}

/-- **PC.** The point of a map of a lattice to itself, on the twist by the cubic written out. It is
`IsMap.pointT`. -/
def IsMap.pointC (H : IsMap L L lam n) :
    (twist (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L))).Point := H.pointT

lemma IsMap.uDeg_pointC (H : IsMap L L lam n) :
    uDeg (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L)) H.pointC = (kerSet L L lam n).card :=
  H.uDeg_pointT

open Classical in
/-- The point on the twist of `TwistDegree` is the cast of the point of section 40. -/
lemma IsMap.pointT_eq_castHom (H : IsMap L L lam n) :
    H.pointT = castHom (twistL_eq_twist L L) H.point := by
  obtain ⟨h', e⟩ := castHom_some (twistL_eq_twist L L) H.nonsingular_point
  have e' : castHom (twistL_eq_twist L L) H.point =
      WeierstrassCurve.Affine.Point.some _ _ h' := e
  rw [e']
  rfl

open Classical in
/-- **ZV, on the twist of section 40.** A point by its values. -/
theorem IsMap.point_eq_of_eq {ω μ : ℂ} {k : ℕ} (Hω : IsMap L L ω n) (H : IsMap L L μ k)
    (m j : ℤ) (hμ : μ = m + j * ω) :
    H.point = m • (isMap_one L).point + j • Hω.point := by
  rw [← sub_eq_zero]
  refine eq_zero_of_infinite_valueAt_eq_zero _ (infinite_image_compl_half L) fun z hz ↦ ⟨hz, ?_⟩
  rw [map_sub, map_add, map_zsmul, map_zsmul, H.valueAt_point, (isMap_one L).valueAt_point,
    Hω.valueAt_point, sub_eq_zero, hμ]
  have h1 : ptL L (((m : ℂ) + j * ω) * z) = ptHom L (m • (1 * z) + j • (ω * z)) := by
    show ptL L _ = ptL L _
    congr 1
    simp only [zsmul_eq_mul]
    ring
  rw [h1, map_add, map_zsmul, map_zsmul]
  rfl

open Classical in
/-- **ZV.** If `μ = m + jω` with `m, j` integers, the point of `μ` is `m` times the point of `1`
plus `j` times the point of `ω`. -/
theorem IsMap.pointC_eq_of_eq {ω μ : ℂ} {k : ℕ} (Hω : IsMap L L ω n) (H : IsMap L L μ k)
    (m j : ℤ) (hμ : μ = m + j * ω) :
    H.pointC = m • (isMap_one L).pointC + j • Hω.pointC := by
  show H.pointT = m • (isMap_one L).pointT + j • Hω.pointT
  rw [H.pointT_eq_castHom, (isMap_one L).pointT_eq_castHom, Hω.pointT_eq_castHom,
    Hω.point_eq_of_eq H m j hμ, map_add, map_zsmul, map_zsmul]

open Classical in
/-- The point of `1` is the identity point. -/
theorem pointC_one (L : PeriodPair) :
    (isMap_one L).pointC = idTw two_ne_zero (disc_ne_zero L) := by
  have hc : cubicL L = X ^ 3 + C (aL L) * X + C (bL L) := rfl
  have hx : xP L L 1 1 = emb (X * (X ^ 3 + C (aL L) * X + C (bL L))) := by
    unfold xP uR
    rw [ker'_one, Finset.sum_empty, add_zero, one_pow, inv_one, map_one, map_one, one_mul,
      map_mul, hc]
  have hy : yP L L 1 1 = emb ((X ^ 3 + C (aL L) * X + C (bL L)) ^ 2) := by
    unfold yP vR
    rw [ker'_one, Finset.sum_empty, add_zero, mul_one, one_pow, inv_one, map_one, map_one,
      one_mul, hc]
  have hns : (twist (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L))).Nonsingular
      (xP L L 1 1) (yP L L 1 1) := by
    rw [hx, hy]
    exact nonsingular_idTw two_ne_zero (disc_ne_zero L)
  have e : (isMap_one L).pointC = WeierstrassCurve.Affine.Point.some _ _ hns := rfl
  rw [e]
  exact point_some_congr hns (nonsingular_idTw two_ne_zero (disc_ne_zero L)) hx hy

end Points

/-! ## ZD, ZC. The order `ℤ + ℤω` -/

section Order

variable (L : PeriodPair) {ω : ℂ} (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) {t : ℤ} {p : ℕ}
  (hp : 0 < p) (hlt : t ^ 2 < 4 * (p : ℤ)) (hq : ω ^ 2 - t * ω + p = 0)

/-- The norm of `m + jω` is positive when `j ≠ 0`. -/
lemma norm_order_pos {t : ℤ} {p : ℕ} (hlt : t ^ 2 < 4 * (p : ℤ)) (m j : ℤ) (hj : j ≠ 0) :
    0 < m ^ 2 + m * j * t + j ^ 2 * p := by
  have h1 : 0 < j ^ 2 := by positivity
  have h2 : 0 < 4 * (p : ℤ) - t ^ 2 := by linarith
  nlinarith [sq_nonneg (2 * m + j * t), mul_pos h1 h2]

include hω in
/-- `m + jω` maps the lattice into itself. -/
lemma order_mul_mem (m j : ℤ) : ∀ z ∈ L.lattice, ((m : ℂ) + j * ω) * z ∈ L.lattice := by
  intro z hz
  have e : ((m : ℂ) + j * ω) * z = m • z + j • (ω * z) := by
    simp only [zsmul_eq_mul]
    ring
  rw [e]
  exact add_mem (zsmul_mem hz m) (zsmul_mem (hω z hz) j)

include hq in
/-- The equation of `m + jω`. -/
lemma order_quadratic (m j : ℤ) (h0 : 0 ≤ m ^ 2 + m * j * t + j ^ 2 * p) :
    ((m : ℂ) + j * ω) ^ 2 - ((2 * m + j * t : ℤ) : ℂ) * ((m : ℂ) + j * ω) +
      (((m ^ 2 + m * j * t + j ^ 2 * p).toNat : ℕ) : ℂ) = 0 := by
  have e : (((m ^ 2 + m * j * t + j ^ 2 * p).toNat : ℕ) : ℂ) =
      ((m ^ 2 + m * j * t + j ^ 2 * p : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  rw [e]
  push_cast
  linear_combination (j : ℂ) ^ 2 * hq

include hω hlt hq in
/-- `m + jω`, `j ≠ 0`, is a map of the lattice to itself with `n` its norm. -/
theorem isMap_order (m j : ℤ) (hj : j ≠ 0) :
    IsMap L L ((m : ℂ) + j * ω) (m ^ 2 + m * j * t + j ^ 2 * p).toNat :=
  isMap_of_quadratic L (order_mul_mem L hω m j)
    (Int.pos_iff_toNat_pos.mp (norm_order_pos hlt m j hj))
    (order_quadratic hq m j (norm_order_pos hlt m j hj).le)

open Classical in
include hlt in
/-- **ZD, the degrees before the reduction.** For `j ≠ 0`: `uDeg (m•ι + j•π) = m² + mjt + j²p`,
by the index of `(m + jω)Λ` in `Λ`. -/
theorem uDeg_order (m j : ℤ) (hj : j ≠ 0) :
    (uDeg (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L))
      (m • idTw two_ne_zero (disc_ne_zero L) +
        j • (isMap_of_quadratic L hω hp hq).pointC) : ℤ) = m ^ 2 + m * j * t + j ^ 2 * p := by
  have hN := norm_order_pos hlt m j hj
  have H := isMap_order L hω hlt hq m j hj
  have e := (isMap_of_quadratic L hω hp hq).pointC_eq_of_eq H m j rfl
  rw [pointC_one] at e
  rw [← e]
  have hlt' : (2 * m + j * t) ^ 2 < 4 * (((m ^ 2 + m * j * t + j ^ 2 * p).toNat : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hN.le]
    have h1 : 0 < j ^ 2 := by positivity
    have h2 : 0 < 4 * (p : ℤ) - t ^ 2 := by linarith
    nlinarith [mul_pos h1 h2]
  have hd := uDeg_pointT_of_quadratic L (order_mul_mem L hω m j)
    (Int.pos_iff_toNat_pos.mp hN) hlt' (order_quadratic hq m j hN.le)
  have hd' : uDeg (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L)) H.pointC =
      (m ^ 2 + m * j * t + j ^ 2 * p).toNat := hd
  rw [hd', Int.toNat_of_nonneg hN.le]

open Classical in
include hlt in
/-- **ZC, the compositions.** For every integer `s`:
`compRight (s•ι − π) ((s − t)•ι + π) = (s² − st + p)•ι`. -/
theorem compRight_order (s : ℤ)
    (h : 0 < uDeg (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L))
      (s • idTw two_ne_zero (disc_ne_zero L) - (isMap_of_quadratic L hω hp hq).pointC)) :
    compRight two_ne_zero (disc_ne_zero L) (monic_cubic_poly (aL L) (bL L)).ne_zero h
        ((s - t) • idTw two_ne_zero (disc_ne_zero L) + (isMap_of_quadratic L hω hp hq).pointC) =
      (s ^ 2 - s * t + p) • idTw two_ne_zero (disc_ne_zero L) := by
  have Hα := isMap_order L hω hlt hq s (-1) (by norm_num)
  have Hβ := isMap_order L hω hlt hq (s - t) 1 one_ne_zero
  have H'' := Hα.comp Hβ
  have eα := (isMap_of_quadratic L hω hp hq).pointC_eq_of_eq Hα s (-1) rfl
  have eβ := (isMap_of_quadratic L hω hp hq).pointC_eq_of_eq Hβ (s - t) 1 rfl
  have hprod : (((s - t : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * ω) * (((s : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * ω) =
      ((s ^ 2 - s * t + p : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ω := by
    push_cast
    linear_combination (-1 : ℂ) * hq
  have e'' := (isMap_of_quadratic L hω hp hq).pointC_eq_of_eq H'' (s ^ 2 - s * t + p) 0 hprod
  rw [pointC_one] at eα eβ e''
  rw [neg_one_zsmul, ← sub_eq_add_neg] at eα
  rw [one_zsmul] at eβ
  rw [zero_zsmul, add_zero] at e''
  have hα : 0 < uDeg (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L)) Hα.pointC := by
    rw [eα]
    exact h
  rw [compRight_congr two_ne_zero (disc_ne_zero L) (monic_cubic_poly (aL L) (bL L)).ne_zero
    eα.symm h hα, ← eβ, ← e'']
  exact Hα.compRight_pointT Hβ H''

end Order

/-! ## F3. The reduction of the point of `ω` -/

section Reduction

variable (A : ValuationSubring ℂ) {a b : A} (hg : Good A a b) (L : PeriodPair)
  (ha : (a : ℂ) = aL L) (hb : (b : ℂ) = bL L) {ω : ℂ}
  (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) {t : ℤ} {p : ℕ} (hp : 0 < p)
  (hlt : t ^ 2 < 4 * (p : ℤ)) (hq : ω ^ 2 - t * ω + p = 0)

open Classical in
include hlt in
/-- **F3.** The degree form of `ℤι + ℤπ`, `π` the point of `ω`, after the reduction. -/
theorem uDeg_redTw_order (m n : ℤ) :
    (uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) ha hb (cubicA_map_subtype_sp A ha hb)
        (cubicA_map_residue A a b)
        (m • idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb) +
          n • (isMap_of_quadratic L hω hp hq).pointC)) : ℤ) =
      m ^ 2 + m * n * t + n ^ 2 * p := by
  have hs : 0 < (|t| + 1) ^ 2 - (|t| + 1) * t := by
    nlinarith [abs_nonneg t, le_abs_self t]
  have hN1 : (uDeg (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L))
      (isMap_of_quadratic L hω hp hq).pointC : ℤ) = p := by
    have h := uDeg_pointT_of_quadratic L hω hp hlt hq
    have h' : uDeg (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L))
        (isMap_of_quadratic L hω hp hq).pointC = p := h
    rw [h']
  have hN2 : (uDeg (aL L) (bL L) (X ^ 3 + C (aL L) * X + C (bL L))
      (idTw two_ne_zero (disc_ne_zero L) + (isMap_of_quadratic L hω hp hq).pointC) : ℤ) =
      1 + t + p := by
    have h := uDeg_order L hω hp hlt hq 1 1 one_ne_zero
    rw [one_zsmul, one_zsmul] at h
    rw [h]
    ring
  exact squeeze A hg ha hb (isMap_of_quadratic L hω hp hq).pointC t p (|t| + 1)
    (by exact_mod_cast hp) hs hN1 hN2 (fun h ↦ compRight_order L hω hp hlt hq (|t| + 1) h) m n

open Classical in
include hlt in
/-- **F3, at `π`.** The reduction of the point of `ω` has degree `p`. -/
theorem uDeg_redTw_point :
    uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) ha hb (cubicA_map_subtype_sp A ha hb)
        (cubicA_map_residue A a b) (isMap_of_quadratic L hω hp hq).pointC) = p := by
  have h := uDeg_redTw_order A hg L ha hb hω hp hlt hq 0 1
  rw [zero_zsmul, zero_add, one_zsmul] at h
  have h' : (uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) ha hb (cubicA_map_subtype_sp A ha hb)
        (cubicA_map_residue A a b) (isMap_of_quadratic L hω hp hq).pointC) : ℤ) = p := by
    rw [h]
    ring
  exact_mod_cast h'

open Classical in
include hlt in
/-- **F3, at `ι − π`.** The reduction of `ι − π` has degree `p + 1 − t`. -/
theorem uDeg_redTw_one_sub_point :
    (uDeg (residue A a) (residue A b) (X ^ 3 + C (residue A a) * X + C (residue A b))
      (redTw A hg (cubicA A a b) (monic_cubicA A a b) ha hb (cubicA_map_subtype_sp A ha hb)
        (cubicA_map_residue A a b)
        (idTw (two_ne_zero_coe A hg) (disc_ne_zero_sp A hg ha hb) -
          (isMap_of_quadratic L hω hp hq).pointC)) : ℤ) = p + 1 - t := by
  have h := uDeg_redTw_order A hg L ha hb hω hp hlt hq 1 (-1)
  rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg] at h
  rw [h]
  ring

end Reduction

end

end Aperanton.WeierstrassIsogeny
