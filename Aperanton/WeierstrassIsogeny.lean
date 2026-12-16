/-
  Aperanton/WeierstrassIsogeny.lean -- A MAP OF LATTICES IS A POINT OF THE TWIST: THE POINT, ITS
  VALUES, A POINT IS ITS VALUES, AND THE POINT OF A SUM IS THE SUM OF THE POINTS.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 37 (staked alone at `1dcc31a04f`), items WI5, WI6, WI7.  It stands on WI4
  (`WeierstrassIsogenyValues`), on the addition law (`WeierstrassAddition`) and on the tree's
  value of a point of a twist at a point of the source curve (`EvaluationValuation.evalAt`).

  What is proved (`H : IsMap L₁ L₂ lam n`; `f₁` the cubic of `L₁`; `a₂`, `b₂` the coefficients of
  the curve of `L₂`).
   Z    `eq_zero_of_infinite_zeros`: a fraction regular with the value zero at infinitely many
        points is zero; `finite_notMem_evalSubring`: a fraction is regular off a finite set.
   WI5  `IsMap.twist_equation`: `(v f₁²)² = (u f₁)³ + a₂ f₁² (u f₁) + b₂ f₁³` in `ℂ(X)`;
        `IsMap.point`: the point `(u f₁, v f₁²)` of the twist of the curve of `L₂` by `f₁`;
        `IsMap.valueAt_point`: for every `z` with `2z ∉ Λ₁`, the value of the point at the point
        of `z` is the point of `lam z` -- zero when `lam z ∈ Λ₂` (`IsMap.xP_notMem`: there the
        abscissa of the point is not regular, by the pole of `℘₂`).
   WI6  `eq_zero_of_infinite_valueAt_eq_zero`: a point of the twist whose value is zero at the
        points of infinitely many abscissae is zero.
   WI7  `IsMap.point_add`: the point of `lam + mu` is the sum of the points of `lam` and `mu`;
        `IsMap.point_eq`: the point does not depend on `n`; `point_one`: the point of `1` is
        `(X f, f²)`.

  Classical (the function field of an elliptic curve and its maps): `W = 0`; the claim is the
  build.  NOT proved here: the degree of the point and the composition of two maps as a
  composition of points (the page's 37 says so).  The four-dimensional continuum gap is not
  proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.WeierstrassIsogenyValues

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

noncomputable section

/-! ## Z. Fractions and their values -/

section General

variable {K : Type*} [Field K]

/-- A finite sum of fractions of polynomials whose denominators do not vanish at `x₀`, as an
element of the ring of the fractions regular at `x₀`, with its value. -/
lemma exists_sum_div {ι : Type*} (s : Finset ι) (N D : ι → K[X]) (x₀ : K)
    (hD : ∀ p ∈ s, (D p).eval x₀ ≠ 0) :
    ∃ r : evalSubring x₀, (r : RatFunc K) = ∑ p ∈ s, emb (N p) / emb (D p) ∧
      evalG x₀ r = ∑ p ∈ s, (N p).eval x₀ / (D p).eval x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr, hv⟩ := ih fun p hp ↦ hD p (Finset.mem_insert_of_mem hp)
    have hDa := hD a (Finset.mem_insert_self a s)
    refine ⟨⟨emb (N a) / emb (D a), div_mem x₀ (N a) (D a) hDa⟩ + r, ?_, ?_⟩
    · rw [Finset.sum_insert ha, ← hr]
      rfl
    · rw [map_add, Finset.sum_insert ha, hv, evalG_div x₀ (N a) (D a) hDa]

/-- **A fraction regular with the value zero at infinitely many points is zero.** -/
theorem eq_zero_of_infinite_zeros (R : RatFunc K) {S : Set K} (hS : S.Infinite)
    (h : ∀ x ∈ S, ∃ r : evalSubring x, (r : RatFunc K) = R ∧ evalG x r = 0) : R = 0 := by
  rw [← RatFunc.num_eq_zero_iff]
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine hS.mono fun x hx ↦ ?_
  obtain ⟨r, hr, hv⟩ := h x hx
  obtain ⟨g, d, hd, e⟩ := (mem_evalSubring x).mp r.2
  have hval := evalG_apply x r hd e
  rw [hv] at hval
  have hg0 : g.eval x = 0 := by
    rcases div_eq_zero_iff.mp hval.symm with h0 | h0
    · exact h0
    · exact absurd h0 hd
  have hden : emb R.denom ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr R.denom_ne_zero
  have hR : emb R.num = R * emb R.denom := (div_eq_iff hden).mp (RatFunc.num_div_denom R)
  have key : emb (R.num * d) = emb (g * R.denom) := by
    rw [map_mul, map_mul, hR, ← e, hr]
    ring
  have key' := congrArg (Polynomial.eval x) (emb_injective key)
  rw [eval_mul, eval_mul, hg0, zero_mul] at key'
  show R.num.eval x = 0
  rcases mul_eq_zero.mp key' with h0 | h0
  · exact h0
  · exact absurd h0 hd

/-- A fraction is regular at every point that is not a root of its denominator. -/
lemma mem_evalSubring_of_denom (R : RatFunc K) {x : K} (hx : R.denom.eval x ≠ 0) :
    R ∈ evalSubring x := by
  have h := div_mem x R.num R.denom hx
  have e : emb R.num / emb R.denom = R := RatFunc.num_div_denom R
  rwa [e] at h

/-- **A fraction is regular off a finite set.** -/
theorem finite_notMem_evalSubring (R : RatFunc K) : {x : K | R ∉ evalSubring x}.Finite := by
  by_contra hinf
  have h1 : {x : K | R.denom.IsRoot x}.Infinite := by
    refine Set.Infinite.mono (fun x hx ↦ ?_) hinf
    by_contra hr
    exact hx (mem_evalSubring_of_denom R hr)
  exact R.denom_ne_zero (Polynomial.eq_zero_of_infinite_isRoot _ h1)

end General

/-- The identity of the values: the equation of the twist at a point of the source curve. -/
lemma twist_value_identity {F y V U P Q a b : ℂ} (e4 : y ^ 2 = F) (e2 : Q = y * V) (e1 : P = U)
    (e3 : Q ^ 2 = P ^ 3 + a * P + b) :
    (V * F ^ 2) ^ 2 - ((U * F) ^ 3 + a * F ^ 2 * (U * F) + b * F ^ 3) = 0 := by
  subst e4 e2 e1
  linear_combination y ^ 6 * e3

/-! ## The curve, its cubic, the twist, and the value of a point of the twist -/

/-- The cubic of the curve of a pair of periods. -/
abbrev cubicL (L : PeriodPair) : ℂ[X] := cubic (aL L) (bL L)

/-- The twist of the curve of `L₂` by the cubic of `L₁`, over `ℂ(X)`. -/
abbrev twistL (L₁ L₂ : PeriodPair) : WeierstrassCurve.Affine (RatFunc ℂ) :=
  short (emb (C (aL L₂) * cubicL L₁ ^ 2)) (emb (C (bL L₂) * cubicL L₁ ^ 3))

/-- It is the twist of `TwistDegree`. -/
theorem twistL_eq_twist (L₁ L₂ : PeriodPair) :
    twistL L₁ L₂ = Aperanton.TwistDegree.twist (aL L₂) (bL L₂) (cubicL L₁) :=
  curveK_eq_twist (x₀ := (0 : ℂ)) (aL L₂) (bL L₂) (cubicL L₁)

lemma notMem_of_two_mul (L : PeriodPair) {z : ℂ} (hz : 2 * z ∉ L.lattice) : z ∉ L.lattice := by
  intro h
  apply hz
  have h2 := add_mem h h
  rwa [← two_mul] at h2

/-- The curve equation of a pair of periods, in the cubic. -/
lemma sq_half_deriv (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    (℘'[L] z / 2) ^ 2 = (cubicL L).eval (℘[L] z) := by
  rw [eval_cubic]
  exact (equation_short _ _ _ _).mp (equation_pt L hz)

lemma half_deriv_ne_zero (L : PeriodPair) {z : ℂ} (hz : 2 * z ∉ L.lattice) :
    ℘'[L] z / 2 ≠ 0 := by
  intro h
  apply hz
  apply two_mul_mem_of_deriv_eq_zero L (notMem_of_two_mul L hz)
  rcases div_eq_zero_iff.mp h with h0 | h0
  · exact h0
  · exact absurd h0 two_ne_zero

lemma eval_cubicL_ne_zero (L : PeriodPair) {z : ℂ} (hz : 2 * z ∉ L.lattice) :
    (cubicL L).eval (℘[L] z) ≠ 0 := by
  rw [← sq_half_deriv L (notMem_of_two_mul L hz)]
  exact pow_ne_zero 2 (half_deriv_ne_zero L hz)

/-- A value at which the cubic of a pair of periods does not vanish. -/
lemma exists_eval_cubicL_ne_zero (L : PeriodPair) : ∃ x₀ : ℂ, (cubicL L).eval x₀ ≠ 0 := by
  have h : 2 * (L.ω₁ / 4) ∉ L.lattice := by
    have e : 2 * (L.ω₁ / 4) = L.ω₁ / 2 := by ring
    rw [e]
    exact L.ω₁_div_two_notMem_lattice
  exact ⟨_, eval_cubicL_ne_zero L h⟩

variable {L₁ L₂ : PeriodPair} {lam : ℂ} {n : ℕ}

open Classical in
/-- **The value of a point of the twist at the point of `z`**, for `2z ∉ Λ₁`: the tree's `evalAt`
at `(℘₁(z), ℘₁′(z)/2)`. -/
def valueAt (L₁ L₂ : PeriodPair) {z : ℂ} (hz : 2 * z ∉ L₁.lattice) :
    (twistL L₁ L₂).Point →+ (short (aL L₂) (bL L₂)).Point :=
  evalAt (x₀ := ℘[L₁] z) two_ne_zero (disc_ne_zero L₂) (cubicL L₁)
    (sq_half_deriv L₁ (notMem_of_two_mul L₁ hz)) (half_deriv_ne_zero L₁ hz)

open Classical in
/-- The value of a point whose coordinates are regular at `℘₁(z)`. -/
theorem valueAt_some {z : ℂ} (hz : 2 * z ∉ L₁.lattice) {X Y : RatFunc ℂ}
    (h : (twistL L₁ L₂).Nonsingular X Y) (X' Y' : evalSubring (℘[L₁] z)) (hX : X = X')
    (hY : Y = Y') {u v : ℂ} (hu : evalG (℘[L₁] z) X' * (℘'[L₁] z / 2)⁻¹ ^ 2 = u)
    (hv : evalG (℘[L₁] z) Y' * (℘'[L₁] z / 2)⁻¹ ^ 3 = v)
    (h' : (short (aL L₂) (bL L₂)).Nonsingular u v) :
    valueAt L₁ L₂ hz (.some X Y h) = .some u v h' :=
  evalAt_some_eq two_ne_zero (disc_ne_zero L₂) (cubicL L₁)
    (sq_half_deriv L₁ (notMem_of_two_mul L₁ hz)) (half_deriv_ne_zero L₁ hz) h X' Y' hX hY hu hv h'

open Classical in
/-- The value of a point is zero exactly when the point is zero or its abscissa is not regular. -/
theorem valueAt_eq_zero_iff {z : ℂ} (hz : 2 * z ∉ L₁.lattice) (P : (twistL L₁ L₂).Point) :
    valueAt L₁ L₂ hz P = 0 ↔
      P = 0 ∨ ∃ X Y h, P = .some X Y h ∧ X ∉ evalSubring (℘[L₁] z) :=
  evalAt_eq_zero_iff two_ne_zero (disc_ne_zero L₂) (cubicL L₁)
    (sq_half_deriv L₁ (notMem_of_two_mul L₁ hz)) (half_deriv_ne_zero L₁ hz) P

/-! ## WI5. The fractions of a map, the equation of the twist, the point and its values -/

/-- **The fraction `u` of a map.** -/
def uR (L₁ L₂ : PeriodPair) (lam : ℂ) (n : ℕ) : RatFunc ℂ :=
  emb (C (lam ^ 2)⁻¹) * (emb X + ∑ p ∈ ker' L₁ L₂ lam n,
    emb (Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) / emb (Du (eU L₁ n p)))

/-- **The fraction `v` of a map.** -/
def vR (L₁ L₂ : PeriodPair) (lam : ℂ) (n : ℕ) : RatFunc ℂ :=
  emb (C (lam ^ 3)⁻¹) * (1 + ∑ p ∈ ker' L₁ L₂ lam n,
    emb (Nv (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) / emb (Dv (eU L₁ n p)))

/-- The abscissa of the point of a map: `u f₁`. -/
def xP (L₁ L₂ : PeriodPair) (lam : ℂ) (n : ℕ) : RatFunc ℂ := uR L₁ L₂ lam n * emb (cubicL L₁)

/-- The ordinate of the point of a map: `v f₁²`. -/
def yP (L₁ L₂ : PeriodPair) (lam : ℂ) (n : ℕ) : RatFunc ℂ :=
  vR L₁ L₂ lam n * emb (cubicL L₁ ^ 2)

/-- At an abscissa that is not the value of `℘₁` at a class of the kernel other than zero, the
two coordinates are regular, with their values. -/
lemma exists_coords {x₀ : ℂ} (hx : ∀ p ∈ ker' L₁ L₂ lam n, x₀ - eU L₁ n p ≠ 0) :
    ∃ X' Y' : evalSubring x₀, xP L₁ L₂ lam n = X' ∧ yP L₁ L₂ lam n = Y' ∧
      evalG x₀ X' = uval L₁ L₂ lam n x₀ * (cubicL L₁).eval x₀ ∧
      evalG x₀ Y' = vval L₁ L₂ lam n x₀ * (cubicL L₁).eval x₀ ^ 2 := by
  obtain ⟨ru, hru, hvu⟩ := exists_sum_div (ker' L₁ L₂ lam n)
    (fun p ↦ Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) (fun p ↦ Du (eU L₁ n p)) x₀
    (fun p hp ↦ by
      show (Du (eU L₁ n p)).eval x₀ ≠ 0
      rw [eval_Du]
      exact pow_ne_zero 2 (hx p hp))
  obtain ⟨rv, hrv, hvv⟩ := exists_sum_div (ker' L₁ L₂ lam n)
    (fun p ↦ Nv (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) (fun p ↦ Dv (eU L₁ n p)) x₀
    (fun p hp ↦ by
      show (Dv (eU L₁ n p)).eval x₀ ≠ 0
      rw [eval_Dv]
      exact pow_ne_zero 3 (hx p hp))
  refine ⟨polyE x₀ (C (lam ^ 2)⁻¹) * (polyE x₀ X + ru) * polyE x₀ (cubicL L₁),
    polyE x₀ (C (lam ^ 3)⁻¹) * (1 + rv) * polyE x₀ (cubicL L₁ ^ 2), ?_, ?_, ?_, ?_⟩
  · unfold xP uR
    rw [← hru]
    rfl
  · unfold yP vR
    rw [← hrv]
    rfl
  · rw [map_mul, map_mul, map_add, evalG_polyE, evalG_polyE, evalG_polyE, hvu, eval_C, eval_X]
    rfl
  · rw [map_mul, map_mul, map_add, map_one, evalG_polyE, evalG_polyE, hvv, eval_C, eval_pow]
    rfl

namespace IsMap

variable (H : IsMap L₁ L₂ lam n)
include H

/-- **WI5, the equation of the twist**, between fractions: it holds at infinitely many values. -/
theorem twist_equation :
    yP L₁ L₂ lam n ^ 2 = xP L₁ L₂ lam n ^ 3 +
      emb (C (aL L₂) * cubicL L₁ ^ 2) * xP L₁ L₂ lam n + emb (C (bL L₂) * cubicL L₁ ^ 3) := by
  rw [← sub_eq_zero]
  have hB : {z : ℂ | lam * z ∈ L₂.lattice}.Countable := by
    have h := countable_affine L₂ lam 0 H.ne
    simpa using h
  refine eq_zero_of_infinite_zeros _ (infinite_image_compl L₁ hB) ?_
  rintro x ⟨z, hz, rfl⟩
  have hz' : lam * z ∉ L₂.lattice := hz
  obtain ⟨X', Y', hX, hY, hvX, hvY⟩ :=
    exists_coords (x₀ := ℘[L₁] z) fun p hp ↦ H.weierstrassP_ne_eU hz' hp
  refine ⟨Y' ^ 2 - (X' ^ 3 + polyE _ (C (aL L₂) * cubicL L₁ ^ 2) * X' +
    polyE _ (C (bL L₂) * cubicL L₁ ^ 3)), ?_, ?_⟩
  · rw [hX, hY]
    rfl
  · have hzl := H.notMem_lattice hz'
    have e1 := H.weierstrassP_mul_eq_uval hz'
    have e2 := H.derivWeierstrassP_mul_eq_vval hz'
    have e3 := (equation_short _ _ _ _).mp (equation_pt L₂ hz')
    have e4 := sq_half_deriv L₁ hzl
    have key := twist_value_identity (a := aL L₂) (b := bL L₂) e4 e2 e1 e3
    simp only [map_sub, map_add, map_pow, map_mul, evalG_polyE, hvX, hvY, eval_mul, eval_C,
      eval_pow]
    exact key

/-- The coordinates are a nonsingular point of the twist. -/
theorem nonsingular_point : (twistL L₁ L₂).Nonsingular (xP L₁ L₂ lam n) (yP L₁ L₂ lam n) := by
  obtain ⟨x₀, hx₀⟩ := exists_eval_cubicL_ne_zero L₁
  exact nonsingular_twist (x₀ := x₀) two_ne_zero (disc_ne_zero L₂) (cubicL L₁) hx₀
    H.twist_equation

/-- **WI5, the point of a map**: `(u f₁, v f₁²)` on the twist of the curve of `L₂` by `f₁`. -/
def point : (twistL L₁ L₂).Point :=
  WeierstrassCurve.Affine.Point.some (xP L₁ L₂ lam n) (yP L₁ L₂ lam n) H.nonsingular_point

/-- At a point of the kernel that is not a half-period, the abscissa of the point of the map is
not regular: `℘₂(lam z)` has a pole there and the cubic does not vanish. -/
theorem xP_notMem {z₀ : ℂ} (hz : 2 * z₀ ∉ L₁.lattice) (hk : lam * z₀ ∈ L₂.lattice) :
    xP L₁ L₂ lam n ∉ evalSubring (℘[L₁] z₀) := by
  intro hmem
  obtain ⟨g, d, hd, e⟩ := (mem_evalSubring (℘[L₁] z₀)).mp hmem
  have hz₀ : z₀ ∉ L₁.lattice := notMem_of_two_mul L₁ hz
  have hcont : ContinuousAt ℘[L₁] z₀ := (hasDerivAt_weierstrassP L₁ hz₀).continuousAt
  have hcd : ContinuousAt (fun z ↦ d.eval (℘[L₁] z)) z₀ :=
    (d.continuousAt (a := ℘[L₁] z₀)).comp hcont
  have hcg : ContinuousAt (fun z ↦ g.eval (℘[L₁] z)) z₀ :=
    (g.continuousAt (a := ℘[L₁] z₀)).comp hcont
  have hcf : ContinuousAt (fun z ↦ (cubicL L₁).eval (℘[L₁] z)) z₀ :=
    ((cubicL L₁).continuousAt (a := ℘[L₁] z₀)).comp hcont
  have hF0 : (cubicL L₁).eval (℘[L₁] z₀) ≠ 0 := eval_cubicL_ne_zero L₁ hz
  have ev1 : ∀ᶠ z in 𝓝[≠] z₀, lam * z ∉ L₂.lattice := eventually_ne_mul_notMem L₂ H.ne z₀
  have ev2 : ∀ᶠ z in 𝓝[≠] z₀, d.eval (℘[L₁] z) ≠ 0 :=
    (hcd.eventually_ne hd).filter_mono nhdsWithin_le_nhds
  have ev3 : ∀ᶠ z in 𝓝[≠] z₀, (cubicL L₁).eval (℘[L₁] z) ≠ 0 :=
    (hcf.eventually_ne hF0).filter_mono nhdsWithin_le_nhds
  have key : ∀ᶠ z in 𝓝[≠] z₀, g.eval (℘[L₁] z) / d.eval (℘[L₁] z) /
      (cubicL L₁).eval (℘[L₁] z) = ℘[L₂] (lam * z) := by
    filter_upwards [ev1, ev2, ev3] with z h1 h2 h3
    obtain ⟨X', Y', hX, hY, hvX, hvY⟩ :=
      exists_coords (x₀ := ℘[L₁] z) fun p hp ↦ H.weierstrassP_ne_eU h1 hp
    have e' : (X' : RatFunc ℂ) * emb d = emb g := by
      rw [← hX]
      exact e
    have hval := evalG_apply (℘[L₁] z) X' h2 e'
    rw [hvX] at hval
    rw [← hval, H.weierstrassP_mul_eq_uval h1]
    field_simp
  have hlim : Tendsto (fun z ↦ g.eval (℘[L₁] z) / d.eval (℘[L₁] z) /
      (cubicL L₁).eval (℘[L₁] z)) (𝓝[≠] z₀)
      (𝓝 (g.eval (℘[L₁] z₀) / d.eval (℘[L₁] z₀) / (cubicL L₁).eval (℘[L₁] z₀))) :=
    (((hcg.tendsto.div hcd.tendsto hd).div hcf.tendsto hF0)).mono_left nhdsWithin_le_nhds
  have hlimP : Tendsto (fun z ↦ ℘[L₂] (lam * z)) (𝓝[≠] z₀)
      (𝓝 (g.eval (℘[L₁] z₀) / d.eval (℘[L₁] z₀) / (cubicL L₁).eval (℘[L₁] z₀))) :=
    hlim.congr' key
  have ho : meromorphicOrderAt ℘[L₂] (lam * z₀) < 0 := by
    rw [L₂.order_weierstrassP (lam * z₀) hk]
    decide
  have hp := tendsto_cobounded_of_meromorphicOrderAt_neg ho
  have hm : Tendsto (fun z : ℂ ↦ lam * z) (𝓝[≠] z₀) (𝓝[≠] (lam * z₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.mul continuous_id).tendsto z₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun h ↦ hu (mul_left_cancel₀ H.ne h)
  exact hlimP.not_tendsto (Metric.disjoint_nhds_cobounded _) (hp.comp hm)

/-- **WI5, the values of the point of a map.** For every `z` with `2z ∉ Λ₁`, the value of the
point at the point of `z` is the point of `lam z`. -/
theorem valueAt_point {z : ℂ} (hz : 2 * z ∉ L₁.lattice) :
    valueAt L₁ L₂ hz H.point = ptL L₂ (lam * z) := by
  by_cases hk : lam * z ∈ L₂.lattice
  · rw [ptL_of_mem L₂ hk, valueAt_eq_zero_iff]
    exact Or.inr ⟨_, _, H.nonsingular_point, rfl, H.xP_notMem hz hk⟩
  · obtain ⟨X', Y', hX, hY, hvX, hvY⟩ :=
      exists_coords (x₀ := ℘[L₁] z) fun p hp ↦ H.weierstrassP_ne_eU hk hp
    have hy0 := half_deriv_ne_zero L₁ hz
    have hd0 : ℘'[L₁] z ≠ 0 := fun h0 ↦ hy0 (by rw [h0, zero_div])
    have e4 := sq_half_deriv L₁ (notMem_of_two_mul L₁ hz)
    rw [ptL_of_notMem L₂ hk]
    refine valueAt_some hz H.nonsingular_point X' Y' hX hY ?_ ?_ _
    · rw [hvX, ← e4, H.weierstrassP_mul_eq_uval hk]
      field_simp
    · rw [hvY, ← e4, H.derivWeierstrassP_mul_eq_vval hk]
      field_simp

end IsMap

/-! ## WI6. A point is its values -/

/-- **WI6.** A point of the twist whose value is zero at the points of infinitely many abscissae
is zero. -/
theorem eq_zero_of_infinite_valueAt_eq_zero (P : (twistL L₁ L₂).Point) {T : Set ℂ}
    (hT : (℘[L₁] '' T).Infinite)
    (h : ∀ z ∈ T, ∃ hz : 2 * z ∉ L₁.lattice, valueAt L₁ L₂ hz P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some X Y hP =>
    exfalso
    apply hT
    refine (finite_notMem_evalSubring X).subset ?_
    rintro x ⟨z, hzT, rfl⟩
    obtain ⟨hz, h0⟩ := h z hzT
    rcases (valueAt_eq_zero_iff hz _).mp h0 with h1 | ⟨X', Y', h', e, hX'⟩
    · exact absurd h1 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    · injection e with e1 e2
      show X ∉ evalSubring (℘[L₁] z)
      rw [e1]
      exact hX'

/-- The complement of the half-periods has infinitely many abscissae. -/
lemma infinite_image_compl_half (L : PeriodPair) :
    (℘[L] '' {z : ℂ | 2 * z ∈ L.lattice}ᶜ).Infinite := by
  have hB : {z : ℂ | 2 * z ∈ L.lattice}.Countable := by
    have h := countable_affine L 2 0 two_ne_zero
    simpa using h
  exact infinite_image_compl L hB

/-! ## WI7. The point of a sum; the point does not depend on `n`; the point of `1` -/

open Classical in
/-- **WI7.** The point of `lam + mu` is the sum of the points of `lam` and `mu`. -/
theorem IsMap.point_add {mu : ℂ} {m k : ℕ} (H : IsMap L₁ L₂ lam n) (H' : IsMap L₁ L₂ mu m)
    (H'' : IsMap L₁ L₂ (lam + mu) k) : H''.point = H.point + H'.point := by
  rw [← sub_eq_zero]
  refine eq_zero_of_infinite_valueAt_eq_zero _ (infinite_image_compl_half L₁) fun z hz ↦ ⟨hz, ?_⟩
  rw [map_sub, map_add, H''.valueAt_point, H.valueAt_point, H'.valueAt_point, add_mul, ptL_add,
    sub_self]

open Classical in
/-- The point of a map does not depend on `n`. -/
theorem IsMap.point_eq {m : ℕ} (H : IsMap L₁ L₂ lam n) (H' : IsMap L₁ L₂ lam m) :
    H.point = H'.point := by
  rw [← sub_eq_zero]
  refine eq_zero_of_infinite_valueAt_eq_zero _ (infinite_image_compl_half L₁) fun z hz ↦ ⟨hz, ?_⟩
  rw [map_sub, H.valueAt_point, H'.valueAt_point, sub_self]

/-- The identity is a map of a lattice to itself. -/
theorem isMap_one (L : PeriodPair) : IsMap L L 1 1 where
  ne := one_ne_zero
  pos := Nat.one_pos
  map := fun z hz ↦ by rwa [one_mul]
  dual := fun s hs ↦ by
    rw [Nat.cast_one]
    exact hs

lemma ker'_one (L : PeriodPair) : ker' L L 1 1 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  have hp0 : p = (⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩) := Subsingleton.elim _ _
  apply (mem_ker'.mp hp).2
  rw [hp0, rep_zero L Nat.one_pos]
  exact zero_mem _

/-- **WI7, the point of `1`** is the identity point `(X f, f²)`. -/
theorem point_one (L : PeriodPair)
    (h : (twistL L L).Nonsingular (emb (X * cubicL L)) (emb (cubicL L ^ 2))) :
    (isMap_one L).point = WeierstrassCurve.Affine.Point.some _ _ h := by
  unfold IsMap.point
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · unfold xP uR
    rw [ker'_one, Finset.sum_empty, add_zero, one_pow, inv_one, map_one, map_one, one_mul,
      map_mul]
  · unfold yP vR
    rw [ker'_one, Finset.sum_empty, add_zero, mul_one, one_pow, inv_one, map_one, map_one,
      one_mul]

end

end Aperanton.WeierstrassIsogeny
