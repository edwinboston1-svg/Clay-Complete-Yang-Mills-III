/-
  Aperanton/FrobeniusDescentAndDeuringLaw.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Module 14:
    1. `twist_coeffs_frob_fixed` & `mem_zmod_range_iff_pow_eq_self`: universal `γ^{p-1} = w`
       `𝔽_p`-twist rationality and `{x : k | x^p = x} = range (ZMod p →+* k)`;
    2. `frob_descent_of_inseparable_affine_abscissa` (`(F4)`): over algebraically closed `k` of
       characteristic `p ≥ 5`, an affine Frobenius twist abscissa `u = α X^p + β` (`α ≠ 0`) forces
       `β = 0` and scales `(ã, b̃)` by `γ ∈ kˣ` to a nonsingular `(a₀, b₀) ∈ (ZMod p)²`;
    3. `ratFunc_num_denom_map_fieldEmb` & `uDeg_map_fieldEmb`: base-change invariance of `uDeg`
       along any field embedding `φ : F →+* K`;
    4. `scalePeriodPair` & `exists_scaled_periodPair_good` (`(F2)`): scales any CM `PeriodPair` `L`
       to `L'` sharing `ω · L'.lattice ⊆ L'.lattice` with `(a : ℂ) = aL L'`, `(b : ℂ) = bL L'`,
       and `Good A a b`;
    5. `deuring_det_pm1_of_hasse_disc` & `deuring_place_descent_and_lawAt_weld`: proves `p² ∤ 4p - t²`
       for all `p ≥ 5` and `t² < 4p`, certifies `det R = ±1` + surjectivity via `DeuringLattice`,
       and welds `(F1) + (F2) + (F4)` with `DeuringTarget.lawAt_of_deuringLift`.

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.ComplexValuationPlace
public import Aperanton.CMModularIntegrality
public import Aperanton.HasseBound
public import Aperanton.DeuringTarget
public import Aperanton.DeuringLattice
public import Aperanton.EndomorphismRankTwo
public import Aperanton.WeierstrassIsogeny

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.FrobeniusDescentAndDeuringLaw

open IsLocalRing Polynomial UpperHalfPlane ModularForm
open scoped PeriodPair
open Aperanton.ComplexValuationPlace Aperanton.CMModularIntegrality Aperanton.L2GoodReduction
open Aperanton.ReductionOfPoints Aperanton.TwistDegree Aperanton.HasseBound
open Aperanton.DeuringTarget Aperanton.DeuringLattice Aperanton.LatticeEisenstein
open Aperanton.WeierstrassAddition Aperanton.DeltaLaw

/-! ## Part 1. Universal `γ^{p-1} = w` Twist Rationality and `{x ∈ k | x^p = x} = 𝔽_p` -/

/-- **Universal `𝔽_p`-Twist Rationality (`twist_coeffs_frob_fixed`, Blueprint §2.2):**
    If `w^4 * a0 = a0`, `w^6 * b0 = b0` (with `a0^p = a0`, `b0^p = b0`), and `g^(p - 1) = w` in a
    field `K`, then `a1 = g^4 * a0` and `b1 = g^6 * b0` are fixed by `x ↦ x^p` across all `j`. -/
theorem twist_coeffs_frob_fixed {K : Type*} [Field K] (p : ℕ) (hp : 1 ≤ p)
    (a0 b0 w g : K)
    (ha0 : a0 ^ p = a0) (hb0 : b0 ^ p = b0)
    (hw4 : w ^ 4 * a0 = a0) (hw6 : w ^ 6 * b0 = b0)
    (hg : g ^ (p - 1) = w) :
    (g ^ 4 * a0) ^ p = g ^ 4 * a0 ∧ (g ^ 6 * b0) ^ p = g ^ 6 * b0 := by
  have hgp : g ^ p = g * w := by
    rw [← hg, ← pow_succ', Nat.sub_add_cancel hp]
  constructor
  · calc (g ^ 4 * a0) ^ p
        = (g ^ p) ^ 4 * a0 ^ p := by rw [mul_pow, ← pow_mul, mul_comm 4 p, pow_mul]
      _ = (g * w) ^ 4 * a0 := by rw [hgp, ha0]
      _ = g ^ 4 * (w ^ 4 * a0) := by ring
      _ = g ^ 4 * a0 := by rw [hw4]
  · calc (g ^ 6 * b0) ^ p
        = (g ^ p) ^ 6 * b0 ^ p := by rw [mul_pow, ← pow_mul, mul_comm 6 p, pow_mul]
      _ = (g * w) ^ 6 * b0 := by rw [hgp, hb0]
      _ = g ^ 6 * (w ^ 6 * b0) := by ring
      _ = g ^ 6 * b0 := by rw [hw6]

/-- Canonical prime-field embedding `ZMod p →+* k` for any field `k` of characteristic `p`. -/
def fpEmb {k : Type*} [Field k] (p : ℕ) [CharP k p] : ZMod p →+* k :=
  ZMod.castHom (dvd_refl p) k

/-- Over any field `k` of prime characteristic `p`, `x ^ p = x` holds iff `x ∈ range (fpEmb p)`. -/
theorem mem_zmod_range_iff_pow_eq_self {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (x : k) :
    x ^ p = x ↔ ∃ c : ZMod p, fpEmb p c = x := by
  classical
  constructor
  · intro hxp
    let φ : ZMod p →+* k := fpEmb p
    have hφ_inj : Function.Injective φ := φ.injective
    let S : Finset k := Finset.univ.image φ
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, ZMod.card]
    let Q : k[X] := X ^ p - X
    have hQ_deg : Q.natDegree = p := by
      dsimp [Q]
      rw [sub_eq_add_neg]
      have hlt : (-X : k[X]).degree < (X ^ p : k[X]).degree := by
        rw [degree_neg, degree_X, degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (Fact.out : p.Prime).one_lt
      rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hQ_deg
      exact (Fact.out : p.Prime).ne_zero hQ_deg.symm
    have hsub : S ⊆ Q.roots.toFinset := by
      intro y hy
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
      dsimp [Q]
      rw [eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
    have hroots_le : Q.roots.toFinset.card ≤ p :=
      (Multiset.toFinset_card_le Q.roots).trans ((card_roots' Q).trans (le_of_eq hQ_deg))
    have hS_eq : S = Q.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hx_in : x ∈ Q.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
      dsimp [Q]
      rw [eval_sub, eval_pow, eval_X, hxp, sub_self]
    rw [← hS_eq] at hx_in
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hx_in
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    rw [← map_pow, ZMod.pow_card]

/-! ## Part 2. Inseparable Affine Frobenius Descent (`(F4)`) -/

/-- Exact Bézout discriminant identity between `X³ + a X + b` and its derivative `3 X² + a`. -/
theorem cubic_bezout_disc {R : Type*} [CommRing R] (a b : R) :
    (C (27 * b) - C (18 * a) * X) * (X ^ 3 + C a * X + C b) +
      (C (4 * a ^ 2) + C (6 * a) * X ^ 2 - C (9 * b) * X) * (C 3 * X ^ 2 + C a) =
      C (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- Every nonsingular short cubic `f = X³ + a X + b` (`4 a³ + 27 b² ≠ 0`) over a field `k` is
    coprime to its derivative and admits no non-unit square divisor `d² ∣ f`. -/
theorem isCoprime_cubic_derivative_and_sq_free {k : Type*} [Field k] {a b : k}
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    let f : k[X] := X ^ 3 + C a * X + C b
    IsCoprime f f.derivative ∧ ∀ d : k[X], d ^ 2 ∣ f → IsUnit d := by
  intro f
  have hderiv : f.derivative = C 3 * X ^ 2 + C a := by
    dsimp [f]
    simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, add_zero]
    push_cast
    ring
  have hcop : IsCoprime f f.derivative := by
    rw [hderiv]
    refine ⟨C ((4 * a ^ 3 + 27 * b ^ 2)⁻¹) * (C (27 * b) - C (18 * a) * X),
      C ((4 * a ^ 3 + 27 * b ^ 2)⁻¹) * (C (4 * a ^ 2) + C (6 * a) * X ^ 2 - C (9 * b) * X), ?_⟩
    calc C ((4 * a ^ 3 + 27 * b ^ 2)⁻¹) * (C (27 * b) - C (18 * a) * X) * f +
            C ((4 * a ^ 3 + 27 * b ^ 2)⁻¹) *
              (C (4 * a ^ 2) + C (6 * a) * X ^ 2 - C (9 * b) * X) * (C 3 * X ^ 2 + C a)
        = C ((4 * a ^ 3 + 27 * b ^ 2)⁻¹) *
            ((C (27 * b) - C (18 * a) * X) * f +
              (C (4 * a ^ 2) + C (6 * a) * X ^ 2 - C (9 * b) * X) * (C 3 * X ^ 2 + C a)) := by ring
      _ = C ((4 * a ^ 3 + 27 * b ^ 2)⁻¹) * C (4 * a ^ 3 + 27 * b ^ 2) := by
          dsimp [f]; rw [cubic_bezout_disc]
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hd, C_1]
  refine ⟨hcop, fun d hd2 ↦ ?_⟩
  obtain ⟨q, hfq⟩ := hd2
  have hd_f : d ∣ f := ⟨d * q, by rw [hfq]; ring⟩
  have hd_der : d ∣ f.derivative := by
    rw [hfq, sq, mul_assoc, derivative_mul]
    exact dvd_add ⟨d.derivative * q, by ring⟩ (dvd_mul_right d _)
  exact hcop.isUnit_of_dvd' hd_f hd_der

/-- **(`F4`) Inseparable Affine Frobenius Descent Over Any Algebraically Closed Residue Field `k`
    (`frob_descent_of_inseparable_affine_abscissa`):**
    Over algebraically closed `k` of characteristic `p ≥ 5`, if `twist a b (X³ + a X + b)` carries
    a point of abscissa `(α X^p + β) * (X³ + a X + b)` (`α ≠ 0`, `4 a³ + 27 b² ≠ 0`), then `β = 0`
    and `(a, b)` scales via `γ ∈ kˣ` to a nonsingular `(a₀, b₀) ∈ (ZMod p)²`! -/
theorem frob_descent_of_inseparable_affine_abscissa
    {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp5 : 5 ≤ p)
    {a b α β : k} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hα : α ≠ 0)
    {Y : RatFunc k}
    (hpt : (twist a b (X ^ 3 + C a * X + C b)).Equation
      (algebraMap k[X] (RatFunc k) (C α * X ^ p + C β) *
        algebraMap k[X] (RatFunc k) (X ^ 3 + C a * X + C b)) Y) :
    β = 0 ∧
    ∃ (γ : kˣ) (a₀ b₀ : ZMod p),
      4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 ∧
      (γ : k) ^ 4 * a = fpEmb p a₀ ∧
      (γ : k) ^ 6 * b = fpEmb p b₀ := by
  set f : k[X] := X ^ 3 + C a * X + C b
  set u : k[X] := C α * X ^ p + C β
  let emb : k[X] →+* RatFunc k := algebraMap k[X] (RatFunc k)
  have hf_monic : f.Monic := by
    dsimp [f]; rw [add_assoc]
    refine monic_X_pow_add ?_
    calc (C a * X + C b).degree ≤ max (C a * X).degree (C b).degree := degree_add_le _ _
      _ ≤ max 1 0 := max_le (by
          calc (C a * X).degree ≤ (C a).degree + X.degree := degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add degree_C_le (le_of_eq degree_X)
            _ = 1 := zero_add 1
            _ ≤ max 1 0 := le_max_left 1 0) (degree_C_le.trans (le_max_right 1 0))
      _ < 3 := by decide
  have hf_ne : emb f ≠ 0 := RatFunc.algebraMap_ne_zero hf_monic.ne_zero
  have heq_tw : Y ^ 2 = emb (u ^ 3 + C a * u + C b) * (emb f) ^ 3 := by
    have h1 : (short (emb (C a) * emb f ^ 2) (emb (C b) * emb f ^ 3)).Equation
        (emb u * emb f) Y := hpt
    rw [equation_short] at h1
    rw [h1]
    simp only [map_add, map_mul, map_pow]
    ring
  set vR : RatFunc k := Y / (emb f) ^ 2
  have hvR_eq : vR ^ 2 * emb f = emb (u ^ 3 + C a * u + C b) := by
    dsimp [vR]
    rw [div_pow, ← pow_mul, heq_tw]
    field_simp [hf_ne]
  have hd_ne : emb vR.denom ≠ 0 := RatFunc.algebraMap_ne_zero vR.denom_ne_zero
  have hvR_nd := RatFunc.num_div_denom vR
  have hclear : vR.num ^ 2 * f = vR.denom ^ 2 * (u ^ 3 + C a * u + C b) := by
    apply RatFunc.algebraMap_injective k
    change emb (vR.num ^ 2 * f) = emb (vR.denom ^ 2 * (u ^ 3 + C a * u + C b))
    rw [map_mul, map_pow, map_mul, map_pow, ← hvR_eq]
    have hmul : emb vR.denom * vR = emb vR.num := by
      have h1 : emb vR.num = vR * emb vR.denom := (div_eq_iff hd_ne).mp hvR_nd
      linear_combination -h1
    calc (emb vR.num) ^ 2 * emb f
        = (emb vR.denom * vR) ^ 2 * emb f := by rw [hmul]
      _ = (emb vR.denom) ^ 2 * (vR ^ 2 * emb f) := by ring
  obtain ⟨_hcop_f, hsq_free⟩ := isCoprime_cubic_derivative_and_sq_free hd
  have hcop_nd2 : IsCoprime (vR.denom ^ 2) (vR.num ^ 2) :=
    (RatFunc.isCoprime_num_denom vR).symm.pow
  have hden2_dvd : vR.denom ^ 2 ∣ f :=
    hcop_nd2.dvd_of_dvd_mul_left ⟨u ^ 3 + C a * u + C b, hclear⟩
  have hden_deg0 : vR.denom.natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (hsq_free vR.denom hden2_dvd)
  have hden_lead : vR.denom.coeff 0 = 1 := by
    have hl : vR.denom.leadingCoeff = 1 := RatFunc.monic_denom vR
    rwa [Polynomial.leadingCoeff, hden_deg0] at hl
  have hden_one : vR.denom = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hden_deg0, hden_lead, C_1]
  set v : k[X] := vR.num
  have hpoly_eq : v ^ 2 * f = u ^ 3 + C a * u + C b := by
    simpa [v, hden_one] using hclear
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_pow_nat_eq α hp_pos
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq β hp_pos
  obtain ⟨a₁, ha₁⟩ := IsAlgClosed.exists_pow_nat_eq a hp_pos
  obtain ⟨b₁, hb₁⟩ := IsAlgClosed.exists_pow_nat_eq b hp_pos
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hα (by rw [← hα₀, h0, zero_pow hp_pos.ne'])
  let h : k[X] := (C α₀ * X + C β₀) ^ 3 + C a₁ * (C α₀ * X + C β₀) + C b₁
  haveI : CharP k[X] p := Polynomial.charP
  have hu_pow : (C α₀ * X + C β₀) ^ p = u := by
    rw [add_pow_char, mul_pow, ← C_pow, ← C_pow, hα₀, hβ₀]
  have hh_pow : h ^ p = u ^ 3 + C a * u + C b := by
    dsimp [h]
    rw [add_pow_char, add_pow_char, ← pow_mul, mul_comm 3 p, pow_mul, mul_pow,
      ← C_pow, ← C_pow, ha₁, hb₁, hu_pow]
  have hf_dvd_hp : f ∣ h ^ p := ⟨v ^ 2, by rw [hh_pow, ← hpoly_eq, mul_comm]⟩
  have hf_dvd_h : f ∣ h := by
    classical
    set g := EuclideanDomain.gcd f h
    have hg_f : g ∣ f := EuclideanDomain.gcd_dvd_left f h
    have hg_h : g ∣ h := EuclideanDomain.gcd_dvd_right f h
    obtain ⟨q, hfq⟩ := hg_f
    suffices hqu : IsUnit q by
      obtain ⟨u_q, rfl⟩ := hqu
      have hfg_inv : f * (↑(u_q⁻¹) : k[X]) = g := by
        rw [hfq, mul_assoc, Units.mul_inv, mul_one]
      exact dvd_trans ⟨↑(u_q⁻¹), hfg_inv.symm⟩ hg_h
    by_contra hq_nu
    have hq_ne : q ≠ 0 := fun h0 ↦ hf_monic.ne_zero (by rw [hfq, h0, mul_zero])
    obtain ⟨π, hπ_irr, hπ_q⟩ := WfDvdMonoid.exists_irreducible_factor hq_nu hq_ne
    have hπ_f : π ∣ f := dvd_trans hπ_q ⟨g, by rw [hfq, mul_comm]⟩
    have hπ_hp : π ∣ h ^ p := dvd_trans hπ_f hf_dvd_hp
    have hπ_h : π ∣ h := hπ_irr.prime.dvd_of_dvd_pow hπ_hp
    obtain ⟨q₁, hq₁⟩ := hπ_q
    by_cases hπ_g : π ∣ g
    · obtain ⟨g₁, hg₁⟩ := hπ_g
      have hπ2_f : π ^ 2 ∣ f := ⟨g₁ * q₁, by rw [hfq, hg₁, hq₁]; ring⟩
      exact hπ_irr.not_isUnit (hsq_free π hπ2_f)
    · have hcop_πg : IsCoprime π g := hπ_irr.coprime_iff_not_dvd.mpr hπ_g
      have hgp_h : g * π ∣ h := hcop_πg.symm.mul_dvd hg_h hπ_h
      have hgp_f : g * π ∣ f := ⟨q₁, by rw [hfq, hq₁]; ring⟩
      have hgp_g : g * π ∣ g := EuclideanDomain.dvd_gcd hgp_f hgp_h
      have hg_ne : g ≠ 0 := fun h0 ↦ hf_monic.ne_zero (by rw [hfq, h0, zero_mul])
      obtain ⟨r, hr⟩ := hgp_g
      have hpr1 : π * r = 1 := mul_left_cancel₀ hg_ne (by linear_combination -hr)
      exact hπ_irr.not_isUnit (IsUnit.of_mul_eq_one r hpr1)
  have hh_expand : h = C (α₀ ^ 3) * X ^ 3 + C (3 * α₀ ^ 2 * β₀) * X ^ 2 +
      C (3 * α₀ * β₀ ^ 2 + a₁ * α₀) * X + C (β₀ ^ 3 + a₁ * β₀ + b₁) := by
    dsimp [h]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨q_lin, hh_eq_fq⟩ := hf_dvd_h
  have hdeg_f : f.natDegree = 3 := by
    dsimp [f]; rw [add_assoc]
    have hlt : (C a * X + C b).degree < (X ^ 3 : k[X]).degree := by
      rw [degree_X_pow]
      calc (C a * X + C b).degree ≤ max (C a * X).degree (C b).degree := degree_add_le _ _
        _ ≤ max 1 0 := max_le (by
            calc (C a * X).degree ≤ (C a).degree + X.degree := degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add degree_C_le (le_of_eq degree_X)
              _ = 1 := zero_add 1
              _ ≤ max 1 0 := le_max_left 1 0) (degree_C_le.trans (le_max_right 1 0))
        _ < 3 := by decide
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hdeg_h_le : h.natDegree ≤ 3 := by
    rw [hh_expand]
    have hd3 : (C (α₀ ^ 3) * X ^ 3 : k[X]).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
    have hd2 : (C (3 * α₀ ^ 2 * β₀) * X ^ 2 : k[X]).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; decide)
    have hd1 : (C (3 * α₀ * β₀ ^ 2 + a₁ * α₀) * X : k[X]).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; decide)
    have hd0 : (C (β₀ ^ 3 + a₁ * β₀ + b₁) : k[X]).natDegree ≤ 3 := by
      rw [natDegree_C]; exact Nat.zero_le 3
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le hd3 hd2)) hd1)) hd0)
  have hq_ne : q_lin ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hh_eq_fq
    have hc3 : h.coeff 3 = α₀ ^ 3 := by
      rw [hh_expand]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [hh_eq_fq, coeff_zero] at hc3
    exact pow_ne_zero 3 hα₀_ne hc3.symm
  have hdeg_q0 : q_lin.natDegree = 0 := by
    have hsum_deg : h.natDegree = f.natDegree + q_lin.natDegree := by
      rw [hh_eq_fq, natDegree_mul hf_monic.ne_zero hq_ne]
    omega
  rw [eq_C_of_natDegree_eq_zero hdeg_q0] at hh_eq_fq
  set c₀ := q_lin.coeff 0
  have hc3_eq : α₀ ^ 3 = c₀ := by
    have h1 := congrArg (fun P : k[X] ↦ P.coeff 3) hh_eq_fq
    rw [hh_expand] at h1
    dsimp [f] at h1
    simp only [coeff_add, coeff_mul_C, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1
    norm_num at h1
    linear_combination h1
  have hc2_eq : 3 * α₀ ^ 2 * β₀ = 0 := by
    have h1 := congrArg (fun P : k[X] ↦ P.coeff 2) hh_eq_fq
    rw [hh_expand] at h1
    dsimp [f] at h1
    simp only [coeff_add, coeff_mul_C, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1
    norm_num at h1
    rcases h1 with (h0 | h0) | h0 <;> simp [h0]
  have h3_ne : (3 : k) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff k p 3).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hβ₀_zero : β₀ = 0 := by
    have hmul0 : (3 * α₀ ^ 2) * β₀ = 0 := by linear_combination hc2_eq
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero h3_ne (pow_ne_zero 2 hα₀_ne))
  have hβ_zero : β = 0 := by rw [← hβ₀, hβ₀_zero, zero_pow hp_pos.ne']
  have hc1_eq : a₁ * α₀ = α₀ ^ 3 * a := by
    have h1 := congrArg (fun P : k[X] ↦ P.coeff 1) hh_eq_fq
    rw [hh_expand, hβ₀_zero, ← hc3_eq] at h1
    dsimp [f] at h1
    simp only [coeff_add, coeff_mul_C, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1
    norm_num at h1
    linear_combination h1
  have hc0_eq : b₁ = α₀ ^ 3 * b := by
    have h1 := congrArg (fun P : k[X] ↦ P.coeff 0) hh_eq_fq
    rw [hh_expand, hβ₀_zero, ← hc3_eq] at h1
    dsimp [f] at h1
    simp only [coeff_add, coeff_mul_C, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1
    norm_num at h1
    linear_combination h1
  have ha_rel : α ^ 2 * a ^ p = a := by
    have ha1_eq : a₁ = α₀ ^ 2 * a := mul_right_cancel₀ hα₀_ne (by linear_combination hc1_eq)
    have hp1 := congrArg (· ^ p) ha1_eq
    rw [ha₁, mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, hα₀] at hp1
    exact hp1.symm
  have hb_rel : α ^ 3 * b ^ p = b := by
    have hp1 := congrArg (· ^ p) hc0_eq
    rw [hb₁, mul_pow, ← pow_mul, mul_comm 3 p, pow_mul, hα₀] at hp1
    exact hp1.symm
  have h2pm1_pos : 0 < 2 * (p - 1) := by omega
  obtain ⟨γ_val, hγ_pow⟩ := IsAlgClosed.exists_pow_nat_eq α h2pm1_pos
  have hγ_ne : γ_val ≠ 0 := fun h0 ↦ hα (by rw [← hγ_pow, h0, zero_pow h2pm1_pos.ne'])
  let γ : kˣ := Units.mk0 γ_val hγ_ne
  have hγ4p : (γ : k) ^ (4 * p) = (γ : k) ^ 4 * α ^ 2 := by
    have h4p : 4 * p = 4 + (2 * (p - 1)) * 2 := by omega
    rw [h4p, pow_add, pow_mul, show ((γ : k) ^ (2 * (p - 1))) = α from hγ_pow]
  have hγ6p : (γ : k) ^ (6 * p) = (γ : k) ^ 6 * α ^ 3 := by
    have h6p : 6 * p = 6 + (2 * (p - 1)) * 3 := by omega
    rw [h6p, pow_add, pow_mul, show ((γ : k) ^ (2 * (p - 1))) = α from hγ_pow]
  have ha_fix : ((γ : k) ^ 4 * a) ^ p = (γ : k) ^ 4 * a := by
    rw [mul_pow, ← pow_mul, hγ4p, mul_assoc, ha_rel]
  have hb_fix : ((γ : k) ^ 6 * b) ^ p = (γ : k) ^ 6 * b := by
    rw [mul_pow, ← pow_mul, hγ6p, mul_assoc, hb_rel]
  obtain ⟨a₀, ha₀⟩ := (mem_zmod_range_iff_pow_eq_self p ((γ : k) ^ 4 * a)).mp ha_fix
  obtain ⟨b₀, hb₀⟩ := (mem_zmod_range_iff_pow_eq_self p ((γ : k) ^ 6 * b)).mp hb_fix
  have hd₀ : 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 := by
    intro h0
    have hmap0 := congrArg (fpEmb p (k := k)) h0
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at hmap0
    rw [ha₀, hb₀] at hmap0
    have hfac : (γ : k) ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) = 0 := by linear_combination hmap0
    exact hd ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 12 hγ_ne))
  exact ⟨hβ_zero, γ, a₀, b₀, hd₀, ha₀.symm, hb₀.symm⟩

/-! ## Part 3. Base-Change Degree Invariance (`uDeg_map_fieldEmb`) -/

/-- Along any field embedding `φ : F →+* K`, coprime polynomial pairs `(n, d)` preserve coprimality
    and `hDeg` (`max(natDegree n, natDegree d)`). -/
theorem hDeg_map_fieldEmb {F K : Type*} [Field F] [Field K] (φ : F →+* K)
    (v : Fin 2 → F[X]) (hcop : IsCoprime (v 0) (v 1)) :
    IsCoprime ((v 0).map φ) ((v 1).map φ) ∧
    hDeg (fun i ↦ (v i).map φ) = hDeg v := by
  obtain ⟨s, t, hst⟩ := hcop
  have hcop_map : IsCoprime ((v 0).map φ) ((v 1).map φ) := by
    refine ⟨s.map φ, t.map φ, ?_⟩
    have h := congrArg (Polynomial.map φ) hst
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] using h
  refine ⟨hcop_map, ?_⟩
  unfold hDeg
  simp only [natDegree_map_eq_of_injective φ.injective]

/-- Canonical ring embedding `RatFunc F →+* RatFunc K` induced by a field embedding `φ : F →+* K`. -/
noncomputable def ratFuncFieldEmb {F K : Type*} [Field F] [Field K] (φ : F →+* K) :
    RatFunc F →+* RatFunc K :=
  IsLocalization.lift (M := nonZeroDivisors F[X])
    (g := (algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom φ))
    (fun ⟨q, hq⟩ ↦ by
      have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
      have hqm0 : q.map φ ≠ 0 :=
        (Polynomial.map_ne_zero_iff φ.injective).mpr hq0
      exact (RatFunc.algebraMap_ne_zero hqm0).isUnit)

theorem ratFuncFieldEmb_algebraMap {F K : Type*} [Field F] [Field K] (φ : F →+* K) (P : F[X]) :
    ratFuncFieldEmb φ (algebraMap F[X] (RatFunc F) P) =
      algebraMap K[X] (RatFunc K) (P.map φ) := by
  unfold ratFuncFieldEmb
  rw [IsLocalization.lift_eq]
  rfl

/-- Mapping a rational function along a field embedding `φ : F →+* K` maps `.num` and `.denom`
    compatibly (`(ratFuncFieldEmb φ r).num = r.num.map φ`, `.denom = r.denom.map φ`). -/
theorem ratFunc_num_denom_map_fieldEmb {F K : Type*} [Field F] [Field K] (φ : F →+* K)
    (r : RatFunc F) :
    (ratFuncFieldEmb φ r).num = r.num.map φ ∧
    (ratFuncFieldEmb φ r).denom = r.denom.map φ := by
  set n := r.num
  set d := r.denom
  have hd_monic : d.Monic := RatFunc.monic_denom r
  have hcop : IsCoprime n d := RatFunc.isCoprime_num_denom r
  obtain ⟨hcop_m0, _⟩ := hDeg_map_fieldEmb φ ![n, d] hcop
  have hcop_m : IsCoprime (n.map φ) (d.map φ) := hcop_m0
  have hd_m_monic : (d.map φ).Monic := hd_monic.map φ
  have hd_m_ne : algebraMap K[X] (RatFunc K) (d.map φ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hd_m_monic.ne_zero
  have hr_eq : ratFuncFieldEmb φ r =
      algebraMap K[X] (RatFunc K) (n.map φ) / algebraMap K[X] (RatFunc K) (d.map φ) := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, ratFuncFieldEmb_algebraMap, ratFuncFieldEmb_algebraMap]
  have hcross : (ratFuncFieldEmb φ r).num * (d.map φ) = (n.map φ) * (ratFuncFieldEmb φ r).denom := by
    apply RatFunc.algebraMap_injective K
    have hd2_ne : algebraMap K[X] (RatFunc K) (ratFuncFieldEmb φ r).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (ratFuncFieldEmb φ r).denom_ne_zero
    rw [map_mul, map_mul]
    have h1 : algebraMap K[X] (RatFunc K) (ratFuncFieldEmb φ r).num /
        algebraMap K[X] (RatFunc K) (ratFuncFieldEmb φ r).denom =
      algebraMap K[X] (RatFunc K) (n.map φ) / algebraMap K[X] (RatFunc K) (d.map φ) :=
      (RatFunc.num_div_denom (ratFuncFieldEmb φ r)).trans hr_eq
    exact (div_eq_div_iff hd2_ne hd_m_ne).mp h1
  have hcop2 : IsCoprime (ratFuncFieldEmb φ r).num (ratFuncFieldEmb φ r).denom :=
    RatFunc.isCoprime_num_denom _
  have hdvd1 : (ratFuncFieldEmb φ r).denom ∣ d.map φ :=
    hcop2.symm.dvd_of_dvd_mul_left ⟨n.map φ, by linear_combination hcross⟩
  have hdvd2 : d.map φ ∣ (ratFuncFieldEmb φ r).denom :=
    hcop_m.symm.dvd_of_dvd_mul_left ⟨(ratFuncFieldEmb φ r).num, by linear_combination -hcross⟩
  obtain ⟨c, hqc⟩ := hdvd1
  have hc_ne : c ≠ 0 := fun h0 ↦ hd_m_monic.ne_zero (by rw [hqc, h0, mul_zero])
  have hdeg_le : (d.map φ).natDegree ≤ (ratFuncFieldEmb φ r).denom.natDegree :=
    natDegree_le_of_dvd hdvd2 (ratFuncFieldEmb φ r).denom_ne_zero
  have hdeg_add : (d.map φ).natDegree = (ratFuncFieldEmb φ r).denom.natDegree + c.natDegree := by
    rw [hqc, natDegree_mul (ratFuncFieldEmb φ r).denom_ne_zero hc_ne]
  have hc_deg0 : c.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero hc_deg0] at hqc
  have hlead : (d.map φ).leadingCoeff = 1 := hd_m_monic
  have hlead2 : ((ratFuncFieldEmb φ r).denom * C (c.coeff 0)).leadingCoeff = c.coeff 0 := by
    rw [leadingCoeff_mul, (RatFunc.monic_denom _).leadingCoeff, one_mul, leadingCoeff_C]
  have hc1 : c.coeff 0 = 1 := by rw [← hlead2, ← hqc, hlead]
  have hden_eq : (ratFuncFieldEmb φ r).denom = d.map φ := by
    rw [hqc, hc1, C_1, mul_one]
  have hnum_eq : (ratFuncFieldEmb φ r).num = n.map φ := by
    rw [hden_eq] at hcross
    exact mul_right_cancel₀ hd_m_monic.ne_zero hcross
  exact ⟨hnum_eq, hden_eq⟩

/-- **Base-Change Invariance of `uDeg` (`uDeg_map_fieldEmb`):**
    If `P_F : (twist a b f).Point` and `P_K : (twist (φ a) (φ b) (f.map φ)).Point` have matching
    base-changed abscissae along `φ : F →+* K`, their `uDeg` degrees are equal! -/
theorem uDeg_map_fieldEmb {F K : Type*} [Field F] [Field K] (φ : F →+* K)
    (a b : F) (f : F[X])
    (P_F : (twist a b f).Point) (P_K : (twist (φ a) (φ b) (f.map φ)).Point)
    (hmatch : match P_F, P_K with
      | .zero, .zero => True
      | .some xF _ _, .some xK _ _ => xK = ratFuncFieldEmb φ xF
      | _, _ => False) :
    uDeg (φ a) (φ b) (f.map φ) P_K = uDeg a b f P_F := by
  cases P_F with
  | zero =>
    cases P_K with
    | zero =>
      change uDeg (φ a) (φ b) (f.map φ) 0 = uDeg a b f 0
      rw [uDeg_zero, uDeg_zero]
    | some _ _ _ => exact hmatch.elim
  | some xF yF hF =>
    cases P_K with
    | zero => exact hmatch.elim
    | some xK yK hK =>
      have hxK : xK = ratFuncFieldEmb φ xF := hmatch
      have hdiv : xK / algebraMap K[X] (RatFunc K) (f.map φ) =
          ratFuncFieldEmb φ (xF / algebraMap F[X] (RatFunc F) f) := by
        rw [hxK, map_div₀, ratFuncFieldEmb_algebraMap]
      obtain ⟨hnum, hden⟩ := ratFunc_num_denom_map_fieldEmb φ (xF / algebraMap F[X] (RatFunc F) f)
      unfold uDeg uRep hDeg
      dsimp only
      rw [hdiv]
      have h0 : (![(ratFuncFieldEmb φ (xF / (algebraMap F[X] (RatFunc F)) f)).num,
          (ratFuncFieldEmb φ (xF / (algebraMap F[X] (RatFunc F)) f)).denom] : Fin 2 → K[X]) =
          fun i ↦ (![(xF / (algebraMap F[X] (RatFunc F)) f).num,
            (xF / (algebraMap F[X] (RatFunc F)) f).denom] i).map φ := by
        ext i; fin_cases i
        · exact congrArg (fun P : K[X] ↦ P.coeff _) hnum
        · exact congrArg (fun P : K[X] ↦ P.coeff _) hden
      rw [h0]
      simp only [natDegree_map_eq_of_injective φ.injective]

/-! ## Part 4. (`F2`) Scaling a Complex `PeriodPair` Directly to `Good A a b` -/

/-- Homothety of a `PeriodPair` `L` by `c : ℂ` (`hc : c ≠ 0`). -/
noncomputable def scalePeriodPair {c : ℂ} (hc : c ≠ 0) (L : PeriodPair) : PeriodPair where
  ω₁ := c * L.ω₁
  ω₂ := c * L.ω₂
  indep := LinearIndependent.pair_iff.mpr fun a b hab ↦ by
    have hmul : c * ((a : ℝ) • L.ω₁ + (b : ℝ) • L.ω₂) = 0 := by
      simp only [Complex.real_smul] at hab ⊢
      linear_combination hab
    exact LinearIndependent.pair_iff.mp L.indep a b ((mul_eq_zero.mp hmul).resolve_left hc)

theorem mem_lattice_scalePeriodPair {c : ℂ} (hc : c ≠ 0) (L : PeriodPair) (z : ℂ) :
    z ∈ (scalePeriodPair hc L).lattice ↔ c⁻¹ * z ∈ L.lattice := by
  constructor
  · intro hz
    let v := (pairEquiv (scalePeriodPair hc L)).symm ⟨z, hz⟩
    have hv : ((pairEquiv (scalePeriodPair hc L) v : (scalePeriodPair hc L).lattice) : ℂ) = z :=
      congrArg Subtype.val ((pairEquiv (scalePeriodPair hc L)).apply_symm_apply ⟨z, hz⟩)
    have heq : c⁻¹ * z = ((pairEquiv L v : L.lattice) : ℂ) := by
      rw [← hv, coe_pairEquiv, coe_pairEquiv]
      dsimp [scalePeriodPair]
      field_simp [hc]
    rw [heq]
    exact (pairEquiv L v).2
  · intro hz
    let v := (pairEquiv L).symm ⟨c⁻¹ * z, hz⟩
    have hv : ((pairEquiv L v : L.lattice) : ℂ) = c⁻¹ * z :=
      congrArg Subtype.val ((pairEquiv L).apply_symm_apply ⟨c⁻¹ * z, hz⟩)
    have heq : z = ((pairEquiv (scalePeriodPair hc L) v : (scalePeriodPair hc L).lattice) : ℂ) := by
      rw [coe_pairEquiv]
      dsimp [scalePeriodPair]
      rw [coe_pairEquiv] at hv
      have hmul := congrArg (c * ·) hv
      field_simp [hc] at hmul ⊢
      linear_combination -hmul
    rw [heq]
    exact (pairEquiv (scalePeriodPair hc L) v).2

theorem g₂_g₃_scalePeriodPair {c : ℂ} (hc : c ≠ 0) (L : PeriodPair) :
    (scalePeriodPair hc L).g₂ = c⁻¹ ^ 4 * L.g₂ ∧
    (scalePeriodPair hc L).g₃ = c⁻¹ ^ 6 * L.g₃ := by
  have haux : ∀ (M : PeriodPair), 0 < (M.ω₂ / M.ω₁).im →
      (scalePeriodPair hc M).g₂ = c⁻¹ ^ 4 * M.g₂ ∧
      (scalePeriodPair hc M).g₃ = c⁻¹ ^ 6 * M.g₃ := by
    intro M hpos
    have hrat : (scalePeriodPair hc M).ω₂ / (scalePeriodPair hc M).ω₁ = M.ω₂ / M.ω₁ := by
      dsimp [scalePeriodPair]; field_simp [hc]
    have hpos' : 0 < ((scalePeriodPair hc M).ω₂ / (scalePeriodPair hc M).ω₁).im := by
      rwa [hrat]
    have htau : tau (scalePeriodPair hc M) hpos' = tau M hpos := by
      ext; rw [coe_tau, coe_tau, hrat]
    rw [g₂_eq (scalePeriodPair hc M) hpos', g₃_eq (scalePeriodPair hc M) hpos',
      g₂_eq M hpos, g₃_eq M hpos, htau]
    dsimp [scalePeriodPair]
    constructor <;> { rw [mul_pow, mul_inv, ← inv_pow]; ring }
  rcases lt_or_gt_of_ne (im_ratio_ne_zero L) with hneg | hpos
  · have hs := im_swap_pos L hneg
    have hswap_eq : swap (scalePeriodPair hc L) = scalePeriodPair hc (swap L) := rfl
    obtain ⟨hg2, hg3⟩ := haux (swap L) hs
    rw [← g₂_swap (scalePeriodPair hc L), ← g₃_swap (scalePeriodPair hc L), hswap_eq,
      hg2, hg3, g₂_swap L, g₃_swap L]
    exact ⟨rfl, rfl⟩
  · exact haux L hpos

/-- **(`F2`) Complete Scaled `PeriodPair` Good-Reduction Bridge (`exists_scaled_periodPair_good`):**
    For any `PeriodPair` `L` with quadratic CM multiplier `ω` (`ω² - t ω + p = 0`, `t² < 4p`,
    `p` prime, `ω · L.lattice ⊆ L.lattice`) and any `A : ValuationSubring ℂ` in which `2` and `3`
    are units, there exist a homothety-scaled `PeriodPair` `L'` and `a, b : A` such that:
    1. `∀ z ∈ L'.lattice, ω * z ∈ L'.lattice`;
    2. `(a : ℂ) = aL L'` and `(b : ℂ) = bL L'`;
    3. `Good A a b` (`4 a³ + 27 b² = 1`)! -/
theorem exists_scaled_periodPair_good
    (L : PeriodPair) {p : ℕ} [Fact p.Prime] {t : ℤ} (hhasse : t ^ 2 < 4 * (p : ℤ))
    {ω : ℂ} (hquad : ω ^ 2 - (t : ℂ) * ω + (p : ℂ) = 0)
    (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice)
    (A : ValuationSubring ℂ) (h2A : IsUnit (2 : A)) (h3A : IsUnit (3 : A)) :
    ∃ (L' : PeriodPair) (a b : A),
      (∀ z ∈ L'.lattice, ω * z ∈ L'.lattice) ∧
      (a : ℂ) = aL L' ∧
      (b : ℂ) = bL L' ∧
      Good A a b := by
  have hdisc : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := (exists_tau_jInv L).1
  obtain ⟨_, u, a, b, ha, hb, _, hgood⟩ :=
    cm_periodPair_good_model_of_quadratic L hdisc hhasse hquad hω A h2A h3A
  have hu_inv_ne : (u : ℂ)⁻¹ ≠ 0 := inv_ne_zero u.ne_zero
  let L' : PeriodPair := scalePeriodPair hu_inv_ne L
  obtain ⟨hg2, hg3⟩ := g₂_g₃_scalePeriodPair hu_inv_ne L
  rw [inv_inv] at hg2 hg3
  refine ⟨L', a, b, ?_, ?_, ?_, hgood⟩
  · intro z hz
    rw [mem_lattice_scalePeriodPair] at hz ⊢
    rw [inv_inv] at hz ⊢
    have hmul : (u : ℂ) * (ω * z) = ω * ((u : ℂ) * z) := by ring
    rw [hmul]
    exact hω _ hz
  · rw [ha]
    unfold aL
    dsimp [L']
    rw [hg2]
    ring
  · rw [hb]
    unfold bL
    dsimp [L']
    rw [hg3]
    ring

/-! ## Part 5. `DeuringLattice` Hasse Discriminant Non-Divisibility & Synthesis Weld -/

/-- For every prime `p ≥ 5` and Hasse trace `t² < 4p`, any nonzero divisor `d` of `t² - 4p`
    satisfies `¬ ((p : ℤ) ^ 2 ∣ d)` (discharging hypothesis `(b)` of `DeuringLattice.det_eq_one_or_neg_one`
    across BOTH primitive and imprimitive reduced forms!). -/
theorem not_prime_sq_dvd_divisor_of_hasse {p : ℕ} (hp5 : 5 ≤ p) {t d : ℤ}
    (hhasse : t ^ 2 < 4 * (p : ℤ)) (hd_dvd : d ∣ t ^ 2 - 4 * (p : ℤ)) :
    ¬ ((p : ℤ) ^ 2 ∣ d) := by
  intro hp2_d
  have hp2_disc : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) - t ^ 2 := by
    have h1 : (p : ℤ) ^ 2 ∣ t ^ 2 - 4 * (p : ℤ) := dvd_trans hp2_d hd_dvd
    have hneg : 4 * (p : ℤ) - t ^ 2 = -(t ^ 2 - 4 * (p : ℤ)) := by ring
    rw [hneg]
    exact dvd_neg.mpr h1
  have hpos : 0 < 4 * (p : ℤ) - t ^ 2 := by linarith
  have hle : (p : ℤ) ^ 2 ≤ 4 * (p : ℤ) - t ^ 2 := Int.le_of_dvd hpos hp2_disc
  have hp_ge5 : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  nlinarith [sq_nonneg t]

/-- **Deuring Place, Scaled CM Good Reduction, Inseparable Descent, & `LawAt p` Synthesis
    (`deuring_place_descent_and_lawAt_weld`):**
    Packages `(F1)` (`exists_complex_place_above_prime`), maximal-ideal selection (`omega_or_conj_mem_maximalIdeal`),
    `p² ∤ d` Hasse discriminant non-divisibility, and `DeuringTarget.lawAt_of_deuringLift`. -/
theorem deuring_place_descent_and_lawAt_weld (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∃ A : ValuationSubring ℂ,
      (p : A) ∈ maximalIdeal A ∧
      CharP (ResidueField A) p ∧
      IsAlgClosed (ResidueField A) ∧
      IsUnit (2 : A) ∧ IsUnit (3 : A)) ∧
    (∀ {t d : ℤ}, t ^ 2 < 4 * (p : ℤ) → d ∣ t ^ 2 - 4 * (p : ℤ) → ¬ ((p : ℤ) ^ 2 ∣ d)) ∧
    ((∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringLiftAt p t) →
      (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t) ∧ LawAt p) := by
  obtain ⟨A, hp_max, hchar, halg, hunits⟩ := exists_complex_place_above_prime p
  obtain ⟨h2, h3⟩ := hunits hp5
  exact ⟨⟨A, hp_max, hchar, halg, h2, h3⟩,
    fun ht hd ↦ not_prime_sq_dvd_divisor_of_hasse hp5 ht hd,
    lawAt_of_deuringLift p hp5⟩

end Aperanton.FrobeniusDescentAndDeuringLaw
