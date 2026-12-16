/-
  Aperanton/FrobeniusOnTheModel.lean

  ON A MODEL OVER THE PRIME FIELD THE MAP OF THE REDUCED POINTS OF A MULTIPLICATION IS `(x, y) ↦ (x^p, y^p)`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 59, items FM1 to FM5, staked at c1e6da8c3f before this file existed.  Seat bb5b99c7, 2026-11-17.

  WHAT THIS FILE PROVES.  `k` a field of characteristic `p`, `p ≥ 5` prime, `f = X³ + aX + b`, `m = (p − 1)/2`.
    FM1  `frobTw w`: for `w⁴a^p = a`, `w⁶b^p = b` the pair `(w²·X^p·f, w³·f^(m+2))` is a point of the twist of
         `(a, b)` by `f`; `uDeg_frobTw` (degree `p`); `valTw_frobTw`: its value at `(x₀, y₀)` is
         `(w²x₀^p, w³y₀^p)`.
    FM2  `shape_of_inseparable`: over an algebraically closed `k`, a point of the twist with abscissa
         `(αX^p + β)·f`, `α ≠ 0`, has `β = 0` and is `frobTw w` for a `w` with `w² = α`.
    FM3  `exists_model`: a `γ` with `γ^(p−1) = w` and a pair over `ZMod p` whose image is `(γ⁴a, γ⁶b)`.
    FM4  `agreesH_conj_frobTw`: the conjugate by the scaling of `γ` of a map that agrees with `frobTw w` agrees
         with `frobTw 1` on the model; `scaleMap_back`, `scaleMap_forth`: the two composites of a scaling and
         the scaling back are the identity.
    FM5  `scale_comm_frob`: a scaling by `u`, `u^p = u`, commutes with the two maps that agree with `frobTw 1`.

  WHAT IT DOES NOT PROVE.  The trace of the model (the next module); the comparison of kernels; anything about
  `DeuringLiftAt`.  FM2 follows the proof of `frob_descent_of_inseparable_affine_abscissa` (desk agy-r2) to its
  two relations and adds the ordinate.  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.MapsOfTwoCurves
public import Aperanton.FrobeniusDescentAndDeuringLaw

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open Polynomial

namespace Aperanton.FrobeniusOnTheModel

open Aperanton.ReductionOfPoints Aperanton.EvaluationValuation Aperanton.TwistDegree
  Aperanton.TwistComposition Aperanton.ReductionOfComposition Aperanton.ReductionOfValues
  Aperanton.MapsOfACurve Aperanton.MapsOfTwoCurves

open Aperanton.FrobeniusDescentAndDeuringLaw (fpEmb)

noncomputable section

/-! ### A. The exponent, and the cubic to the power `p` -/

theorem half_exp {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ((p - 1) / 2 + 2) * 2 = p + 3 := by
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  omega

theorem half_exp' {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : (p - 1) / 2 * 2 + 1 = p := by
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  omega

variable {k : Type*} [Field k]

theorem cubic_pow_char (p : ℕ) [Fact p.Prime] [CharP k p] (a b : k) :
    (X ^ 3 + C a * X + C b : k[X]) ^ p = X ^ (3 * p) + C (a ^ p) * X ^ p + C (b ^ p) := by
  rw [add_pow_char, add_pow_char, ← pow_mul, mul_pow, ← C_pow, ← C_pow]

/-- A polynomial `A·X + B` that is zero has `A = 0` and `B = 0`. -/
theorem linear_eq_zero (A B : k) (h : C A * X + C B = (0 : k[X])) : A = 0 ∧ B = 0 := by
  constructor
  · have h1 := congrArg (fun P : k[X] => P.coeff 1) h
    simpa using h1
  · have h0 := congrArg (fun P : k[X] => P.coeff 0) h
    simpa using h0

/-- The image of the prime field is fixed by the `p`-th power. -/
theorem fpEmb_pow (p : ℕ) [Fact p.Prime] [CharP k p] (c : ZMod p) :
    (fpEmb (k := k) p c) ^ p = fpEmb p c := by
  rw [← map_pow, ZMod.pow_card]

/-! ### B. FM1: the twisted Frobenius point -/

/-- The pair `(w² X^p f, w³ f^(m+2))` is a point of the twist of `(a, b)` by `f`. -/
theorem nonsingular_frobTw (p : ℕ) [Fact p.Prime] [CharP k p] (hp5 : 5 ≤ p) {a b w : k}
    (h2 : (2 : k) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (ha : w ^ 4 * a ^ p = a)
    (hb : w ^ 6 * b ^ p = b) :
    (twist a b (X ^ 3 + C a * X + C b)).Nonsingular
      (emb (C (w ^ 2) * (X ^ p * (X ^ 3 + C a * X + C b))))
      (emb (C (w ^ 3) * (X ^ 3 + C a * X + C b) ^ ((p - 1) / 2 + 2))) := by
  have hΔ : (twist a b (X ^ 3 + C a * X + C b)).Δ ≠ 0 :=
    compDiscF1 h2 hd (monic_cubic_poly a b).ne_zero
  refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_
  show (short (emb (C a) * emb (X ^ 3 + C a * X + C b) ^ 2)
    (emb (C b) * emb (X ^ 3 + C a * X + C b) ^ 3)).Equation _ _
  rw [equation_short]
  have hexp := half_exp (Fact.out : p.Prime) hp5
  have hA : C a * (C w) ^ 2 = (C w) ^ 6 * (C a) ^ p := by
    rw [← C_pow, ← C_pow, ← C_pow, ← C_mul, ← C_mul]
    congr 1
    linear_combination (-(w ^ 2)) * ha
  have hB : (C b : k[X]) = (C w) ^ 6 * (C b) ^ p := by
    rw [← C_pow, ← C_pow, ← C_mul, hb]
  have hpoly : (C (w ^ 3) * (X ^ 3 + C a * X + C b : k[X]) ^ ((p - 1) / 2 + 2)) ^ 2 =
      (C (w ^ 2) * (X ^ p * (X ^ 3 + C a * X + C b))) ^ 3 +
        C a * (X ^ 3 + C a * X + C b) ^ 2 * (C (w ^ 2) * (X ^ p * (X ^ 3 + C a * X + C b))) +
          C b * (X ^ 3 + C a * X + C b) ^ 3 := by
    rw [mul_pow, ← pow_mul, hexp, pow_add, cubic_pow_char p a b]
    simp only [map_pow]
    linear_combination (-(X ^ p * (X ^ 3 + C a * X + C b) ^ 3)) * hA +
      (-((X ^ 3 + C a * X + C b) ^ 3)) * hB
  have hm := congrArg (emb (K := k)) hpoly
  simp only [map_pow, map_add, map_mul] at hm ⊢
  exact hm

/-- **FM1, the twisted Frobenius point** `(w² X^p f, w³ f^(m+2))`. -/
def frobTw (p : ℕ) [Fact p.Prime] [CharP k p] (hp5 : 5 ≤ p) {a b : k} (w : k) (h2 : (2 : k) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (ha : w ^ 4 * a ^ p = a) (hb : w ^ 6 * b ^ p = b) :
    (twist a b (X ^ 3 + C a * X + C b)).Point :=
  WeierstrassCurve.Affine.Point.some _ _ (nonsingular_frobTw p hp5 h2 hd ha hb)

/-- **FM1.** The twisted Frobenius point has degree `p`. -/
theorem uDeg_frobTw (p : ℕ) [Fact p.Prime] [CharP k p] (hp5 : 5 ≤ p) {a b w : k} (h2 : (2 : k) ≠ 0)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hw : w ≠ 0) (ha : w ^ 4 * a ^ p = a)
    (hb : w ^ 6 * b ^ p = b) :
    uDeg a b (X ^ 3 + C a * X + C b) (frobTw p hp5 w h2 hd ha hb) = p := by
  have hf : emb (X ^ 3 + C a * X + C b : k[X]) ≠ 0 :=
    (map_ne_zero_iff _ emb_injective).mpr (monic_cubic_poly a b).ne_zero
  have e : emb (C (w ^ 2) * (X ^ p * (X ^ 3 + C a * X + C b))) / emb (X ^ 3 + C a * X + C b : k[X]) =
      algebraMap k[X] (RatFunc k) (C (w ^ 2) * X ^ p) := by
    rw [← mul_assoc, map_mul, mul_div_cancel_right₀ _ hf]
    rfl
  have h1 : uDeg a b (X ^ 3 + C a * X + C b) (frobTw p hp5 w h2 hd ha hb) =
      max (emb (C (w ^ 2) * (X ^ p * (X ^ 3 + C a * X + C b))) /
          emb (X ^ 3 + C a * X + C b : k[X])).num.natDegree
        (emb (C (w ^ 2) * (X ^ p * (X ^ 3 + C a * X + C b))) /
          emb (X ^ 3 + C a * X + C b : k[X])).denom.natDegree := rfl
  rw [h1, e, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_C_mul_X_pow p _ (pow_ne_zero 2 hw), natDegree_one]
  exact max_eq_left (Nat.zero_le p)

/-! ### C. FM2: the shape of a point with an inseparable abscissa -/

/-- **FM2, the shape.** Over an algebraically closed field of characteristic `p ≥ 5`, a point of the twist of
`(a, b)` by `f` with abscissa `(αX^p + β)·f`, `α ≠ 0`, has `β = 0`, and it is the twisted Frobenius point of a
`w` with `w² = α`. -/
theorem shape_of_inseparable [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp5 : 5 ≤ p)
    {a b α β : k} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hα : α ≠ 0) {Y : RatFunc k}
    (hpt : (twist a b (X ^ 3 + C a * X + C b)).Equation
      (emb (C α * X ^ p + C β) * emb (X ^ 3 + C a * X + C b)) Y) :
    β = 0 ∧ ∃ w : k, w ≠ 0 ∧ w ^ 2 = α ∧ w ^ 4 * a ^ p = a ∧ w ^ 6 * b ^ p = b ∧
      Y = emb (C (w ^ 3) * (X ^ 3 + C a * X + C b) ^ ((p - 1) / 2 + 2)) := by
  obtain ⟨hβ, -⟩ :=
    FrobeniusDescentAndDeuringLaw.frob_descent_of_inseparable_affine_abscissa p hp5 hd hα hpt
  subst hβ
  refine ⟨rfl, ?_⟩
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hsq := FrobeniusDescentAndDeuringLaw.isCoprime_cubic_derivative_and_sq_free hd
  obtain ⟨f, hf_def⟩ : ∃ f : k[X], f = X ^ 3 + C a * X + C b := ⟨_, rfl⟩
  rw [← hf_def] at hpt ⊢
  have hf_monic : f.Monic := by rw [hf_def]; exact monic_cubic_poly a b
  have hf_deg : f.natDegree = 3 := by rw [hf_def]; exact natDegree_cub a b
  have hf_ne : emb f ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hf_monic.ne_zero
  have hcop_f : f.Separable := by rw [hf_def]; exact hsq.1
  have hsq_free : ∀ d : k[X], d ^ 2 ∣ f → IsUnit d := by rw [hf_def]; exact hsq.2
  obtain ⟨G, hG_def⟩ : ∃ G : k[X], G = C (α ^ 3) * X ^ (3 * p) + C (a * α) * X ^ p + C b :=
    ⟨_, rfl⟩
  -- the equation of the point
  have heq_tw : Y ^ 2 = emb G * emb f ^ 3 := by
    have h1 : (short (emb (C a) * emb f ^ 2) (emb (C b) * emb f ^ 3)).Equation
        (emb (C α * X ^ p + C 0) * emb f) Y := hpt
    rw [equation_short] at h1
    rw [h1, hG_def]
    simp only [map_add, map_mul, map_pow, map_zero, add_zero]
    ring
  -- the ordinate over `f²` is a polynomial
  obtain ⟨vR, hvR_def⟩ : ∃ vR : RatFunc k, vR = Y / emb f ^ 2 := ⟨_, rfl⟩
  have hY : vR * emb f ^ 2 = Y := (eq_div_iff (pow_ne_zero 2 hf_ne)).mp hvR_def
  have hvR_eq : vR ^ 2 * emb f = emb G := by
    have h3 : (vR * emb f ^ 2) ^ 2 = emb G * emb f ^ 3 := by rw [hY, heq_tw]
    have h4 : emb f ^ 3 ≠ 0 := pow_ne_zero 3 hf_ne
    apply mul_right_cancel₀ h4
    linear_combination h3
  have hd_ne : emb vR.denom ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr vR.denom_ne_zero
  have hmul : emb vR.denom * vR = emb vR.num := by
    have h1 : emb vR.num = vR * emb vR.denom :=
      (div_eq_iff hd_ne).mp (RatFunc.num_div_denom vR)
    linear_combination -h1
  have hclear : vR.num ^ 2 * f = vR.denom ^ 2 * G := by
    apply emb_injective
    rw [map_mul, map_pow, map_mul, map_pow, ← hvR_eq, ← hmul]
    ring
  have hcop_nd2 : IsCoprime (vR.denom ^ 2) (vR.num ^ 2) :=
    (RatFunc.isCoprime_num_denom vR).symm.pow
  have hden2_dvd : vR.denom ^ 2 ∣ f := hcop_nd2.dvd_of_dvd_mul_left ⟨G, hclear⟩
  have hden_deg0 : vR.denom.natDegree = 0 :=
    natDegree_eq_zero_of_isUnit (hsq_free vR.denom hden2_dvd)
  have hden_one : vR.denom = 1 := by
    have hl : vR.denom.leadingCoeff = 1 := RatFunc.monic_denom vR
    rw [leadingCoeff, hden_deg0] at hl
    rw [eq_C_of_natDegree_eq_zero hden_deg0, hl, C_1]
  obtain ⟨v, hv_def⟩ : ∃ v : k[X], v = vR.num := ⟨_, rfl⟩
  have hvRv : vR = emb v := by
    have h := hmul
    rw [hden_one, map_one, one_mul] at h
    rw [hv_def]
    exact h
  have hpoly_eq : v ^ 2 * f = G := by
    have h := hclear
    rw [hden_one, one_pow, one_mul] at h
    rw [hv_def]
    exact h
  -- the right side is a `p`-th power
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_pow_nat_eq α hp_pos
  obtain ⟨a₁, ha₁⟩ := IsAlgClosed.exists_pow_nat_eq a hp_pos
  obtain ⟨b₁, hb₁⟩ := IsAlgClosed.exists_pow_nat_eq b hp_pos
  have hα₀_ne : α₀ ≠ 0 := fun h0 => hα (by rw [← hα₀, h0, zero_pow hp_pos.ne'])
  have e1 : (α₀ ^ 3) ^ p = α ^ 3 := by rw [← pow_mul, mul_comm, pow_mul, hα₀]
  have e2 : (a₁ * α₀) ^ p = a * α := by rw [mul_pow, ha₁, hα₀]
  obtain ⟨h, hh_def⟩ : ∃ h : k[X], h = C (α₀ ^ 3) * X ^ 3 + C (a₁ * α₀) * X + C b₁ := ⟨_, rfl⟩
  have hh_pow : h ^ p = G := by
    rw [hh_def, hG_def, add_pow_char, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow,
      e1, e2, hb₁, ← pow_mul]
  have hf_dvd_h : f ∣ h := by
    have hf_dvd_hp : f ∣ h ^ p := ⟨v ^ 2, by rw [hh_pow, ← hpoly_eq, mul_comm]⟩
    exact (hcop_f.squarefree.dvd_pow_iff_dvd hp_pos.ne').mp hf_dvd_hp
  -- `h` is `α₀³ f`: the difference is of degree at most one
  have hr : h - C (α₀ ^ 3) * f = C (a₁ * α₀ - α₀ ^ 3 * a) * X + C (b₁ - α₀ ^ 3 * b) := by
    rw [hh_def, hf_def]
    simp only [map_sub, map_mul, map_pow]
    ring
  have hr0 : h - C (α₀ ^ 3) * f = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt (dvd_sub hf_dvd_h (dvd_mul_left f _))
    rw [hr, hf_deg]
    exact lt_of_le_of_lt natDegree_linear_le (by norm_num)
  have hh_eq : h = C (α₀ ^ 3) * f := sub_eq_zero.mp hr0
  rw [hr] at hr0
  obtain ⟨hA, hB⟩ := linear_eq_zero _ _ hr0
  have ha_rel : α ^ 2 * a ^ p = a := by
    have ha1 : a₁ = α₀ ^ 2 * a := mul_right_cancel₀ hα₀_ne (by linear_combination hA)
    have hp1 := congrArg (· ^ p) ha1
    rw [ha₁, mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, hα₀] at hp1
    exact hp1.symm
  have hb_rel : α ^ 3 * b ^ p = b := by
    have hb1 : b₁ = α₀ ^ 3 * b := by linear_combination hB
    have hp1 := congrArg (· ^ p) hb1
    rw [hb₁, mul_pow, ← pow_mul, mul_comm 3 p, pow_mul, hα₀] at hp1
    exact hp1.symm
  -- the square root
  have hG_eq : G = C (α ^ 3) * f ^ p := by
    rw [← hh_pow, hh_eq, mul_pow, ← C_pow, e1]
  have hm2 := half_exp' (Fact.out : p.Prime) hp5
  have hv2 : v ^ 2 = C (α ^ 3) * (f ^ ((p - 1) / 2)) ^ 2 := by
    apply mul_right_cancel₀ hf_monic.ne_zero
    rw [hpoly_eq, hG_eq, ← pow_mul, mul_assoc, ← pow_succ, hm2]
  obtain ⟨κ₀, hκ₀⟩ := IsAlgClosed.exists_pow_nat_eq (α ^ 3) (by norm_num : 0 < 2)
  have hv2' : v ^ 2 = (C κ₀ * f ^ ((p - 1) / 2)) ^ 2 := by
    rw [hv2, mul_pow, ← C_pow, hκ₀]
  have key : ∀ κ : k, κ ^ 2 = α ^ 3 → v = C κ * f ^ ((p - 1) / 2) →
      ∃ w : k, w ≠ 0 ∧ w ^ 2 = α ∧ w ^ 4 * a ^ p = a ∧ w ^ 6 * b ^ p = b ∧
        Y = emb (C (w ^ 3) * f ^ ((p - 1) / 2 + 2)) := by
    intro κ hκ hv
    have hκ_ne : κ ≠ 0 := by
      intro h0
      rw [h0] at hκ
      exact pow_ne_zero 3 hα (hκ.symm.trans (zero_pow two_ne_zero))
    have hw2 : (κ / α) ^ 2 = α := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hα)]
      linear_combination hκ
    have hw3 : (κ / α) ^ 3 = κ := by
      rw [div_pow, div_eq_iff (pow_ne_zero 3 hα)]
      linear_combination κ * hκ
    refine ⟨κ / α, div_ne_zero hκ_ne hα, hw2, ?_, ?_, ?_⟩
    · calc (κ / α) ^ 4 * a ^ p = ((κ / α) ^ 2) ^ 2 * a ^ p := by ring
        _ = a := by rw [hw2]; exact ha_rel
    · calc (κ / α) ^ 6 * b ^ p = ((κ / α) ^ 2) ^ 3 * b ^ p := by ring
        _ = b := by rw [hw2]; exact hb_rel
    · rw [hw3, ← hY, hvRv, hv, ← map_pow, ← map_mul, mul_assoc, ← pow_add]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hv2' with h1 | h1
  · exact key κ₀ hκ₀ h1
  · refine key (-κ₀) (by rw [neg_sq, hκ₀]) ?_
    rw [h1, map_neg, neg_mul]

/-! ### D. FM3: the model over the prime field -/

/-- **FM3, the model.** A `γ` with `γ^(p−1) = w`, and a pair over the prime field whose image is `(γ⁴a, γ⁶b)`. -/
theorem exists_model [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {a b w : k}
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hw : w ≠ 0) (ha : w ^ 4 * a ^ p = a)
    (hb : w ^ 6 * b ^ p = b) :
    ∃ (γ : k) (a₀ b₀ : ZMod p), γ ≠ 0 ∧ γ ^ (p - 1) = w ∧ 4 * a₀ ^ 3 + 27 * b₀ ^ 2 ≠ 0 ∧
      fpEmb p a₀ = γ ^ 4 * a ∧ fpEmb p b₀ = γ ^ 6 * b := by
  have hp1 : 0 < p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq w hp1
  have hγ_ne : γ ≠ 0 := fun h0 => hw (by rw [← hγ, h0, zero_pow hp1.ne'])
  have hγp : γ ^ p = γ * w := by
    rw [← hγ, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have ha_fix : (γ ^ 4 * a) ^ p = γ ^ 4 * a := by
    calc (γ ^ 4 * a) ^ p = (γ ^ p) ^ 4 * a ^ p := by ring
      _ = γ ^ 4 * (w ^ 4 * a ^ p) := by rw [hγp]; ring
      _ = γ ^ 4 * a := by rw [ha]
  have hb_fix : (γ ^ 6 * b) ^ p = γ ^ 6 * b := by
    calc (γ ^ 6 * b) ^ p = (γ ^ p) ^ 6 * b ^ p := by ring
      _ = γ ^ 6 * (w ^ 6 * b ^ p) := by rw [hγp]; ring
      _ = γ ^ 6 * b := by rw [hb]
  obtain ⟨a₀, ha₀⟩ :=
    (FrobeniusDescentAndDeuringLaw.mem_zmod_range_iff_pow_eq_self p (γ ^ 4 * a)).mp ha_fix
  obtain ⟨b₀, hb₀⟩ :=
    (FrobeniusDescentAndDeuringLaw.mem_zmod_range_iff_pow_eq_self p (γ ^ 6 * b)).mp hb_fix
  refine ⟨γ, a₀, b₀, hγ_ne, hγ, ?_, ha₀, hb₀⟩
  intro h0
  have hmap0 := congrArg (fpEmb (k := k) p) h0
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at hmap0
  rw [ha₀, hb₀] at hmap0
  have hfac : γ ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) = 0 := by linear_combination hmap0
  exact hd ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 12 hγ_ne))

/-! ### E. The two composites of a scaling and the scaling back -/

/-- The equations of the scaling back. -/
theorem scale_back_eqs {a b a' b' v : k} (hv : v ≠ 0) (ha : a' = v ^ 4 * a) (hb : b' = v ^ 6 * b) :
    a = v⁻¹ ^ 4 * a' ∧ b = v⁻¹ ^ 6 * b' :=
  ⟨(scale_aux4 hv ha).trans (mul_comm _ _), (scale_aux6 hv hb).trans (mul_comm _ _)⟩

variable [DecidableEq k]

/-- The scaling by `v` followed by the scaling back is the identity map. -/
theorem scaleMap_back {a b a' b' : k} (h2 : (2 : k) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) (v : k) (hv : v ≠ 0) (ha : a' = v ^ 4 * a)
    (hb : b' = v ^ 6 * b) (ha' : a = v⁻¹ ^ 4 * a') (hb' : b = v⁻¹ ^ 6 * b') :
    (scaleMap h2 hd v⁻¹ (inv_ne_zero hv) ha' hb').comp (scaleMap h2 hd' v hv ha hb) =
      AddMonoidHom.id _ := by
  ext P
  rcases eq_zero_or_some P with rfl | ⟨x, y, h, rfl⟩
  · simp only [map_zero]
  · obtain ⟨h', e⟩ := scaleMap_some h2 hd' v hv ha hb h
    obtain ⟨h'', e2⟩ := scaleMap_some h2 hd v⁻¹ (inv_ne_zero hv) ha' hb' h'
    have ht : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
    show scaleMap h2 hd v⁻¹ (inv_ne_zero hv) ha' hb'
      (scaleMap h2 hd' v hv ha hb (WeierstrassCurve.Affine.Point.some x y h)) =
      WeierstrassCurve.Affine.Point.some x y h
    rw [e, e2]
    refine WeierstrassIsogeny.point_some_congr _ _ ?_ ?_
    · linear_combination (x * (v * v⁻¹ + 1)) * ht
    · linear_combination (y * ((v * v⁻¹) ^ 2 + v * v⁻¹ + 1)) * ht

/-- The scaling back followed by the scaling by `v` is the identity map. -/
theorem scaleMap_forth {a b a' b' : k} (h2 : (2 : k) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) (v : k) (hv : v ≠ 0) (ha : a' = v ^ 4 * a)
    (hb : b' = v ^ 6 * b) (ha' : a = v⁻¹ ^ 4 * a') (hb' : b = v⁻¹ ^ 6 * b') :
    (scaleMap h2 hd' v hv ha hb).comp (scaleMap h2 hd v⁻¹ (inv_ne_zero hv) ha' hb') =
      AddMonoidHom.id _ := by
  ext P
  rcases eq_zero_or_some P with rfl | ⟨x, y, h, rfl⟩
  · simp only [map_zero]
  · obtain ⟨h', e⟩ := scaleMap_some h2 hd v⁻¹ (inv_ne_zero hv) ha' hb' h
    obtain ⟨h'', e2⟩ := scaleMap_some h2 hd' v hv ha hb h'
    have ht : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
    show scaleMap h2 hd' v hv ha hb
      (scaleMap h2 hd v⁻¹ (inv_ne_zero hv) ha' hb' (WeierstrassCurve.Affine.Point.some x y h)) =
      WeierstrassCurve.Affine.Point.some x y h
    rw [e, e2]
    refine WeierstrassIsogeny.point_some_congr _ _ ?_ ?_
    · linear_combination (x * (v * v⁻¹ + 1)) * ht
    · linear_combination (y * ((v * v⁻¹) ^ 2 + v * v⁻¹ + 1)) * ht

/-! ### F. FM1, the value; FM4; FM5 -/

variable [DecidableEq (RatFunc k)]

/-- **FM1, the value.** The value of the twisted Frobenius point at `(x₀, y₀)` is `(w² x₀^p, w³ y₀^p)`. -/
theorem valTw_frobTw (p : ℕ) [Fact p.Prime] [CharP k p] (hp5 : 5 ≤ p) {a b w : k}
    (h2 : (2 : k) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (ha : w ^ 4 * a ^ p = a)
    (hb : w ^ 6 * b ^ p = b) {x₀ y₀ : k} (hy : y₀ ^ 2 = (X ^ 3 + C a * X + C b : k[X]).eval x₀)
    (hy0 : y₀ ≠ 0) :
    ∃ h', valTw h2 hd (X ^ 3 + C a * X + C b) hy hy0 (frobTw p hp5 w h2 hd ha hb) =
      WeierstrassCurve.Affine.Point.some (w ^ 2 * x₀ ^ p) (w ^ 3 * y₀ ^ p) h' := by
  obtain ⟨h', e⟩ := valTw_some h2 hd (X ^ 3 + C a * X + C b) hy hy0
    (nonsingular_frobTw p hp5 h2 hd ha hb)
    (polyE x₀ (C (w ^ 2) * (X ^ p * (X ^ 3 + C a * X + C b))))
    (polyE x₀ (C (w ^ 3) * (X ^ 3 + C a * X + C b) ^ ((p - 1) / 2 + 2))) rfl rfl
  have e0 : y₀ * y₀⁻¹ = 1 := mul_inv_cancel₀ hy0
  have hexp := half_exp (Fact.out : p.Prime) hp5
  have ex : evalG x₀ (polyE x₀ (C (w ^ 2) * (X ^ p * (X ^ 3 + C a * X + C b)))) * y₀⁻¹ ^ 2 =
      w ^ 2 * x₀ ^ p := by
    rw [evalG_polyE, eval_mul, eval_C, eval_mul, eval_pow, eval_X, ← hy]
    linear_combination (w ^ 2 * x₀ ^ p * (y₀ * y₀⁻¹ + 1)) * e0
  have ey : evalG x₀ (polyE x₀ (C (w ^ 3) * (X ^ 3 + C a * X + C b) ^ ((p - 1) / 2 + 2))) *
      y₀⁻¹ ^ 3 = w ^ 3 * y₀ ^ p := by
    rw [evalG_polyE, eval_mul, eval_C, eval_pow, ← hy, ← pow_mul, mul_comm 2, hexp, pow_add]
    linear_combination (w ^ 3 * y₀ ^ p * ((y₀ * y₀⁻¹) ^ 2 + y₀ * y₀⁻¹ + 1)) * e0
  have h'' := h'
  rw [ex, ey] at h''
  exact ⟨h'', e.trans (WeierstrassIsogeny.point_some_congr h' h'' ex ey)⟩

/-- **FM4, Frobenius on the model.** If an additive map `e` of the points of `(a, b)` agrees with the twisted
Frobenius point of `w`, and `γ^(p−1) = w`, then the conjugate of `e` by the scaling of `γ` agrees with the
Frobenius point of the model `(γ⁴a, γ⁶b)`. -/
theorem agreesH_conj_frobTw (p : ℕ) [Fact p.Prime] [CharP k p] (hp5 : 5 ≤ p) {a b a' b' w : k}
    (h2 : (2 : k) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0)
    (γ : k) (hγ : γ ≠ 0) (ha' : a' = γ ^ 4 * a) (hb' : b' = γ ^ 6 * b)
    (hab : a = γ⁻¹ ^ 4 * a') (hbb : b = γ⁻¹ ^ 6 * b') (hγw : γ ^ (p - 1) = w)
    (ha : w ^ 4 * a ^ p = a) (hb : w ^ 6 * b ^ p = b)
    (ha1 : (1 : k) ^ 4 * a' ^ p = a') (hb1 : (1 : k) ^ 6 * b' ^ p = b')
    {e : (short a b).Point →+ (short a b).Point}
    (he : AgreesH h2 hd (frobTw p hp5 w h2 hd ha hb) e) :
    AgreesH h2 hd' (frobTw p hp5 1 h2 hd' ha1 hb1)
      ((scaleMap h2 hd' γ hγ ha' hb').comp
        (e.comp (scaleMap h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb))) := by
  obtain ⟨S, hS⟩ := he
  refine ⟨S.image (fun x => x * γ ^ 2), fun x₀ y₀ h hy hy0 hx => ?_⟩
  have ht : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ
  have hγp : γ ^ p = γ * w := by
    rw [← hγw, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have hGi : γ⁻¹ ^ p * (γ * w) = 1 := by
    rw [← hγp, ← mul_pow, inv_mul_cancel₀ hγ, one_pow]
  obtain ⟨h1, e1⟩ := scaleMap_some h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb h
  have hy1 : y₀ * γ⁻¹ ^ 3 ≠ 0 := mul_ne_zero hy0 (pow_ne_zero 3 (inv_ne_zero hγ))
  have hx1 : x₀ * γ⁻¹ ^ 2 ∉ S := by
    intro hmem
    apply hx
    rw [Finset.mem_image]
    refine ⟨_, hmem, ?_⟩
    linear_combination (x₀ * (γ * γ⁻¹ + 1)) * ht
  obtain ⟨h2', e2⟩ := valTw_frobTw p hp5 h2 hd ha hb (sq_eq_eval h1) hy1
  obtain ⟨h3, e3⟩ := scaleMap_some h2 hd' γ hγ ha' hb' h2'
  obtain ⟨h4, e4⟩ := valTw_frobTw p hp5 h2 hd' ha1 hb1 hy hy0
  show scaleMap h2 hd' γ hγ ha' hb'
    (e (scaleMap h2 hd γ⁻¹ (inv_ne_zero hγ) hab hbb
      (WeierstrassCurve.Affine.Point.some x₀ y₀ h))) = _
  rw [e1, hS _ _ h1 (sq_eq_eval h1) hy1 hx1, e2, e3, e4]
  refine WeierstrassIsogeny.point_some_congr h3 h4 ?_ ?_
  · linear_combination (x₀ ^ p * (γ⁻¹ ^ p * (γ * w) + 1)) * hGi
  · linear_combination
      (y₀ ^ p * ((γ⁻¹ ^ p * (γ * w)) ^ 2 + γ⁻¹ ^ p * (γ * w) + 1)) * hGi

/-- **FM5, a scaling over the prime field commutes with Frobenius.** For `u` with `u^p = u` and two pairs with
`(a₂, b₂) = (u⁴a₁, u⁶b₁)`, the scaling by `u` intertwines two additive maps that agree with the Frobenius
points. -/
theorem scale_comm_frob [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp5 : 5 ≤ p)
    {a₁ b₁ a₂ b₂ : k} (h2 : (2 : k) ≠ 0) (hd₁ : 4 * a₁ ^ 3 + 27 * b₁ ^ 2 ≠ 0)
    (hd₂ : 4 * a₂ ^ 3 + 27 * b₂ ^ 2 ≠ 0) (u : k) (hu : u ≠ 0) (hup : u ^ p = u)
    (ha : a₂ = u ^ 4 * a₁) (hb : b₂ = u ^ 6 * b₁)
    (ha₁ : (1 : k) ^ 4 * a₁ ^ p = a₁) (hb₁ : (1 : k) ^ 6 * b₁ ^ p = b₁)
    (ha₂ : (1 : k) ^ 4 * a₂ ^ p = a₂) (hb₂ : (1 : k) ^ 6 * b₂ ^ p = b₂)
    {Fr₁ : (short a₁ b₁).Point →+ (short a₁ b₁).Point}
    {Fr₂ : (short a₂ b₂).Point →+ (short a₂ b₂).Point}
    (h₁ : AgreesH h2 hd₁ (frobTw p hp5 1 h2 hd₁ ha₁ hb₁) Fr₁)
    (h₂ : AgreesH h2 hd₂ (frobTw p hp5 1 h2 hd₂ ha₂ hb₂) Fr₂) :
    (scaleMap h2 hd₂ u hu ha hb).comp Fr₁ = Fr₂.comp (scaleMap h2 hd₂ u hu ha hb) := by
  obtain ⟨S₁, hS₁⟩ := h₁
  obtain ⟨S₂, hS₂⟩ := h₂
  have ht : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have h0 : (scaleMap h2 hd₂ u hu ha hb).comp Fr₁ - Fr₂.comp (scaleMap h2 hd₂ u hu ha hb) = 0 := by
    refine eq_zero_of_generic₂ h2 hd₁ (S₁ ∪ S₂.image (fun x => x * u⁻¹ ^ 2)) _ ?_
    rintro P ⟨x, y, hp, rfl, hy0, hx⟩
    have hxS₁ : x ∉ S₁ := fun h => hx (Finset.mem_union_left _ h)
    have hxS₂ : x * u ^ 2 ∉ S₂ := by
      intro hmem
      apply hx
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨_, hmem, ?_⟩
      linear_combination (x * (u * u⁻¹ + 1)) * ht
    obtain ⟨k1, e1⟩ := valTw_frobTw p hp5 h2 hd₁ ha₁ hb₁ (sq_eq_eval hp) hy0
    obtain ⟨k2, e2⟩ := scaleMap_some h2 hd₂ u hu ha hb k1
    obtain ⟨k3, e3⟩ := scaleMap_some h2 hd₂ u hu ha hb hp
    have hy3 : y * u ^ 3 ≠ 0 := mul_ne_zero hy0 (pow_ne_zero 3 hu)
    obtain ⟨k4, e4⟩ := valTw_frobTw p hp5 h2 hd₂ ha₂ hb₂ (sq_eq_eval k3) hy3
    show scaleMap h2 hd₂ u hu ha hb (Fr₁ (WeierstrassCurve.Affine.Point.some x y hp)) -
      Fr₂ (scaleMap h2 hd₂ u hu ha hb (WeierstrassCurve.Affine.Point.some x y hp)) = 0
    rw [hS₁ x y hp (sq_eq_eval hp) hy0 hxS₁, e1, e2, e3,
      hS₂ _ _ k3 (sq_eq_eval k3) hy3 hxS₂, e4, sub_eq_zero]
    refine WeierstrassIsogeny.point_some_congr k2 k4 ?_ ?_
    · linear_combination (-(x ^ p * (u ^ p + u))) * hup
    · linear_combination (-(y ^ p * ((u ^ p) ^ 2 + u ^ p * u + u ^ 2))) * hup
  exact sub_eq_zero.mp h0

end

end Aperanton.FrobeniusOnTheModel
