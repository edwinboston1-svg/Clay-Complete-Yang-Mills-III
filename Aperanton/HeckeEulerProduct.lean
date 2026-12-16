/-
  Aperanton/HeckeEulerProduct.lean

  HECKE'S THEOREM: AN EIGEN-SEQUENCE AT EVERY PRIME IS MULTIPLICATIVE, AND ITS SERIES IS AN EULER PRODUCT OF DEGREE TWO.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 7, staked at fb4eba2242 before this file existed.  Seat iii-6f, 2026-11-16.

  `heckeOp p c 1` is the classical operator of the prime `p` on sequences (`Aperanton/HeckeSatakeRankOne.lean`):
  `(T a) m = a (p m) + [p ∣ m] c a (m / p)`.

  WHAT THIS FILE PROVES.
    E0   `heckeOp_eigen_coeff_mul`: if `heckeOp p c 1 a = lam • a` and `p ∤ m` then `a (p^n m) = heckeSeq lam c n * a m`.
    E0′  `eigen_multiplicative`: an eigen-sequence at every prime with `a 1 = 1` has `a (m n) = a m * a n` for coprime
         `m`, `n`.
    E0″  `heckeOp_eigen_twist`: for a completely multiplicative `w`, `n ↦ a n * w n` is an eigen-sequence of
         `heckeOp p (c * w p ^ 2) 1` with the eigenvalue `lam * w p`.
    E1   `heckeSeq_tsum`: in a normed field, if `heckeSeq t d` is summable then its sum times `1 - t + d` is `1`.
         (`heckeSeq_summable_of_norm_lt_one`, not staked: at `t = α + β`, `d = α β` with `‖α‖, ‖β‖ < 1` it is summable.)
    E2   `hecke_eulerProduct`: in a complete normed field, an eigen-sequence at every prime with `a 0 = 0`, `a 1 = 1`
         and `∑ ‖a n‖` finite has `∑ a n` as the product over the primes of `(1 - lam p + c p)⁻¹`.
    E3   `hecke_LSeries_eulerProduct`: for `a : ℕ → ℂ` an eigen-sequence at every prime with `a 1 = 1`, and `s ≠ 0` with
         `LSeriesSummable a s`, Mathlib's `LSeries a s` is the product over the primes of
         `(1 - lam p * p ^ (-s) + c p * (p ^ (-s)) ^ 2)⁻¹`.
  By `heckeSeq_charpolyRev` each factor is the inverse of `det (1 - x A_p)` at `x = p ^ (-s)` for any two by two matrix
  `A_p` of trace `lam p` and determinant `c p`.

  WHAT IT DOES NOT.  No modular form is defined: no sequence is shown here to be an eigen-sequence at every prime, and no
  L-series is shown to converge.  The analytic continuation and the functional equation are not touched.

  Textbook mathematics (Hecke 1937), W = 0: the claim is the build.  The Euler product of a multiplicative function is
  Mathlib's `EulerProduct.eulerProduct_hasProd`; what is proved here is that the eigen-equations give its hypotheses and
  the closed form of each factor.
-/
module

public import Mathlib
public import Aperanton.HeckeSatakeRankOne

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.HeckeEuler

open Finset
open Aperanton.HeckeSatake

/-! ## E0: the eigen-equations propagate; multiplicativity; the twist -/

section Propagation

variable {R : Type*} [CommRing R]

/-- **E0.** The eigen-equation at `p` gives the values along `p ^ n * m` for `m` prime to `p`. -/
theorem heckeOp_eigen_coeff_mul {p : ℕ} (hp : 2 ≤ p) {c lam : R} {a : ℕ → R}
    (h : heckeOp p c 1 a = lam • a) {m : ℕ} (hm : ¬ p ∣ m) :
    ∀ n : ℕ, a (p ^ n * m) = heckeSeq lam c n * a m
  | 0 => by simp
  | 1 => by
      have h1 := congrFun h m
      rw [heckeOp_one_apply, Pi.smul_apply, smul_eq_mul, ifNeg hm, add_zero] at h1
      rw [pow_one, heckeSeq_one, h1]
  | (n + 2) => by
      have hn := congrFun h (p ^ (n + 1) * m)
      have hd : p ∣ p ^ (n + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero n)) m
      have e1 : p * (p ^ (n + 1) * m) = p ^ (n + 2) * m := by ring
      have e2 : p ^ (n + 1) * m / p = p ^ n * m := by
        rw [pow_succ, mul_right_comm]
        exact Nat.mul_div_cancel _ (by omega)
      rw [heckeOp_one_apply, Pi.smul_apply, smul_eq_mul, ifPos hd, e1, e2,
        heckeOp_eigen_coeff_mul hp h hm (n + 1), heckeOp_eigen_coeff_mul hp h hm n] at hn
      rw [heckeSeq_succ_succ]
      linear_combination hn

/-- **E0′ (Hecke's theorem, first half).** An eigen-sequence at every prime with `a 1 = 1` is multiplicative. -/
theorem eigen_multiplicative {c lam : ℕ → R} {a : ℕ → R}
    (h : ∀ p : ℕ, p.Prime → heckeOp p (c p) 1 a = lam p • a) (h1 : a 1 = 1) :
    ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
      intro n hcop
      have hpn : ¬ p ∣ n :=
        (Nat.Prime.coprime_iff_not_dvd hp).mp
          (Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') hcop)
      rw [heckeOp_eigen_coeff_mul hp.two_le (h p hp) hpn k, heckeOp_eigen_coeff hp.two_le (h p hp) k, h1,
        mul_one]
  | zero =>
      intro n hcop
      rw [(Nat.coprime_zero_left n).mp hcop, mul_one, h1, mul_one]
  | one =>
      intro n _
      rw [one_mul, h1, one_mul]
  | coprime u v _ _ huv ihu ihv =>
      intro n hcop
      have hun : Nat.Coprime u n := Nat.Coprime.coprime_mul_right hcop
      have hvn : Nat.Coprime v n := Nat.Coprime.coprime_mul_left hcop
      have hc1 : Nat.Coprime u (v * n) := Nat.Coprime.mul_right huv hun
      rw [mul_assoc, ihu (v * n) hc1, ihv n hvn, ihu v huv, mul_assoc]

/-- **E0″ (the twist of an eigen-sequence).** -/
theorem heckeOp_eigen_twist {p : ℕ} {c lam : R} {a w : ℕ → R}
    (hw : ∀ m n : ℕ, w (m * n) = w m * w n) (h : heckeOp p c 1 a = lam • a) :
    heckeOp p (c * w p ^ 2) 1 (fun n => a n * w n) = (lam * w p) • fun n => a n * w n := by
  funext m
  have hm := congrFun h m
  rw [heckeOp_one_apply, Pi.smul_apply, smul_eq_mul] at hm
  rw [heckeOp_one_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hd : p ∣ m
  · have hwm : w p * w (m / p) = w m := by rw [← hw, Nat.mul_div_cancel' hd]
    rw [ifPos hd] at hm ⊢
    linear_combination a (p * m) * hw p m + c * w p * a (m / p) * hwm + w p * w m * hm
  · rw [ifNeg hd] at hm ⊢
    linear_combination a (p * m) * hw p m + w p * w m * hm

end Propagation

/-! ## E1: the sum of a Hecke sequence -/

section Sum

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **E1.** The sum of a summable Hecke sequence is the inverse of `1 - t + d`. -/
theorem heckeSeq_tsum (t d : 𝕜) (hs : Summable (heckeSeq t d)) :
    (∑' n, heckeSeq t d n) * (1 - t + d) = 1 := by
  have h1 : Summable fun n => heckeSeq t d (n + 1) := (summable_nat_add_iff 1).mpr hs
  have e1 : ∑' n, heckeSeq t d n = heckeSeq t d 0 + ∑' n, heckeSeq t d (n + 1) :=
    hs.tsum_eq_zero_add
  have e2 : ∑' n, heckeSeq t d (n + 1) = heckeSeq t d 1 + ∑' n, heckeSeq t d (n + 2) :=
    h1.tsum_eq_zero_add
  have e3 : ∑' n, heckeSeq t d (n + 2)
      = t * ∑' n, heckeSeq t d (n + 1) - d * ∑' n, heckeSeq t d n := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub (h1.mul_left t) (hs.mul_left d)]
    exact tsum_congr fun n => heckeSeq_succ_succ t d n
  rw [heckeSeq_zero] at e1
  rw [heckeSeq_one] at e2
  linear_combination (1 - t) * e1 + e2 + e3

/-- At `t = α + β`, `d = α β` with `‖α‖ < 1` and `‖β‖ < 1` the Hecke sequence is summable: it is the Cauchy product of
two geometric series.  (Not staked; the known answer K7 uses it.) -/
theorem heckeSeq_summable_of_norm_lt_one [CompleteSpace 𝕜] {α β : 𝕜} (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1) :
    Summable (heckeSeq (α + β) (α * β)) := by
  have hfun : heckeSeq (α + β) (α * β) = fun n => ∑ i ∈ range (n + 1), α ^ i * β ^ (n - i) :=
    funext (heckeSeq_satake α β)
  rw [hfun]
  exact (summable_norm_sum_mul_range_of_summable_norm
    (summable_norm_geometric_of_norm_lt_one hα) (summable_norm_geometric_of_norm_lt_one hβ)).of_norm

end Sum

/-! ## E2 and E3: the Euler product -/

section Euler

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- **E2 (Hecke's theorem, second half).** -/
theorem hecke_eulerProduct {c lam : ℕ → 𝕜} {a : ℕ → 𝕜}
    (h : ∀ p : ℕ, p.Prime → heckeOp p (c p) 1 a = lam p • a) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (hsum : Summable fun n => ‖a n‖) :
    HasProd (fun p : Nat.Primes => (1 - lam p + c p)⁻¹) (∑' n, a n) := by
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → a (m * n) = a m * a n :=
    fun {m n} hmn => eigen_multiplicative h h1 m n hmn
  have hprod := EulerProduct.eulerProduct_hasProd h1 hmul hsum h0
  have hfac : (fun p : Nat.Primes => ∑' e, a ((p : ℕ) ^ e))
      = fun p : Nat.Primes => (1 - lam p + c p)⁻¹ := by
    funext p
    have hp : (p : ℕ).Prime := p.2
    have hseq : (fun e => a ((p : ℕ) ^ e)) = heckeSeq (lam p) (c p) := by
      funext e
      rw [heckeOp_eigen_coeff hp.two_le (h p hp) e, h1, mul_one]
    have hs : Summable (heckeSeq (lam (p : ℕ)) (c p)) := by
      rw [← hseq]
      exact hsum.of_norm.comp_injective (Nat.pow_right_injective hp.two_le)
    rw [hseq]
    exact eq_inv_of_mul_eq_one_left (heckeSeq_tsum _ _ hs)
  rw [hfac] at hprod
  exact hprod

/-- The weight `n ↦ n ^ (-s)` of a Dirichlet series. -/
noncomputable def dirichletWeight (s : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-s)

theorem dirichletWeight_mul (s : ℂ) (m n : ℕ) :
    dirichletWeight s (m * n) = dirichletWeight s m * dirichletWeight s n := by
  unfold dirichletWeight
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

theorem dirichletWeight_zero {s : ℂ} (hs : s ≠ 0) : dirichletWeight s 0 = 0 := by
  unfold dirichletWeight
  rw [Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs)]

theorem dirichletWeight_one (s : ℂ) : dirichletWeight s 1 = 1 := by
  unfold dirichletWeight
  rw [Nat.cast_one, Complex.one_cpow]

theorem term_eq_mul_dirichletWeight {s : ℂ} (hs : s ≠ 0) (a : ℕ → ℂ) (n : ℕ) :
    LSeries.term a s n = a n * dirichletWeight s n := by
  unfold dirichletWeight
  rw [LSeries.term_of_ne_zero' hs, Complex.cpow_neg, div_eq_mul_inv]

/-- **E3 (the L-series of an eigen-sequence).** -/
theorem hecke_LSeries_eulerProduct {c lam : ℕ → ℂ} {a : ℕ → ℂ}
    (h : ∀ p : ℕ, p.Prime → heckeOp p (c p) 1 a = lam p • a) (h1 : a 1 = 1)
    {s : ℂ} (hs : s ≠ 0) (hsum : LSeriesSummable a s) :
    HasProd
      (fun p : Nat.Primes => (1 - lam p * (p : ℂ) ^ (-s) + c p * ((p : ℂ) ^ (-s)) ^ 2)⁻¹)
      (LSeries a s) := by
  have h' : ∀ p : ℕ, p.Prime →
      heckeOp p (c p * dirichletWeight s p ^ 2) 1 (fun n => a n * dirichletWeight s n)
        = (lam p * dirichletWeight s p) • fun n => a n * dirichletWeight s n :=
    fun p hp => heckeOp_eigen_twist (dirichletWeight_mul s) (h p hp)
  have hz : (fun n => a n * dirichletWeight s n) 0 = 0 := by
    change a 0 * dirichletWeight s 0 = 0
    rw [dirichletWeight_zero hs, mul_zero]
  have ho : (fun n => a n * dirichletWeight s n) 1 = 1 := by
    change a 1 * dirichletWeight s 1 = 1
    rw [h1, dirichletWeight_one, mul_one]
  have hn : (fun n => ‖a n * dirichletWeight s n‖) = fun n => ‖LSeries.term a s n‖ :=
    funext fun n => by rw [term_eq_mul_dirichletWeight hs]
  have hsn : Summable fun n => ‖a n * dirichletWeight s n‖ := by
    rw [hn]
    exact Summable.norm (show Summable (LSeries.term a s) from hsum)
  have hE := hecke_eulerProduct (c := fun p => c p * dirichletWeight s p ^ 2)
    (lam := fun p => lam p * dirichletWeight s p) (a := fun n => a n * dirichletWeight s n) h' hz ho hsn
  have hL : LSeries a s = ∑' n, a n * dirichletWeight s n :=
    tsum_congr (term_eq_mul_dirichletWeight hs a)
  rw [hL]
  exact hE

end Euler

end Aperanton.HeckeEuler

#print axioms Aperanton.HeckeEuler.heckeOp_eigen_coeff_mul
#print axioms Aperanton.HeckeEuler.eigen_multiplicative
#print axioms Aperanton.HeckeEuler.heckeOp_eigen_twist
#print axioms Aperanton.HeckeEuler.heckeSeq_tsum
#print axioms Aperanton.HeckeEuler.heckeSeq_summable_of_norm_lt_one
#print axioms Aperanton.HeckeEuler.hecke_eulerProduct
#print axioms Aperanton.HeckeEuler.hecke_LSeries_eulerProduct
