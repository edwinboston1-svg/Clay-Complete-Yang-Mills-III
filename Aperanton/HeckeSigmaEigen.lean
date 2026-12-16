/-
  Aperanton/HeckeSigmaEigen.lean

  AN EIGEN-SEQUENCE IN THE KERNEL: THE DIVISOR SUMS, AND THE EULER PRODUCT OF THEIR L-SERIES.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 9, staked at a94f112b19 before this file existed.  Seat iii-6f, 2026-11-16.

  `σ_j(n) = ∑_{d ∣ n} d^j` is Mathlib's `ArithmeticFunction.sigma j n`; `sigmaSeq R j` is the same sequence read in a
  commutative ring `R`.  `heckeOp p c 1` is the classical operator of the prime `p` (`Aperanton/HeckeSatakeRankOne.lean`).

  WHAT THIS FILE PROVES.
    S1  `sigma_hecke_identity`: `σ_j(p m) + [p ∣ m] p^j σ_j(m / p) = (1 + p^j) σ_j(m)` for a prime `p` and every `m`.
    S2  `sigmaSeq_eigen`: the divisor sums are an eigen-sequence of the operator of every prime, with the eigenvalue
        `1 + p^j` and `c = p^j` (the class of `diag(1, p^j)`); `sigmaSeq_one`: their value at 1 is 1.
    S3  `euler_factor_split`: `1 - (1 + q) x + q x² = (1 - x) (1 - q x)`.
    S4  `sigma_LSeries_eulerProduct`: for `s ≠ 0` with `LSeriesSummable (sigmaSeq ℂ j) s`, the L-series of the divisor
        sums is the product over the primes of `((1 - p^(-s)) (1 - p^j p^(-s)))⁻¹`.
  So `hecke_LSeries_eulerProduct` (`Aperanton/HeckeEulerProduct.lean`) has an instance whose eigen-equations are proved
  and not assumed.

  WHAT IT DOES NOT.  The convergence of the series is a hypothesis of S4.  Nothing here concerns an Eisenstein series
  as a function on the upper half plane.

  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.HeckeEulerProduct

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.HeckeSigma

open Finset
open Aperanton.HeckeSatake Aperanton.HeckeEuler

/-- Three consecutive geometric sums: `G (n+2) + q G n = (1 + q) G (n+1)`. -/
theorem geom_three (q n : ℕ) :
    (∑ i ∈ range (n + 2 + 1), q ^ i) + q * ∑ i ∈ range (n + 1), q ^ i
      = (1 + q) * ∑ i ∈ range (n + 1 + 1), q ^ i := by
  have h2 : ∑ i ∈ range (n + 1 + 1), q ^ i = ∑ i ∈ range (n + 1), q ^ i + q ^ (n + 1) :=
    Finset.sum_range_succ _ (n + 1)
  have h3 : ∑ i ∈ range (n + 2 + 1), q ^ i
      = (∑ i ∈ range (n + 1), q ^ i + q ^ (n + 1)) + q ^ (n + 2) := by
    rw [Finset.sum_range_succ _ (n + 2)]
    congr 1
  rw [h3, h2]
  ring

/-- The divisor sum of a prime power as a geometric sum in `p ^ j`. -/
theorem sigma_prime_pow (j : ℕ) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ArithmeticFunction.sigma j (p ^ i) = ∑ x ∈ range (i + 1), (p ^ j) ^ x := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  exact Finset.sum_congr rfl fun x _ => pow_mul' p x j

/-- **S1 (the identity of the divisor sums).** -/
theorem sigma_hecke_identity (j : ℕ) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ArithmeticFunction.sigma j (p * m)
        + (if p ∣ m then p ^ j * ArithmeticFunction.sigma j (m / p) else 0)
      = (1 + p ^ j) * ArithmeticFunction.sigma j m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hpu : Nat.Coprime p u := (Nat.Prime.coprime_iff_not_dvd hp).mpr hu
  have hmul : ∀ i : ℕ, ArithmeticFunction.sigma j (p ^ i * u)
      = ArithmeticFunction.sigma j (p ^ i) * ArithmeticFunction.sigma j u := fun i =>
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow_left i hpu)
  cases e with
  | zero =>
      have hp1 : ArithmeticFunction.sigma j p = 1 + p ^ j := by
        have h := sigma_prime_pow j hp 1
        rw [pow_one] at h
        rw [h, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      rw [pow_zero, one_mul, ifNeg hu, add_zero,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hpu, hp1]
  | succ e' =>
      have hd : p ∣ p ^ (e' + 1) * u :=
        Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero e')) u
      have e1 : p * (p ^ (e' + 1) * u) = p ^ (e' + 2) * u := by ring
      have e2 : p ^ (e' + 1) * u / p = p ^ e' * u := by
        rw [pow_succ, mul_right_comm]
        exact Nat.mul_div_cancel _ hp.pos
      have hg := geom_three (p ^ j) e'
      rw [e1, hmul (e' + 2), hmul (e' + 1), ifPos hd, e2, hmul e', sigma_prime_pow j hp (e' + 2),
        sigma_prime_pow j hp (e' + 1), sigma_prime_pow j hp e']
      linear_combination ArithmeticFunction.sigma j u * hg

/-- The divisor sums read in a commutative ring. -/
def sigmaSeq (R : Type*) [CommRing R] (j : ℕ) : ℕ → R :=
  fun n => (ArithmeticFunction.sigma j n : R)

theorem sigmaSeq_one (R : Type*) [CommRing R] (j : ℕ) : sigmaSeq R j 1 = 1 := by
  unfold sigmaSeq
  rw [ArithmeticFunction.isMultiplicative_sigma.map_one, Nat.cast_one]

/-- **S2.** The divisor sums are an eigen-sequence of the operator of every prime, with the eigenvalue `1 + p ^ j`
and `c = p ^ j`. -/
theorem sigmaSeq_eigen (R : Type*) [CommRing R] (j : ℕ) {p : ℕ} (hp : p.Prime) :
    heckeOp p ((p : R) ^ j) 1 (sigmaSeq R j) = (1 + (p : R) ^ j) • sigmaSeq R j := by
  funext m
  rw [heckeOp_one_apply, Pi.smul_apply, smul_eq_mul]
  have h := congrArg (Nat.cast : ℕ → R) (sigma_hecke_identity j hp m)
  push_cast at h
  exact h

/-- **S3.** The Euler factor of the divisor sums splits. -/
theorem euler_factor_split {R : Type*} [CommRing R] (q x : R) :
    1 - (1 + q) * x + q * x ^ 2 = (1 - x) * (1 - q * x) := by
  ring

/-- **S4.** Where its series converges absolutely, the L-series of the divisor sums is an Euler product of degree
two: the product of the Euler factors of two zeta functions. -/
theorem sigma_LSeries_eulerProduct (j : ℕ) {s : ℂ} (hs : s ≠ 0)
    (hsum : LSeriesSummable (sigmaSeq ℂ j) s) :
    HasProd
      (fun p : Nat.Primes => ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ j * (p : ℂ) ^ (-s)))⁻¹)
      (LSeries (sigmaSeq ℂ j) s) := by
  have h := hecke_LSeries_eulerProduct (c := fun p => (p : ℂ) ^ j)
    (lam := fun p => 1 + (p : ℂ) ^ j) (a := sigmaSeq ℂ j)
    (fun p hp => sigmaSeq_eigen ℂ j hp) (sigmaSeq_one ℂ j) hs hsum
  have hfun : (fun p : Nat.Primes =>
        (1 - (1 + (p : ℂ) ^ j) * (p : ℂ) ^ (-s) + (p : ℂ) ^ j * ((p : ℂ) ^ (-s)) ^ 2)⁻¹)
      = fun p : Nat.Primes => ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ j * (p : ℂ) ^ (-s)))⁻¹ := by
    funext p
    rw [euler_factor_split]
  rw [← hfun]
  exact h

end Aperanton.HeckeSigma

#print axioms Aperanton.HeckeSigma.sigma_hecke_identity
#print axioms Aperanton.HeckeSigma.sigmaSeq_one
#print axioms Aperanton.HeckeSigma.sigmaSeq_eigen
#print axioms Aperanton.HeckeSigma.euler_factor_split
#print axioms Aperanton.HeckeSigma.sigma_LSeries_eulerProduct
