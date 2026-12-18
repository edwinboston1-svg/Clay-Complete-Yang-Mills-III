/-
  Aperanton/RamanujanCongruence.lean

  THE LAW OF `Δ` MODULO 691 (RAMANUJAN 1916): `τ(n) ≡ σ₁₁(n) (mod 691)` AT EVERY `n`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 14.4, item Z8, staked at 148cc0e770 before this file existed.  Seat iii-6f, 2026-11-16.
  It is the law of `Δ` modulo one prime: at a prime `p`, `τ(p) ≡ 1 + p¹¹ (mod 691)`, so the reduction modulo 691 of the
  Galois representation of `Δ` has the semisimplification `1 ⊕ χ¹¹`.  IT IS NOT THE LAW OF `Δ` (the head statement
  `DeltaLaw p` at every prime), which is open.

  WHAT THIS FILE PROVES.
    `e6sqSubE12_eq`: `E₆² - E₁₂` is a multiple of `Δ` (it is a cusp form of weight 12; that space has rank one).
    `ramanujan_integer`: `691 * c₆(n) - 65520 * σ₁₁(n) = -762048 * τ(n)` in `ℤ`, for `n ≠ 0`, `c₆` the coefficients of `E₆²`.
    Z8  `ramanujan_congruence`: `(tauZ n : ZMod 691) = σ₁₁(n)` at every `n`; `ramanujan_prime`: `τ(p) ≡ 1 + p¹¹`.

  `65520 ≡ 762048 ≡ 566 (mod 691)` and 691 is prime.  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.DeltaLaw

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.RamanujanCongruence

open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups
open Aperanton.HeckeSatake Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen Aperanton.DeltaLaw

noncomputable section

/-- `E₁₂`. -/
abbrev E12 : ModularForm 𝒮ℒ 12 := E (by norm_num : 3 ≤ 12)

/-- `E₆² - E₁₂`, a modular form of weight 12. -/
def e6sqSubE12 : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₆.pow 2) - E12

theorem e6sqSubE12_qExpansion :
    qExpansion 1 e6sqSubE12 = qExpansion 1 E₆ * qExpansion 1 E₆ - qExpansion 1 E12 := by
  simp only [e6sqSubE12, FunLike.coe_sub, ModularForm.coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  ring

theorem e6sqSubE12_coeff_zero : PowerSeries.coeff 0 (qExpansion 1 e6sqSubE12) = 0 := by
  simp [e6sqSubE12_qExpansion, PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff,
    E_qExpansion_coeff_zero _ ⟨3, rfl⟩, E_qExpansion_coeff_zero _ ⟨6, rfl⟩]

/-- `E₆² - E₁₂` is a multiple of `Δ`. -/
theorem e6sqSubE12_eq : ∃ c : ℂ, e6sqSubE12 = c • deltaMF := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (toCuspForm e6sqSubE12 e6sqSubE12_coeff_zero)
  refine ⟨c, ?_⟩
  ext z
  exact (congrArg (fun g : CuspForm 𝒮ℒ 12 => g z) hc).symm

theorem coeff_E6Z (m : ℕ) :
    PowerSeries.coeff m E6Z = (if m = 0 then 1 else 0) - 504 * sig 5 m := by
  unfold E6Z sigPS
  rw [map_sub, PowerSeries.coeff_one, coeff_ofNat_mul, PowerSeries.coeff_mk]

theorem coeff_one_E6Z_sq : PowerSeries.coeff 1 (E6Z * E6Z) = -1008 := by
  rw [PowerSeries.coeff_mul]
  simp only [coeff_E6Z]
  decide

theorem coeff_E12 (m : ℕ) (hm : m ≠ 0) :
    PowerSeries.coeff m (qExpansion 1 E12) = (65520 / 691 : ℂ) * (sig 11 m : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨6, rfl⟩, ifNeg hm]
  unfold sig
  norm_num [show bernoulli 12 = -691 / 2730 by decide +kernel]

/-- The relation behind the congruence, in `ℤ`. -/
theorem ramanujan_integer (n : ℕ) (hn : n ≠ 0) :
    691 * PowerSeries.coeff n (E6Z * E6Z) - 65520 * sig 11 n = -762048 * tauZ n := by
  obtain ⟨c, hc⟩ := e6sqSubE12_eq
  have hcoef : ∀ m : ℕ, coeffSeq e6sqSubE12 m = c * tau m := fun m => by
    rw [hc]
    exact coeffSeq_smul c deltaMF m
  have hform : ∀ m : ℕ, coeffSeq e6sqSubE12 m
      = ((PowerSeries.coeff m (E6Z * E6Z) : ℤ) : ℂ) - PowerSeries.coeff m (qExpansion 1 E12) := by
    intro m
    unfold coeffSeq
    rw [e6sqSubE12_qExpansion, map_sub, qExpansion_E6, ← map_mul, PowerSeries.coeff_map]
    rfl
  have h1 := hcoef 1
  rw [hform 1, coeff_E12 1 one_ne_zero, tau_one, mul_one, coeff_one_E6Z_sq,
    show sig 11 1 = 1 by decide] at h1
  have hc1 : c = -1008 - 65520 / 691 := by
    rw [← h1]
    push_cast
    ring
  have hn' := hcoef n
  rw [hform n, coeff_E12 n hn, hc1, ← tauZ_cast] at hn'
  have h : ((691 * PowerSeries.coeff n (E6Z * E6Z) - 65520 * sig 11 n : ℤ) : ℂ)
      = ((-762048 * tauZ n : ℤ) : ℂ) := by
    push_cast
    linear_combination (691 : ℂ) * hn'
  exact_mod_cast h

/-- **Z8 (Ramanujan 1916).** The law of `Δ` modulo 691. -/
theorem ramanujan_congruence (n : ℕ) : (tauZ n : ZMod 691) = (sig 11 n : ZMod 691) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show tauZ 0 = 0 by decide, show sig 11 0 = 0 by decide]
  · have h := congrArg (Int.cast : ℤ → ZMod 691) (ramanujan_integer n hn.ne')
    push_cast at h
    have e1 : (691 : ZMod 691) = 0 := by decide
    have e2 : (65520 : ZMod 691) = 566 := by decide
    have e3 : (762048 : ZMod 691) = 566 := by decide
    have h566 : (566 : ZMod 691) ≠ 0 := by decide
    have key : (566 : ZMod 691) * ((tauZ n : ZMod 691) - (sig 11 n : ZMod 691)) = 0 := by
      linear_combination h - ((PowerSeries.coeff n (E6Z * E6Z) : ℤ) : ZMod 691) * e1
        + (sig 11 n : ZMod 691) * e2 - (tauZ n : ZMod 691) * e3
    have hprime : Fact (Nat.Prime 691) := ⟨by norm_num⟩
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h566
    · exact sub_eq_zero.mp h'

/-- **Z8 at a prime.** `τ(p) ≡ 1 + p¹¹ (mod 691)`. -/
theorem ramanujan_prime {p : ℕ} (hp : p.Prime) :
    (tauZ p : ZMod 691) = 1 + (p : ZMod 691) ^ 11 := by
  rw [ramanujan_congruence]
  unfold sig
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  push_cast
  ring

end

end Aperanton.RamanujanCongruence

#print axioms Aperanton.RamanujanCongruence.e6sqSubE12_eq
#print axioms Aperanton.RamanujanCongruence.ramanujan_integer
#print axioms Aperanton.RamanujanCongruence.ramanujan_congruence
#print axioms Aperanton.RamanujanCongruence.ramanujan_prime
