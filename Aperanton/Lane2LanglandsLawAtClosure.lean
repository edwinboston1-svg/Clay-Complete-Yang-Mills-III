/-
  Aperanton/Lane2LanglandsLawAtClosure.lean

  THE LEAN BLOCK OF THE OPERATOR'S LANE 2 PASTE OF 2026-11-17 14:4x, ITS FOUR STATEMENTS UNCHANGED.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 61, items P1 to P4, staked at 0702a44704 before this file existed.  Seat bb5b99c7, 2026-11-17.

  WHAT THIS FILE PROVES.
    P1  `reducedForm_A_lt_prime`: a reduced form `[A, B, C]` of discriminant `t² − 4p`, `p ≥ 5`, has `A < p`.
    P2  `hom_lattice_disc_not_dvd_prime_sq`: `p²` divides no divisor of `−(A₁²A₂²(4p − t²))` for `0 < A₁, A₂ < p`.
    P3  `inseparable_coeff_match_forces_j_fixed`: the coefficient match of `c²(T³ + a'T + b') =
        (αT + β)³ + a(αT + β) + b` gives `β = 0` and equal invariants.
    P4  `scaling_automorphism_injective`: `u` is determined by `u²` and `u³`.

  The statements are the paste's, character for character.  One line of the proof of P3 is not the paste's: its
  last line did not elaborate (section 61.1).  The paste's four `#print axioms` lines are in the probe.

  WHAT IT DOES NOT PROVE.  Anything on a curve, a lattice or `DeuringLiftAt`: four lemmas of arithmetic.
  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.Lane2LanglandsLawAtClosure

/-- Micro-Step L-7a: Every reduced binary quadratic form [A, B, C] of discriminant t² - 4p
    at any prime p ≥ 5 satisfies 1 ≤ A < p, hence p ∤ A. -/
theorem reducedForm_A_lt_prime
    {p A C : ℕ} {t B : ℤ}
    (hp5 : 5 ≤ p) (hA_pos : 0 < A)
    (hB_le : |B| ≤ (A : ℤ)) (hAC : A ≤ C)
    (hdisc : 4 * (A : ℤ) * (C : ℤ) - B ^ 2 = 4 * (p : ℤ) - t ^ 2) :
    A < p := by
  have hB2 : B ^ 2 ≤ (A : ℤ) ^ 2 := sq_le_sq.mpr (by simpa using hB_le)
  have hAC_z : (A : ℤ) ^ 2 ≤ (A : ℤ) * (C : ℤ) := by
    have : (A : ℤ) ≤ (C : ℤ) := by exact_mod_cast hAC
    nlinarith
  have h3A2 : 3 * (A : ℤ) ^ 2 ≤ 4 * (p : ℤ) := by nlinarith [sq_nonneg t]
  have hp_lt : 4 * (p : ℤ) < 3 * (p : ℤ) ^ 2 := by
    have hp5_z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    nlinarith
  have hlt_sq : (A : ℤ) ^ 2 < (p : ℤ) ^ 2 := by nlinarith
  have hlt_abs : |(A : ℤ)| < |(p : ℤ)| := sq_lt_sq.mp hlt_sq
  have hA_nonneg : (0 : ℤ) ≤ (A : ℤ) := by positivity
  have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) := by positivity
  rw [abs_of_nonneg hA_nonneg, abs_of_nonneg hp_nonneg] at hlt_abs
  exact_mod_cast hlt_abs

/-- Micro-Step L-7b: Because disc(M₁₂) divides -A₁² * A₂² * (4p - t²) with 1 ≤ A₁, A₂ < p
    and 0 < 4p - t² < p² for p ≥ 5, p² never divides disc(M₁₂) — eliminating conductor casework! -/
theorem hom_lattice_disc_not_dvd_prime_sq
    {p A1 A2 : ℕ} {t discM : ℤ}
    (hp_prime : Nat.Prime p) (hp5 : 5 ≤ p)
    (hA1_pos : 0 < A1) (hA1_lt : A1 < p)
    (hA2_pos : 0 < A2) (hA2_lt : A2 < p)
    (ht : t ^ 2 < 4 * (p : ℤ))
    (hdvd : discM ∣ -((A1 : ℤ) ^ 2 * (A2 : ℤ) ^ 2 * (4 * (p : ℤ) - t ^ 2))) :
    ¬ (((p : ℤ) ^ 2) ∣ discM) := by
  intro hp2_disc
  have hp2_big : ((p : ℤ) ^ 2) ∣ (A1 : ℤ) ^ 2 * (A2 : ℤ) ^ 2 * (4 * (p : ℤ) - t ^ 2) := by
    exact dvd_neg.mp (dvd_trans hp2_disc hdvd)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  have hnot_A1 : ¬ ((p : ℤ) ∣ (A1 : ℤ)) := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt hA1_pos hA1_lt (Int.ofNat_dvd.mp h)
  have hnot_A2 : ¬ ((p : ℤ) ∣ (A2 : ℤ)) := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt hA2_pos hA2_lt (Int.ofNat_dvd.mp h)
  have hcop1 : IsCoprime ((p : ℤ) ^ 2) ((A1 : ℤ) ^ 2) :=
    (hp_int.coprime_iff_not_dvd.mpr hnot_A1).pow
  have hcop2 : IsCoprime ((p : ℤ) ^ 2) ((A2 : ℤ) ^ 2) :=
    (hp_int.coprime_iff_not_dvd.mpr hnot_A2).pow
  have hp2_N1 : ((p : ℤ) ^ 2) ∣ (A2 : ℤ) ^ 2 * (4 * (p : ℤ) - t ^ 2) := by
    rw [mul_assoc] at hp2_big
    exact hcop1.dvd_of_dvd_mul_left hp2_big
  have hp2_N : ((p : ℤ) ^ 2) ∣ (4 * (p : ℤ) - t ^ 2) :=
    hcop2.dvd_of_dvd_mul_left hp2_N1
  have hN_pos : 0 < 4 * (p : ℤ) - t ^ 2 := by linarith
  have hN_lt_p2 : 4 * (p : ℤ) - t ^ 2 < (p : ℤ) ^ 2 := by
    have hp5_z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    nlinarith [sq_nonneg t]
  have hle : (p : ℤ) ^ 2 ≤ 4 * (p : ℤ) - t ^ 2 := Int.le_of_dvd hN_pos hp2_N
  linarith

/-- Micro-Step L-4 Core: Matching coefficients of c²(T³ + ap*T + bp) = (α*T + β)³ + a*(α*T + β) + b
    in characteristic ≠ 3 forces β = 0 and j^p = j. -/
theorem inseparable_coeff_match_forces_j_fixed
    {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (a b ap bp α β c : K) (hα : α ≠ 0)
    (hT3 : c ^ 2 = α ^ 3)
    (hT2 : (3 : K) * α ^ 2 * β = 0)
    (hT1 : c ^ 2 * ap = a * α + (3 : K) * α * β ^ 2)
    (hT0 : c ^ 2 * bp = a * β + b + β ^ 3)
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hdiscp : 4 * ap ^ 3 + 27 * bp ^ 2 ≠ 0) :
    β = 0 ∧
    (1728 * (4 * ap ^ 3) / (4 * ap ^ 3 + 27 * bp ^ 2)) =
      (1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)) := by
  have hβ : β = 0 := by
    have hmul : ((3 : K) * α ^ 2) * β = 0 := by simpa [mul_assoc] using hT2
    rcases mul_eq_zero.mp hmul with h3a | hb0
    · exfalso; exact mul_ne_zero h3 (pow_ne_zero 2 hα) h3a
    · exact hb0
  refine ⟨hβ, ?_⟩
  subst hβ
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
    add_zero, zero_add] at hT1 hT0
  have hc : c ≠ 0 := by
    intro hc0; rw [hc0, zero_pow (by norm_num : 2 ≠ 0)] at hT3
    exact pow_ne_zero 3 hα hT3.symm
  have hap : ap = a * α / c ^ 2 := by rw [← hT1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
  have hbp : bp = b / c ^ 2 := by rw [← hT0, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
  rw [div_eq_div_iff hdiscp hdisc]
  rw [hap, hbp]
  field_simp [hc]
  linear_combination (-(186624 : K) * a ^ 3 * b ^ 2) * hT3

/-- Micro-Step L-10 Core: u ↦ (u², u³) is injective on Kˣ since u = u³ / u². -/
theorem scaling_automorphism_injective {K : Type*} [Field K] {u1 u2 : K}
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0)
    (hsq : u1 ^ 2 = u2 ^ 2) (hcube : u1 ^ 3 = u2 ^ 3) :
    u1 = u2 := by
  calc u1 = u1 ^ 3 / u1 ^ 2 := by field_simp [hu1]
    _ = u2 ^ 3 / u2 ^ 2 := by rw [hcube, hsq]
    _ = u2 := by field_simp [hu2]


end Aperanton.Lane2LanglandsLawAtClosure
