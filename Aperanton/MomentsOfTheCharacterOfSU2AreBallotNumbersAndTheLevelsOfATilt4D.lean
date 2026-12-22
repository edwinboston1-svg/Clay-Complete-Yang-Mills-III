/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CharactersOfEverySpinOfSU2OnTheLatticeAndTheirOrthonormality4D
import Aperanton.LinkForceSchwingerDyson4D

/-!
# The moments of the character of SU(2) are ballot numbers, and the levels of a tilt

## What it binds
`SU2Group`, `su2FundRep`, `charPlaq` of `Aperanton.LatticeGaugeModel4D`; `spinChar`,
`spinLevel`, `charPlaq_mul_spinChar`, `integral_spinChar_mul_self`,
`integral_spinChar_mul_of_ne` of root 1989; `tiltZ`, `tiltN`, `tiltN_mul_tiltZ_le`,
`su2_tiltN_nonneg` of root 1985; `su2_abs_charPlaq_le_two` of
`Aperanton.LinkForceSchwingerDyson4D`.

## The statement it supplies
The numbers of section 0 of `hand_20261210b/d2_1221/PROOF.md` as statements with finite sums:
the powers of the character `χ` in the characters of the spins, with the ballot numbers as
coefficients; the Haar moments `∫ χ^n χ_m`; the integral `tiltB m κ = ∫ exp (κ χ) χ_m` within
`2 (2 |κ|)^K / K!` of its Taylor polynomial of order `K` with ballot coefficients; and the
bounds of the levels `u_j(κ) = spinLevel m κ` on an interval `0 ≤ κ ≤ κ̄` that follow: the
fact (B1) for the spin one half in real form, a bound for the spin one by the sign of the
coefficients, and a bound for every spin with no ratio. The line works toward the hypothesis
`h` of `su2_first_rung_from_tenth_of_centred` (root 1976).

## What it proves
* `ballot`, `ballot_zero_zero`, `ballot_zero_succ`, `ballot_succ_zero`, `ballot_succ_succ`,
  `ballot_eq_zero`: the ballot triangle.
* `pow_eq_sum_ballot`, `charPlaq_pow_eq_sum`, `charPlaq_pow_eq_sum_range`: the powers of `χ`
  in the characters.
* `integrable_pow_mul_spinChar`, `integral_charPlaq_pow_mul_spinChar`: the Haar moments.
* `div_factorial_le`, `abs_exp_sub_taylor_le`: the remainder of the exponential series on
  `|x| ≤ (K + 1) / 2`.
* `tiltB`, `tiltB_zero`, `spinLevel_eq`, `spinLevel_zero`, `integral_abs_spinChar_le`,
  `abs_spinChar_le`, `abs_tiltB_sub_le`: the integral of the tilt against a character and its
  Taylor polynomial.
* `one_le_tiltZ`, `tiltPoly`, `tiltPoly_nonneg`, `tiltPoly_mono`, `abs_tiltB_le`,
  `abs_spinLevel_le`: a bound of every level on an interval.
* `spinLevel_one_eq`, `spinLevel_one_nonneg`, `spinLevel_one_mono`, `spinLevel_one_le`,
  `spinLevel_one_ge`: the level of the spin one half rises with the tilt, its bound at the end
  of an interval and a lower bound at a point.
* `ballot_two_ge`, `tiltPoly_two_sub_mono`, `spinLevel_two_le`: the level of the spin one on an
  interval.

## From which hypotheses
`2 κ̄ ≤ (K + 1) / 2` where a Taylor polynomial of order `K` is used.

## The domain of the theorems
SU(2), every spin, every order.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.BallotMomentsOfSU2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltN tiltZ_pos tiltN_mul_tiltZ_le su2_tiltN_nonneg)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The ballot triangle -/

section Ballot

/-- The ballot triangle: `ballot n m` is the number of times the spin `m / 2` stands in `n`
tensor factors of the spin one half. -/
def ballot : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => ballot n 1
  | n + 1, m + 1 => ballot n m + ballot n (m + 2)

theorem ballot_zero_zero : ballot 0 0 = 1 := by
  rw [ballot]

theorem ballot_zero_succ (m : ℕ) : ballot 0 (m + 1) = 0 := by
  rw [ballot]

theorem ballot_succ_zero (n : ℕ) : ballot (n + 1) 0 = ballot n 1 := by
  rw [ballot]

theorem ballot_succ_succ (n m : ℕ) : ballot (n + 1) (m + 1) = ballot n m + ballot n (m + 2) := by
  rw [ballot]

theorem ballot_eq_zero {n m : ℕ} (h : n < m) : ballot n m = 0 := by
  induction n generalizing m with
  | zero =>
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact ballot_zero_succ k
  | succ n ih =>
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have h1 : ballot n k = 0 := ih (by omega)
      have h2 : ballot n (k + 2) = 0 := ih (by omega)
      rw [ballot_succ_succ, h1, h2]

/-- **The powers in a family with the three-term rule.** If `S 0 = 1`, `S 1 = c` and
`c S (m + 1) = S (m + 2) + S m`, then `c ^ n` is the sum of `ballot n m` times `S m`. -/
theorem pow_eq_sum_ballot (c : ℝ) (S : ℕ → ℝ) (hS0 : S 0 = 1) (hS1 : S 1 = c)
    (hS : ∀ m, c * S (m + 1) = S (m + 2) + S m) (n : ℕ) :
    c ^ n = ∑ m ∈ Finset.range (n + 1), (ballot n m : ℝ) * S m := by
  induction n with
  | zero => simp [ballot_zero_zero, hS0]
  | succ n ih =>
      have hgoal : c ^ (n + 1) = ∑ m ∈ Finset.range (n + 1), (ballot n m : ℝ) * (c * S m) := by
        rw [pow_succ', ih, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have e1 : ∑ m ∈ Finset.range (n + 1), (ballot n m : ℝ) * (c * S m) =
          ∑ m ∈ Finset.range n, (ballot n (m + 1) : ℝ) * (S (m + 2) + S m) +
            (ballot n 0 : ℝ) * S 1 := by
        have h := Finset.sum_range_succ' (fun m ↦ (ballot n m : ℝ) * (c * S m)) n
        have h2 : ∑ m ∈ Finset.range n, (ballot n (m + 1) : ℝ) * (c * S (m + 1)) =
            ∑ m ∈ Finset.range n, (ballot n (m + 1) : ℝ) * (S (m + 2) + S m) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hS m]
        have h3 : (ballot n 0 : ℝ) * (c * S 0) = (ballot n 0 : ℝ) * S 1 := by
          rw [hS0, mul_one, hS1]
        rw [← h2, ← h3]
        exact h
      have e2 : ∑ j ∈ Finset.range (n + 2), (ballot (n + 1) j : ℝ) * S j =
          ∑ j ∈ Finset.range (n + 1),
              ((ballot n j : ℝ) + (ballot n (j + 2) : ℝ)) * S (j + 1) +
            (ballot n 1 : ℝ) * S 0 := by
        have h := Finset.sum_range_succ' (fun j ↦ (ballot (n + 1) j : ℝ) * S j) (n + 1)
        have h2 : ∑ j ∈ Finset.range (n + 1), (ballot (n + 1) (j + 1) : ℝ) * S (j + 1) =
            ∑ j ∈ Finset.range (n + 1),
              ((ballot n j : ℝ) + (ballot n (j + 2) : ℝ)) * S (j + 1) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [ballot_succ_succ, Nat.cast_add]
        have h3 : (ballot (n + 1) 0 : ℝ) * S 0 = (ballot n 1 : ℝ) * S 0 := by
          rw [ballot_succ_zero]
        rw [← h2, ← h3]
        exact h
      have e3 : ∑ j ∈ Finset.range (n + 1), (ballot n j : ℝ) * S (j + 1) =
          ∑ m ∈ Finset.range n, (ballot n (m + 1) : ℝ) * S (m + 2) + (ballot n 0 : ℝ) * S 1 :=
        Finset.sum_range_succ' (fun j ↦ (ballot n j : ℝ) * S (j + 1)) n
      have e4 : ∑ m ∈ Finset.range (n + 2), (ballot n (m + 1) : ℝ) * S m =
          ∑ j ∈ Finset.range (n + 1), (ballot n (j + 2) : ℝ) * S (j + 1) +
            (ballot n 1 : ℝ) * S 0 :=
        Finset.sum_range_succ' (fun m ↦ (ballot n (m + 1) : ℝ) * S m) (n + 1)
      have e5 : ∑ m ∈ Finset.range (n + 2), (ballot n (m + 1) : ℝ) * S m =
          ∑ m ∈ Finset.range n, (ballot n (m + 1) : ℝ) * S m := by
        have h := Finset.sum_range_succ (fun m ↦ (ballot n (m + 1) : ℝ) * S m) (n + 1)
        have h' := Finset.sum_range_succ (fun m ↦ (ballot n (m + 1) : ℝ) * S m) n
        have z1 : (ballot n (n + 1) : ℝ) = 0 := by
          rw [ballot_eq_zero (Nat.lt_succ_self n)]
          exact Nat.cast_zero
        have z2 : (ballot n (n + 1 + 1) : ℝ) = 0 := by
          rw [ballot_eq_zero (by omega)]
          exact Nat.cast_zero
        simp only [z1, z2, zero_mul, add_zero] at h h'
        exact h.trans h'
      have e6 : ∑ m ∈ Finset.range n, (ballot n (m + 1) : ℝ) * (S (m + 2) + S m) =
          ∑ m ∈ Finset.range n, (ballot n (m + 1) : ℝ) * S (m + 2) +
            ∑ m ∈ Finset.range n, (ballot n (m + 1) : ℝ) * S m := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have e7 : ∑ j ∈ Finset.range (n + 1),
            ((ballot n j : ℝ) + (ballot n (j + 2) : ℝ)) * S (j + 1) =
          ∑ j ∈ Finset.range (n + 1), (ballot n j : ℝ) * S (j + 1) +
            ∑ j ∈ Finset.range (n + 1), (ballot n (j + 2) : ℝ) * S (j + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      change c ^ (n + 1) = ∑ j ∈ Finset.range (n + 2), (ballot (n + 1) j : ℝ) * S j
      rw [hgoal, e1, e2, e6, e7, e3]
      linarith [e4, e5]

end Ballot

/-! ## Section 2. The powers of the character and the Haar moments -/

section Moments

/-- **The powers of the character of SU(2) in the characters of the spins.** -/
theorem charPlaq_pow_eq_sum (n : ℕ) (g : SU2Group) :
    χ g ^ n = ∑ m ∈ Finset.range (n + 1), (ballot n m : ℝ) * spinChar m g :=
  pow_eq_sum_ballot (χ g) (fun m ↦ spinChar m g) (spinChar_zero g) (spinChar_one g)
    (fun m ↦ charPlaq_mul_spinChar m g) n

/-- The same sum over any longer range. -/
theorem charPlaq_pow_eq_sum_range {n N : ℕ} (hN : n < N) (g : SU2Group) :
    χ g ^ n = ∑ m ∈ Finset.range N, (ballot n m : ℝ) * spinChar m g := by
  rw [charPlaq_pow_eq_sum n g]
  refine Finset.sum_subset (fun m hm ↦ ?_) fun m _ hm ↦ ?_
  · rw [Finset.mem_range] at hm ⊢
    omega
  · rw [Finset.mem_range] at hm
    have hz : ballot n m = 0 := ballot_eq_zero (by omega)
    rw [hz, Nat.cast_zero, zero_mul]

theorem integrable_pow_mul_spinChar (n m : ℕ) :
    Integrable (fun g : SU2Group ↦ χ g ^ n * spinChar m g) (probHaar SU2Group) :=
  (((continuous_charPlaq SU2Group su2FundRep).pow n).mul
    (continuous_spinChar m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The Haar moments of the character of SU(2)** against the characters of the spins are the
ballot numbers. -/
theorem integral_charPlaq_pow_mul_spinChar (n m : ℕ) :
    ∫ g, χ g ^ n * spinChar m g ∂(probHaar SU2Group) = (ballot n m : ℝ) := by
  induction n generalizing m with
  | zero =>
      have h1 : ∀ g : SU2Group, χ g ^ 0 * spinChar m g = spinChar m g * spinChar 0 g := fun g ↦ by
        rw [pow_zero, one_mul, spinChar_zero, mul_one]
      simp only [h1]
      cases m with
      | zero =>
          rw [integral_spinChar_mul_self, ballot_zero_zero]
          norm_num
      | succ k =>
          rw [integral_spinChar_mul_of_ne (Nat.succ_ne_zero k), ballot_zero_succ]
          norm_num
  | succ n ih =>
      cases m with
      | zero =>
          have h1 : ∀ g : SU2Group, χ g ^ (n + 1) * spinChar 0 g = χ g ^ n * spinChar 1 g :=
            fun g ↦ by
              rw [spinChar_zero, spinChar_one]
              ring
          simp only [h1]
          rw [ih 1, ballot_succ_zero]
      | succ k =>
          have h1 : ∀ g : SU2Group, χ g ^ (n + 1) * spinChar (k + 1) g =
              χ g ^ n * spinChar (k + 2) g + χ g ^ n * spinChar k g := fun g ↦ by
            rw [pow_succ, mul_assoc, charPlaq_mul_spinChar k g]
            ring
          simp only [h1]
          rw [integral_add (integrable_pow_mul_spinChar n (k + 2))
            (integrable_pow_mul_spinChar n k), ih (k + 2), ih k, ballot_succ_succ]
          push_cast
          ring

end Moments

/-! ## Section 3. The tilt against a character and its Taylor polynomial -/

section Taylor

theorem div_factorial_le {x y : ℝ} (h : x ≤ y) (n : ℕ) :
    x / (n.factorial : ℝ) ≤ y / (n.factorial : ℝ) := by
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_div_iff₀ hf hf]
  exact mul_le_mul_of_nonneg_right h hf.le

/-- The remainder of the exponential series of order `K` on `|x| ≤ (K + 1) / 2`. -/
theorem abs_exp_sub_taylor_le {x : ℝ} {K : ℕ} (hx : |x| ≤ ((K : ℝ) + 1) / 2) :
    |Real.exp x - ∑ n ∈ Finset.range K, x ^ n / (n.factorial : ℝ)| ≤
      2 * |x| ^ K / (K.factorial : ℝ) := by
  have hK : (0 : ℝ) < (K.succ : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hnorm : ‖(x : ℂ)‖ = |x| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hx' : ‖(x : ℂ)‖ / (K.succ : ℝ) ≤ 1 / 2 := by
    rw [hnorm, div_le_iff₀ hK]
    have h2 : ((K.succ : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [h2]
    linarith
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := K) hx'
  have hcast : Complex.exp (x : ℂ) - ∑ m ∈ Finset.range K, (x : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp x - ∑ n ∈ Finset.range K, x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hnorm] at h
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
  calc |Real.exp x - ∑ n ∈ Finset.range K, x ^ n / (n.factorial : ℝ)|
      ≤ |x| ^ K / (K.factorial : ℝ) * 2 := h
    _ = 2 * |x| ^ K / (K.factorial : ℝ) := by ring

/-- The integral of the tilt `exp (κ χ)` against the character of the spin `m / 2`. -/
def tiltB (m : ℕ) (κ : ℝ) : ℝ :=
  ∫ g, Real.exp (κ * χ g) * spinChar m g ∂(probHaar SU2Group)

theorem tiltB_zero (κ : ℝ) : tiltB 0 κ = tiltZ χ κ := by
  unfold tiltB tiltZ
  simp only [spinChar_zero, mul_one]

theorem spinLevel_eq (m : ℕ) (κ : ℝ) :
    spinLevel m κ = tiltB m κ / (((m : ℝ) + 1) * tiltZ χ κ) := rfl

theorem spinLevel_zero (κ : ℝ) : spinLevel 0 κ = 1 := by
  have hZ : tiltZ χ κ ≠ 0 := (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) κ).ne'
  rw [spinLevel_eq, tiltB_zero, Nat.cast_zero, zero_add, one_mul, div_self hZ]

/-- The Haar integral of the size of a character is at most one. -/
theorem integral_abs_spinChar_le (m : ℕ) :
    ∫ g, |spinChar m g| ∂(probHaar SU2Group) ≤ 1 := by
  have hc : Continuous fun g : SU2Group ↦ |spinChar m g| := (continuous_spinChar m).abs
  have hc2 : Continuous fun g : SU2Group ↦ (1 + spinChar m g * spinChar m g) / 2 :=
    (continuous_const.add ((continuous_spinChar m).mul (continuous_spinChar m))).div_const 2
  have hle : ∫ g, |spinChar m g| ∂(probHaar SU2Group) ≤
      ∫ g, (1 + spinChar m g * spinChar m g) / 2 ∂(probHaar SU2Group) :=
    integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun g ↦ by
        change |spinChar m g| ≤ (1 + spinChar m g * spinChar m g) / 2
        have h1 : 0 ≤ (|spinChar m g| - 1) ^ 2 := sq_nonneg _
        have h2 : |spinChar m g| ^ 2 = spinChar m g * spinChar m g := by
          rw [sq_abs]
          ring
        nlinarith [h1, h2]
  have hval : ∫ g, (1 + spinChar m g * spinChar m g) / 2 ∂(probHaar SU2Group) = 1 := by
    have hi : Integrable (fun g : SU2Group ↦ spinChar m g * spinChar m g)
        (probHaar SU2Group) :=
      ((continuous_spinChar m).mul (continuous_spinChar m)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ _ : SU2Group, (1 : ℝ) ∂(probHaar SU2Group) = 1 := by simp
    rw [integral_div, integral_add (integrable_const _) hi, integral_spinChar_mul_self, h1]
    norm_num
  exact hle.trans hval.le

/-- The character of the spin `m / 2` is at most its dimension in size. -/
theorem abs_spinChar_le (m : ℕ) (g : SU2Group) : |spinChar m g| ≤ (m : ℝ) + 1 := by
  have h := abs_charPlaq_le_dim SU2Group (spinRep m) g
  have e : charPlaq SU2Group (spinRep m) g = spinChar m g := by
    unfold charPlaq
    rw [spinRep_char, Complex.ofReal_re]
  rw [e] at h
  exact_mod_cast h

/-- The Taylor polynomial of order `K` of the integral of the tilt against the character of the
spin `m / 2`: the ballot numbers over the factorials. -/
def tiltPoly (K m : ℕ) (κ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range K, κ ^ n / (n.factorial : ℝ) * (ballot n m : ℝ)

theorem tiltPoly_nonneg (K m : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ tiltPoly K m κ :=
  Finset.sum_nonneg fun n _ ↦
    mul_nonneg (div_nonneg (pow_nonneg hκ n) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem tiltPoly_mono (K m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    tiltPoly K m a ≤ tiltPoly K m b :=
  Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_right (div_factorial_le (pow_le_pow_left₀ ha hab n) n)
      (Nat.cast_nonneg _)

/-- **The integral of the tilt against a character is within `2 (2 |κ|)^K / K!` of its Taylor
polynomial of order `K`**, when `2 |κ| ≤ (K + 1) / 2`. -/
theorem abs_tiltB_sub_le (m : ℕ) {K : ℕ} {κ : ℝ} (hκ : 2 * |κ| ≤ ((K : ℝ) + 1) / 2) :
    |tiltB m κ - tiltPoly K m κ| ≤ 2 * (2 * |κ|) ^ K / (K.factorial : ℝ) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  set ε : ℝ := 2 * (2 * |κ|) ^ K / (K.factorial : ℝ) with hε
  have hε0 : 0 ≤ ε := by
    rw [hε]
    positivity
  -- the Taylor polynomial as an integral
  have hterm : ∀ n : ℕ, ∫ g, (κ * χ g) ^ n / (n.factorial : ℝ) * spinChar m g
      ∂(probHaar SU2Group) = κ ^ n / (n.factorial : ℝ) * (ballot n m : ℝ) := by
    intro n
    have h1 : ∀ g : SU2Group, (κ * χ g) ^ n / (n.factorial : ℝ) * spinChar m g =
        κ ^ n / (n.factorial : ℝ) * (χ g ^ n * spinChar m g) := fun g ↦ by
      rw [mul_pow]
      ring
    simp only [h1]
    rw [integral_const_mul, integral_charPlaq_pow_mul_spinChar]
  have hci : ∀ n : ℕ, Integrable
      (fun g : SU2Group ↦ (κ * χ g) ^ n / (n.factorial : ℝ) * spinChar m g)
      (probHaar SU2Group) := fun n ↦
    ((((continuous_const.mul hχc).pow n).div_const _).mul
      (continuous_spinChar m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoly : tiltPoly K m κ = ∫ g, (∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ)) *
      spinChar m g ∂(probHaar SU2Group) := by
    unfold tiltPoly
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun n _ ↦ hci n]
    exact (Finset.sum_congr rfl fun n _ ↦ hterm n).symm
  have hcT : Continuous fun g : SU2Group ↦
      (∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ)) * spinChar m g :=
    (continuous_finsetSum _ fun n _ ↦ ((continuous_const.mul hχc).pow n).div_const _).mul
      (continuous_spinChar m)
  have hcE : Continuous fun g : SU2Group ↦ Real.exp (κ * χ g) * spinChar m g :=
    (Real.continuous_exp.comp (continuous_const.mul hχc)).mul (continuous_spinChar m)
  have hdiff : tiltB m κ - tiltPoly K m κ = ∫ g, (Real.exp (κ * χ g) -
      ∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ)) * spinChar m g
      ∂(probHaar SU2Group) := by
    rw [hpoly]
    unfold tiltB
    rw [← integral_sub (hcE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcT.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change Real.exp (κ * χ g) * spinChar m g -
        (∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ)) * spinChar m g =
      (Real.exp (κ * χ g) - ∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ)) *
        spinChar m g
    ring
  -- the pointwise bound
  have hpt : ∀ g : SU2Group, |(Real.exp (κ * χ g) -
      ∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ)) * spinChar m g| ≤
      ε * |spinChar m g| := by
    intro g
    have hab : |κ * χ g| ≤ 2 * |κ| := by
      rw [abs_mul]
      calc |κ| * |χ g| ≤ |κ| * 2 :=
            mul_le_mul_of_nonneg_left (su2_abs_charPlaq_le_two g) (abs_nonneg κ)
        _ = 2 * |κ| := by ring
    have h1 := abs_exp_sub_taylor_le (x := κ * χ g) (K := K) (hab.trans hκ)
    have h3 : 2 * |κ * χ g| ^ K / (K.factorial : ℝ) ≤ ε := by
      rw [hε]
      have hp : |κ * χ g| ^ K ≤ (2 * |κ|) ^ K := pow_le_pow_left₀ (abs_nonneg _) hab K
      exact div_factorial_le (by linarith) K
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h1.trans h3) (abs_nonneg _)
  have hcD : Continuous fun g : SU2Group ↦ (Real.exp (κ * χ g) -
      ∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ)) * spinChar m g :=
    ((Real.continuous_exp.comp (continuous_const.mul hχc)).sub
      (continuous_finsetSum _ fun n _ ↦ ((continuous_const.mul hχc).pow n).div_const _)).mul
      (continuous_spinChar m)
  have hcA : Continuous fun g : SU2Group ↦ ε * |spinChar m g| :=
    continuous_const.mul (continuous_spinChar m).abs
  rw [hdiff]
  calc |∫ g, (Real.exp (κ * χ g) - ∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ)) *
        spinChar m g ∂(probHaar SU2Group)|
      ≤ ∫ g, |(Real.exp (κ * χ g) - ∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ)) *
        spinChar m g| ∂(probHaar SU2Group) := abs_integral_le_integral_abs
    _ ≤ ∫ g, ε * |spinChar m g| ∂(probHaar SU2Group) :=
        integral_mono
          (hcD.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hcA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hpt
    _ = ε * ∫ g, |spinChar m g| ∂(probHaar SU2Group) := integral_const_mul _ _
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (integral_abs_spinChar_le m) hε0
    _ = ε := mul_one ε

end Taylor

/-! ## Section 4. The levels on an interval -/

section Levels

/-- The total of the tilt is at least one. -/
theorem one_le_tiltZ (κ : ℝ) : 1 ≤ tiltZ χ κ := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hc1 : Continuous fun g : SU2Group ↦ κ * χ g + 1 := (continuous_const.mul hχc).add
    continuous_const
  have hc2 : Continuous fun g : SU2Group ↦ Real.exp (κ * χ g) :=
    Real.continuous_exp.comp (continuous_const.mul hχc)
  have hle : ∫ g, (κ * χ g + 1) ∂(probHaar SU2Group) ≤
      ∫ g, Real.exp (κ * χ g) ∂(probHaar SU2Group) :=
    integral_mono (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun g ↦ Real.add_one_le_exp _
  have hval : ∫ g, (κ * χ g + 1) ∂(probHaar SU2Group) = 1 := by
    have hi : Integrable (fun g : SU2Group ↦ κ * χ g) (probHaar SU2Group) :=
      (continuous_const.mul hχc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add hi (integrable_const _), integral_const_mul,
      Aperanton.PlaquetteSliceCumulant4D.su2_haar_char, integral_const]
    simp
  unfold tiltZ
  rw [← hval]
  exact hle

/-- **A bound of the integral of the tilt against a character on an interval**: the Taylor
polynomial and the remainder at the end of the interval. -/
theorem abs_tiltB_le (m : ℕ) {K : ℕ} {κ κ' : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ κ')
    (hK : 2 * κ' ≤ ((K : ℝ) + 1) / 2) :
    |tiltB m κ| ≤ tiltPoly K m κ' + 2 * (2 * κ') ^ K / (K.factorial : ℝ) := by
  have habs : |κ| = κ := abs_of_nonneg hκ0
  have h1 := abs_tiltB_sub_le m (K := K) (κ := κ) (by rw [habs]; linarith)
  rw [habs] at h1
  have h2 : tiltPoly K m κ ≤ tiltPoly K m κ' := tiltPoly_mono K m hκ0 hκ
  have h3 : 2 * (2 * κ) ^ K / (K.factorial : ℝ) ≤ 2 * (2 * κ') ^ K / (K.factorial : ℝ) := by
    have hp : (2 * κ) ^ K ≤ (2 * κ') ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
    exact div_factorial_le (by linarith) K
  have h4 := tiltPoly_nonneg K m hκ0
  have h5 := abs_le.mp h1
  exact abs_le.mpr ⟨by linarith [h5.1, tiltPoly_nonneg K m (hκ0.trans hκ),
    (show (0 : ℝ) ≤ 2 * (2 * κ') ^ K / (K.factorial : ℝ) by
      have : 0 ≤ κ' := hκ0.trans hκ
      positivity)], by linarith [h5.2]⟩

/-- **A bound of every level on an interval**, with no ratio: the total of the tilt is at least
one. -/
theorem abs_spinLevel_le (m : ℕ) {K : ℕ} {κ κ' : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ κ')
    (hK : 2 * κ' ≤ ((K : ℝ) + 1) / 2) :
    |spinLevel m κ| ≤
      (tiltPoly K m κ' + 2 * (2 * κ') ^ K / (K.factorial : ℝ)) / ((m : ℝ) + 1) := by
  have hZ := one_le_tiltZ κ
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hB := abs_tiltB_le m hκ0 hκ hK
  have hB0 : 0 ≤ tiltPoly K m κ' + 2 * (2 * κ') ^ K / (K.factorial : ℝ) :=
    (abs_nonneg _).trans hB
  rw [spinLevel_eq, abs_div, abs_of_pos (mul_pos hm (by linarith))]
  rw [div_le_div_iff₀ (mul_pos hm (by linarith)) hm]
  calc |tiltB m κ| * ((m : ℝ) + 1)
      ≤ (tiltPoly K m κ' + 2 * (2 * κ') ^ K / (K.factorial : ℝ)) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hB hm.le
    _ ≤ (tiltPoly K m κ' + 2 * (2 * κ') ^ K / (K.factorial : ℝ)) *
        (((m : ℝ) + 1) * tiltZ χ κ) := by
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hm.le hZ) hB0

/-- The level of the spin one half is the ratio of root 1985. -/
theorem spinLevel_one_eq (κ : ℝ) : spinLevel 1 κ = tiltN χ κ / (2 * tiltZ χ κ) := by
  have h1 : tiltB 1 κ = tiltN χ κ := by
    unfold tiltB tiltN
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change Real.exp (κ * χ g) * spinChar 1 g = χ g * Real.exp (κ * χ g)
    rw [spinChar_one]
    ring
  rw [spinLevel_eq, h1]
  norm_num

theorem spinLevel_one_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ spinLevel 1 κ := by
  rw [spinLevel_one_eq]
  exact div_nonneg (su2_tiltN_nonneg hκ)
    (by linarith [one_le_tiltZ κ])

/-- **(B1) for the spin one half**: the level rises with the tilt. -/
theorem spinLevel_one_mono {a b : ℝ} (hab : a ≤ b) : spinLevel 1 a ≤ spinLevel 1 b := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hZa := tiltZ_pos hχc a
  have hZb := tiltZ_pos hχc b
  rw [spinLevel_one_eq, spinLevel_one_eq, div_le_div_iff₀ (by linarith) (by linarith)]
  have h := tiltN_mul_tiltZ_le hχc hab
  nlinarith [h]

/-- The level of the spin one half on an interval, from the two Taylor polynomials at its
end. -/
theorem spinLevel_one_le {K : ℕ} {κ κ' ρ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ κ')
    (hK : 2 * κ' ≤ ((K : ℝ) + 1) / 2)
    (hnum : tiltPoly K 1 κ' + 2 * (2 * κ') ^ K / (K.factorial : ℝ) ≤
      2 * ρ * (tiltPoly K 0 κ' - 2 * (2 * κ') ^ K / (K.factorial : ℝ)))
    (hden : 0 < tiltPoly K 0 κ' - 2 * (2 * κ') ^ K / (K.factorial : ℝ)) :
    spinLevel 1 κ ≤ ρ := by
  have hκ'0 : 0 ≤ κ' := hκ0.trans hκ
  have habs : |κ'| = κ' := abs_of_nonneg hκ'0
  refine (spinLevel_one_mono hκ).trans ?_
  have h1 := abs_le.mp (abs_tiltB_sub_le 1 (K := K) (κ := κ') (by rw [habs]; exact hK))
  have h0 := abs_le.mp (abs_tiltB_sub_le 0 (K := K) (κ := κ') (by rw [habs]; exact hK))
  rw [habs] at h1 h0
  rw [tiltB_zero] at h0
  have hZ : 0 < tiltZ χ κ' := by linarith [h0.1]
  have hρ : 0 ≤ ρ := by
    by_contra hneg
    have hneg' := not_le.mp hneg
    have hp1 := tiltPoly_nonneg K 1 hκ'0
    have he : 0 ≤ 2 * (2 * κ') ^ K / (K.factorial : ℝ) := by positivity
    have hprod := mul_pos (neg_pos.mpr hneg') hden
    linarith [hnum, hp1, he, hprod]
  rw [spinLevel_eq, div_le_iff₀ (mul_pos (by positivity) hZ)]
  have hmul : 2 * ρ * (tiltPoly K 0 κ' - 2 * (2 * κ') ^ K / (K.factorial : ℝ)) ≤
      2 * ρ * tiltZ χ κ' := mul_le_mul_of_nonneg_left (by linarith [h0.1]) (by linarith)
  push_cast
  nlinarith [h1.2, hnum, hmul]

/-- A lower bound of the level of the spin one half at a point, from the two Taylor
polynomials. -/
theorem spinLevel_one_ge {K : ℕ} {κ ρ : ℝ} (hκ0 : 0 ≤ κ) (hK : 2 * κ ≤ ((K : ℝ) + 1) / 2)
    (hρ : 0 ≤ ρ)
    (hnum : 2 * ρ * (tiltPoly K 0 κ + 2 * (2 * κ) ^ K / (K.factorial : ℝ)) ≤
      tiltPoly K 1 κ - 2 * (2 * κ) ^ K / (K.factorial : ℝ)) :
    ρ ≤ spinLevel 1 κ := by
  have habs : |κ| = κ := abs_of_nonneg hκ0
  have h1 := abs_le.mp (abs_tiltB_sub_le 1 (K := K) (κ := κ) (by rw [habs]; exact hK))
  have h0 := abs_le.mp (abs_tiltB_sub_le 0 (K := K) (κ := κ) (by rw [habs]; exact hK))
  rw [habs] at h1 h0
  rw [tiltB_zero] at h0
  have hZ : 0 < tiltZ χ κ := by linarith [one_le_tiltZ κ]
  rw [spinLevel_eq, le_div_iff₀ (mul_pos (by positivity) hZ)]
  have hmul : 2 * ρ * tiltZ χ κ ≤
      2 * ρ * (tiltPoly K 0 κ + 2 * (2 * κ) ^ K / (K.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith [h0.2]) (by linarith)
  push_cast
  linarith [h1.1, hnum, hmul]

/-- From the second row on, the ballot number of the spin one is at least the one of the spin
zero. -/
theorem ballot_two_ge (n : ℕ) : ballot (n + 2) 0 ≤ ballot (n + 2) 2 := by
  have h1 : ballot (n + 2) 0 = ballot (n + 1) 1 := ballot_succ_zero (n + 1)
  have h2 : ballot (n + 2) 2 = ballot (n + 1) 1 + ballot (n + 1) 3 := ballot_succ_succ (n + 1) 1
  rw [h1, h2]
  exact Nat.le_add_right _ _

/-- For `0 ≤ ρ ≤ 1/3` the Taylor polynomial of the spin one minus `3 ρ` times the one of the
spin zero rises on `κ ≥ 0`: its coefficients after the first are not negative. -/
theorem tiltPoly_two_sub_mono {K : ℕ} {a b ρ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hρ : 3 * ρ ≤ 1) :
    tiltPoly K 2 a - 3 * ρ * tiltPoly K 0 a ≤ tiltPoly K 2 b - 3 * ρ * tiltPoly K 0 b := by
  unfold tiltPoly
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hc : 0 ≤ (ballot n 2 : ℝ) - 3 * ρ * (ballot n 0 : ℝ) ∨ n = 0 := by
    rcases n with _ | _ | k
    · exact Or.inr rfl
    · left
      have h1 : ballot (0 + 1) 2 = 0 := ballot_eq_zero (by omega)
      have h2 : ballot (0 + 1) 0 = 0 := by
        rw [ballot_succ_zero]
        exact ballot_zero_succ 0
      rw [h1, h2]
      simp
    · left
      have h' : (ballot (k + 1 + 1) 0 : ℝ) ≤ (ballot (k + 1 + 1) 2 : ℝ) := by
        exact_mod_cast ballot_two_ge k
      have h0 : (0 : ℝ) ≤ (ballot (k + 1 + 1) 0 : ℝ) := Nat.cast_nonneg _
      have hprod := mul_nonneg h0 (sub_nonneg.mpr hρ)
      linarith [hprod, h']
  rcases hc with hc | rfl
  · have hp : a ^ n / (n.factorial : ℝ) ≤ b ^ n / (n.factorial : ℝ) :=
      div_factorial_le (pow_le_pow_left₀ ha hab n) n
    have key := mul_le_mul_of_nonneg_right hp hc
    calc a ^ n / (n.factorial : ℝ) * (ballot n 2 : ℝ) -
          3 * ρ * (a ^ n / (n.factorial : ℝ) * (ballot n 0 : ℝ))
        = a ^ n / (n.factorial : ℝ) * ((ballot n 2 : ℝ) - 3 * ρ * (ballot n 0 : ℝ)) := by ring
      _ ≤ b ^ n / (n.factorial : ℝ) * ((ballot n 2 : ℝ) - 3 * ρ * (ballot n 0 : ℝ)) := key
      _ = b ^ n / (n.factorial : ℝ) * (ballot n 2 : ℝ) -
          3 * ρ * (b ^ n / (n.factorial : ℝ) * (ballot n 0 : ℝ)) := by ring
  · simp

/-- **The level of the spin one on an interval**, from the two Taylor polynomials at its
end. -/
theorem spinLevel_two_le {K : ℕ} {κ κ' ρ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ κ')
    (hK : 2 * κ' ≤ ((K : ℝ) + 1) / 2) (hρ0 : 0 ≤ ρ) (hρ : 3 * ρ ≤ 1)
    (hnum : tiltPoly K 2 κ' + (1 + 3 * ρ) * (2 * (2 * κ') ^ K / (K.factorial : ℝ)) ≤
      3 * ρ * tiltPoly K 0 κ') :
    |spinLevel 2 κ| ≤ ρ := by
  have habs : |κ| = κ := abs_of_nonneg hκ0
  have hεκ : 2 * (2 * κ) ^ K / (K.factorial : ℝ) ≤ 2 * (2 * κ') ^ K / (K.factorial : ℝ) := by
    have hp : (2 * κ) ^ K ≤ (2 * κ') ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
    exact div_factorial_le (by linarith) K
  have h2 := abs_le.mp (abs_tiltB_sub_le 2 (K := K) (κ := κ) (by rw [habs]; linarith))
  have h0 := abs_le.mp (abs_tiltB_sub_le 0 (K := K) (κ := κ) (by rw [habs]; linarith))
  rw [habs] at h2 h0
  rw [tiltB_zero] at h0
  have hmono := tiltPoly_two_sub_mono (K := K) hκ0 hκ hρ
  have hZ := one_le_tiltZ κ
  have hP2 := tiltPoly_nonneg K 2 hκ0
  have hA : ρ * (tiltPoly K 0 κ - 2 * (2 * κ) ^ K / (K.factorial : ℝ)) ≤ ρ * tiltZ χ κ :=
    mul_le_mul_of_nonneg_left (by linarith [h0.1]) hρ0
  have hB : ρ * (2 * (2 * κ) ^ K / (K.factorial : ℝ)) ≤
      ρ * (2 * (2 * κ') ^ K / (K.factorial : ℝ)) := mul_le_mul_of_nonneg_left hεκ hρ0
  have hC : ρ * 1 ≤ ρ * tiltZ χ κ := mul_le_mul_of_nonneg_left hZ hρ0
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  have hden : (0 : ℝ) < 3 * tiltZ χ κ := by linarith
  rw [spinLevel_eq, h3, abs_le]
  constructor
  · rw [le_div_iff₀ hden]
    linarith [h2.1]
  · rw [div_le_iff₀ hden]
    linarith [h2.2]

end Levels

end

end Aperanton.BallotMomentsOfSU2
