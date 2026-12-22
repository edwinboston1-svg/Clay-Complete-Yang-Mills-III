/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ChainRuleForTheSpinCharactersOfASquareOfSU2OnTheSlice4D
import Aperanton.MomentsOfTheCharacterOfSU2AreBallotNumbersAndTheLevelsOfATilt4D

/-!
# The mean of the character of a square of SU(2) on the slice, the links off it given

## What it binds
`condList`, `sqLinks`, `sqE`, `condList_sq_eq`, `integral_condList` of root 1997;
`su2_sqE_spinChar`, `sqE_add`, `sqE_sum`, `abs_sqE_le` of root 2000; `ballot`, `tiltPoly`,
`charPlaq_pow_eq_sum_range`, `abs_exp_sub_taylor_le`, `spinLevel_one_le`, `spinLevel_two_le`,
`abs_spinLevel_le` of root 1999; `spatW` of `Aperanton.BondMoveDecimation4D`; `wilsonP` of
`Aperanton.LayerBlockSplit4D`.

## The statement it supplies
Lemma S of `hand_20261210b/d2_1221/PROOF.md` (section 4) on the window of the first rung: for
SU(2) at Wilson's weight with `0.32956 ≤ β ≤ 0.32957` on a slice of even sides at least three,
for every square `p` and every field, the mean of the character `χ` of the holonomy of `p`
over the four links of `p`, the links off `p` given, lies in `[0.2575, 0.3872]`, and the mean
of `χ²` lies in `[1.0301, 1.0747]`. With it, for a continuous `Φ` free of the links of `p`,
the integral of `(χ_p − 0.32235) Φ` against the weight of the slice is at most `0.06485` times
the integral of `|Φ|`. The corner values by the series are `0.2575315` and `0.3871277` on this
window. The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred`
(root 1976) and its form with the bar `1/50` (root 1994).

## What it proves
* `ballot_tab`: the ballot triangle to the row thirteen.
* `shiftPoly`, `shiftPoly_nonneg`, `shiftPoly_mono`, `pow_mul_taylor_eq`: a power of `χ` times
  the Taylor polynomial of `exp (β χ)` in the characters.
* `level_one_le`, `level_two_le`, `level_three_le`, `level_four_le`, `level_high_le`: the levels
  of the spins on `0 ≤ κ ≤ 0.98871`.
* `shiftPoly_upper`, `shiftPoly_lower`: the coefficients on the window.
* `mul_le_mul_of_abs_le`, `abs_mul_le_of_nonneg`, `square_core`: the two ratios from the
  coefficients, the sizes of the means of the characters and the remainders.
* `continuous_wilsonP`, `su2_sqE_pow_exp`: the integral over the four links of
  `χ^k exp (β χ)` as a finite sum over the spins and a remainder.
* `su2_square_mean_bounds`: Lemma S.
* `su2_integral_square_sub_le`: the square against a function free of its links.
* `su2_integral_square_moments_le`: the first two moments of a square against a non-negative
  function free of its links.

## From which hypotheses
`32956/100000 ≤ β ≤ 32957/100000`; the sides of the slice are even and at least three.

## The domain of the theorems
SU(2) at Wilson's weight on the window of the first rung.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SquareMeanOfSU2OnTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The ballot triangle and the coefficients -/

section Coefficients

set_option maxRecDepth 100000 in
/-- The ballot triangle to the row thirteen: the entries the bounds below use. -/
theorem ballot_tab :
    ballot 0 0 = 1 ∧ ballot 0 1 = 0 ∧ ballot 0 2 = 0 ∧ ballot 0 3 = 0 ∧ ballot 0 4 = 0 ∧
    ballot 0 5 = 0 ∧ ballot 0 6 = 0 ∧ ballot 0 7 = 0 ∧ ballot 0 8 = 0 ∧ ballot 0 9 = 0 ∧
    ballot 1 0 = 0 ∧ ballot 1 1 = 1 ∧ ballot 1 2 = 0 ∧ ballot 1 3 = 0 ∧ ballot 1 4 = 0 ∧
    ballot 1 5 = 0 ∧ ballot 1 6 = 0 ∧ ballot 1 7 = 0 ∧ ballot 1 8 = 0 ∧ ballot 1 9 = 0 ∧
    ballot 2 0 = 1 ∧ ballot 2 1 = 0 ∧ ballot 2 2 = 1 ∧ ballot 2 3 = 0 ∧ ballot 2 4 = 0 ∧
    ballot 2 5 = 0 ∧ ballot 2 6 = 0 ∧ ballot 2 7 = 0 ∧ ballot 2 8 = 0 ∧ ballot 2 9 = 0 ∧
    ballot 3 0 = 0 ∧ ballot 3 1 = 2 ∧ ballot 3 2 = 0 ∧ ballot 3 3 = 1 ∧ ballot 3 4 = 0 ∧
    ballot 3 5 = 0 ∧ ballot 3 6 = 0 ∧ ballot 3 7 = 0 ∧ ballot 3 8 = 0 ∧ ballot 3 9 = 0 ∧
    ballot 4 0 = 2 ∧ ballot 4 1 = 0 ∧ ballot 4 2 = 3 ∧ ballot 4 3 = 0 ∧ ballot 4 4 = 1 ∧
    ballot 4 5 = 0 ∧ ballot 4 6 = 0 ∧ ballot 4 7 = 0 ∧ ballot 4 8 = 0 ∧ ballot 4 9 = 0 ∧
    ballot 5 0 = 0 ∧ ballot 5 1 = 5 ∧ ballot 5 2 = 0 ∧ ballot 5 3 = 4 ∧ ballot 5 4 = 0 ∧
    ballot 5 5 = 1 ∧ ballot 5 6 = 0 ∧ ballot 5 7 = 0 ∧ ballot 5 8 = 0 ∧ ballot 5 9 = 0 ∧
    ballot 6 0 = 5 ∧ ballot 6 1 = 0 ∧ ballot 6 2 = 9 ∧ ballot 6 3 = 0 ∧ ballot 6 4 = 5 ∧
    ballot 6 5 = 0 ∧ ballot 6 6 = 1 ∧ ballot 6 7 = 0 ∧ ballot 6 8 = 0 ∧ ballot 6 9 = 0 ∧
    ballot 7 0 = 0 ∧ ballot 7 1 = 14 ∧ ballot 7 2 = 0 ∧ ballot 7 3 = 14 ∧ ballot 7 4 = 0 ∧
    ballot 7 5 = 6 ∧ ballot 7 6 = 0 ∧ ballot 7 7 = 1 ∧ ballot 7 8 = 0 ∧ ballot 7 9 = 0 ∧
    ballot 8 0 = 14 ∧ ballot 8 1 = 0 ∧ ballot 8 2 = 28 ∧ ballot 8 3 = 0 ∧ ballot 8 4 = 20 ∧
    ballot 8 5 = 0 ∧ ballot 8 6 = 7 ∧ ballot 8 7 = 0 ∧ ballot 8 8 = 1 ∧ ballot 8 9 = 0 ∧
    ballot 9 0 = 0 ∧ ballot 9 1 = 42 ∧ ballot 9 2 = 0 ∧ ballot 9 3 = 48 ∧ ballot 9 4 = 0 ∧
    ballot 9 5 = 27 ∧ ballot 9 6 = 0 ∧ ballot 9 7 = 8 ∧ ballot 9 8 = 0 ∧ ballot 9 9 = 1 ∧
    ballot 10 0 = 42 ∧ ballot 10 1 = 0 ∧ ballot 10 2 = 90 ∧ ballot 11 0 = 0 ∧
    ballot 11 1 = 132 ∧ ballot 11 2 = 0 ∧ ballot 12 0 = 132 ∧ ballot 12 1 = 0 ∧
    ballot 12 2 = 297 ∧ ballot 13 0 = 0 ∧ ballot 13 1 = 429 ∧ ballot 13 2 = 0 ∧
    ballot 10 3 = 0 ∧ ballot 10 4 = 75 ∧ ballot 11 3 = 165 ∧ ballot 11 4 = 0 := by
  refine ⟨
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> decide

/-- The coefficient of the character of the spin `m / 2` in `χ^k` times the Taylor polynomial
of order `K` of `exp (β χ)`. -/
def shiftPoly (K k m : ℕ) (β : ℝ) : ℝ :=
  ∑ n ∈ Finset.range K, β ^ n / (n.factorial : ℝ) * (ballot (n + k) m : ℝ)

theorem shiftPoly_nonneg (K k m : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ shiftPoly K k m β :=
  Finset.sum_nonneg fun n _ ↦
    mul_nonneg (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem shiftPoly_mono (K k m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    shiftPoly K k m a ≤ shiftPoly K k m b :=
  Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_right (div_factorial_le (pow_le_pow_left₀ ha hab n) n)
      (Nat.cast_nonneg _)

/-- **A power of the character times the Taylor polynomial of `exp (β χ)`, in the characters
of the spins.** -/
theorem pow_mul_taylor_eq (K k N : ℕ) (hN : K + k ≤ N) (β : ℝ) (g : SU2Group) :
    χ g ^ k * ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ) =
      ∑ m ∈ Finset.range N, shiftPoly K k m β * spinChar m g := by
  have hL : χ g ^ k * ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ) =
      ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range N,
        β ^ n / (n.factorial : ℝ) * (ballot (n + k) m : ℝ) * spinChar m g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : n + k < N := by
      rw [Finset.mem_range] at hn
      omega
    have hpow := charPlaq_pow_eq_sum_range hn' g
    calc χ g ^ k * ((β * χ g) ^ n / (n.factorial : ℝ))
        = β ^ n / (n.factorial : ℝ) * χ g ^ (n + k) := by
          rw [mul_pow, pow_add]
          ring
      _ = β ^ n / (n.factorial : ℝ) *
            ∑ m ∈ Finset.range N, (ballot (n + k) m : ℝ) * spinChar m g := by rw [hpow]
      _ = ∑ m ∈ Finset.range N,
            β ^ n / (n.factorial : ℝ) * (ballot (n + k) m : ℝ) * spinChar m g := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hR : ∑ m ∈ Finset.range N, shiftPoly K k m β * spinChar m g =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range K,
        β ^ n / (n.factorial : ℝ) * (ballot (n + k) m : ℝ) * spinChar m g := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    unfold shiftPoly
    rw [Finset.sum_mul]
  rw [hL, hR, Finset.sum_comm]

end Coefficients

/-! ## Section 2. The levels on `0 ≤ κ ≤ 0.98871` -/

section Levels

theorem level_one_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 98871 / 100000) :
    spinLevel 1 κ ≤ 42944 / 100000 :=
  spinLevel_one_le (K := 14) h0 h (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

theorem level_two_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 98871 / 100000) :
    |spinLevel 2 κ| ≤ 13132 / 100000 :=
  spinLevel_two_le (K := 14) h0 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

theorem level_three_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 98871 / 100000) :
    |spinLevel 3 κ| ≤ 1 / 20 :=
  (abs_spinLevel_le 3 (K := 12) h0 h (by norm_num)).trans (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

theorem level_four_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 98871 / 100000) :
    |spinLevel 4 κ| ≤ 1 / 100 :=
  (abs_spinLevel_le 4 (K := 12) h0 h (by norm_num)).trans (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

theorem level_high_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 98871 / 100000) {m : ℕ} (hm : 5 ≤ m)
    (hm' : m < 10) : |spinLevel m κ| ≤ 9 / 100 := by
  interval_cases m
  · exact (abs_spinLevel_le 5 (K := 5) h0 h (by norm_num)).trans (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  · exact (abs_spinLevel_le 6 (K := 6) h0 h (by norm_num)).trans (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  · exact (abs_spinLevel_le 7 (K := 7) h0 h (by norm_num)).trans (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  · exact (abs_spinLevel_le 8 (K := 8) h0 h (by norm_num)).trans (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  · exact (abs_spinLevel_le 9 (K := 9) h0 h (by norm_num)).trans (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

end Levels

/-! ## Section 3. The coefficients on the window -/

section Window

theorem shiftPoly_upper {β : ℝ} (h0 : 0 ≤ β) (h : β ≤ 32957 / 100000) :
    shiftPoly 8 0 0 β ≤ 10553002177 / 10000000000 ∧ shiftPoly 8 0 1 β ≤ 854163529 / 2500000000 ∧
    shiftPoly 8 0 2 β ≤ 557988999 / 10000000000 ∧ shiftPoly 8 0 3 β ≤ 60968937 / 10000000000 ∧
    shiftPoly 8 0 4 β ≤ 250231 / 500000000 ∧ shiftPoly 8 0 5 β ≤ 329037 / 10000000000 ∧
    shiftPoly 8 0 6 β ≤ 8899 / 5000000000 ∧ shiftPoly 8 0 7 β ≤ 419 / 5000000000 ∧
    shiftPoly 8 0 8 β ≤ 0 ∧ shiftPoly 8 0 9 β ≤ 0 ∧ shiftPoly 8 1 0 β ≤ 854163529 / 2500000000 ∧
    shiftPoly 8 1 1 β ≤ 1388873897 / 1250000000 ∧ shiftPoly 8 1 2 β ≤ 3477623053 / 10000000000 ∧
    shiftPoly 8 1 3 β ≤ 562993619 / 10000000000 ∧ shiftPoly 8 1 4 β ≤ 30648987 / 5000000000 ∧
    shiftPoly 8 1 5 β ≤ 5022417 / 10000000000 ∧ shiftPoly 8 1 6 β ≤ 2639 / 80000000 ∧
    shiftPoly 8 1 7 β ≤ 8899 / 5000000000 ∧ shiftPoly 8 1 8 β ≤ 419 / 5000000000 ∧
    shiftPoly 8 1 9 β ≤ 0 ∧ shiftPoly 8 2 0 β ≤ 1388873897 / 1250000000 ∧
    shiftPoly 8 2 1 β ≤ 6894277169 / 10000000000 ∧ shiftPoly 8 2 2 β ≤ 5836992397 / 5000000000 ∧
    shiftPoly 8 2 3 β ≤ 3538921027 / 10000000000 ∧ shiftPoly 8 2 4 β ≤ 113603207 / 2000000000 ∧
    shiftPoly 8 2 5 β ≤ 61627849 / 10000000000 ∧ shiftPoly 8 2 6 β ≤ 2520107 / 5000000000 ∧
    shiftPoly 8 2 7 β ≤ 330713 / 10000000000 ∧ shiftPoly 8 2 8 β ≤ 8899 / 5000000000 ∧
    shiftPoly 8 2 9 β ≤ 419 / 5000000000 := by
  refine ⟨
    (shiftPoly_mono 8 0 0 h0 h).trans ?_, (shiftPoly_mono 8 0 1 h0 h).trans ?_,
    (shiftPoly_mono 8 0 2 h0 h).trans ?_, (shiftPoly_mono 8 0 3 h0 h).trans ?_,
    (shiftPoly_mono 8 0 4 h0 h).trans ?_, (shiftPoly_mono 8 0 5 h0 h).trans ?_,
    (shiftPoly_mono 8 0 6 h0 h).trans ?_, (shiftPoly_mono 8 0 7 h0 h).trans ?_,
    (shiftPoly_mono 8 0 8 h0 h).trans ?_, (shiftPoly_mono 8 0 9 h0 h).trans ?_,
    (shiftPoly_mono 8 1 0 h0 h).trans ?_, (shiftPoly_mono 8 1 1 h0 h).trans ?_,
    (shiftPoly_mono 8 1 2 h0 h).trans ?_, (shiftPoly_mono 8 1 3 h0 h).trans ?_,
    (shiftPoly_mono 8 1 4 h0 h).trans ?_, (shiftPoly_mono 8 1 5 h0 h).trans ?_,
    (shiftPoly_mono 8 1 6 h0 h).trans ?_, (shiftPoly_mono 8 1 7 h0 h).trans ?_,
    (shiftPoly_mono 8 1 8 h0 h).trans ?_, (shiftPoly_mono 8 1 9 h0 h).trans ?_,
    (shiftPoly_mono 8 2 0 h0 h).trans ?_, (shiftPoly_mono 8 2 1 h0 h).trans ?_,
    (shiftPoly_mono 8 2 2 h0 h).trans ?_, (shiftPoly_mono 8 2 3 h0 h).trans ?_,
    (shiftPoly_mono 8 2 4 h0 h).trans ?_, (shiftPoly_mono 8 2 5 h0 h).trans ?_,
    (shiftPoly_mono 8 2 6 h0 h).trans ?_, (shiftPoly_mono 8 2 7 h0 h).trans ?_,
    (shiftPoly_mono 8 2 8 h0 h).trans ?_, (shiftPoly_mono 8 2 9 h0 h).trans ?_⟩ <;>
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]

theorem shiftPoly_lower {β : ℝ} (h : 32956 / 100000 ≤ β) :
    1055296801 / 1000000000 ≤ shiftPoly 8 0 0 β ∧ 1708271503 / 5000000000 ≤ shiftPoly 8 0 1 β ∧
    557954223 / 10000000000 ≤ shiftPoly 8 0 2 β ∧ 1708271503 / 5000000000 ≤ shiftPoly 8 1 0 β ∧
    5555461117 / 5000000000 ≤ shiftPoly 8 1 1 β ∧ 3477506313 / 10000000000 ≤ shiftPoly 8 1 2 β ∧
    5555461117 / 5000000000 ≤ shiftPoly 8 2 0 β ∧ 6894049319 / 10000000000 ≤ shiftPoly 8 2 1 β ∧
    729617529 / 625000000 ≤ shiftPoly 8 2 2 β := by
  have h0 : (0 : ℝ) ≤ 32956 / 100000 := by norm_num
  refine ⟨
    le_trans ?_ (shiftPoly_mono 8 0 0 h0 h), le_trans ?_ (shiftPoly_mono 8 0 1 h0 h),
    le_trans ?_ (shiftPoly_mono 8 0 2 h0 h), le_trans ?_ (shiftPoly_mono 8 1 0 h0 h),
    le_trans ?_ (shiftPoly_mono 8 1 1 h0 h), le_trans ?_ (shiftPoly_mono 8 1 2 h0 h),
    le_trans ?_ (shiftPoly_mono 8 2 0 h0 h), le_trans ?_ (shiftPoly_mono 8 2 1 h0 h),
    le_trans ?_ (shiftPoly_mono 8 2 2 h0 h)⟩ <;>
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]

end Window

/-! ## Section 4. The two ratios -/

section Core

theorem mul_le_mul_of_abs_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : x * y ≤ X * Y :=
  (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

theorem abs_mul_le_of_nonneg {p t P τ : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ P) (ht : |t| ≤ τ) :
    |p * t| ≤ P * τ := by
  rw [abs_mul, abs_of_nonneg hp0]
  exact mul_le_mul hp ht (abs_nonneg _) (hp0.trans hp)

set_option maxHeartbeats 1600000 in
-- five linear inequalities, each over some sixty hypotheses
/-- **The two ratios.** With `t 0 = 1`, the sizes of `t 1`, …, `t 9` under the fourth powers of
the levels and the remainders under the Taylor remainder: the denominator is positive, the
ratio of the first moment lies in `[0.2575, 0.3872]` and the ratio of the second in
`[1.0301, 1.0747]`. -/
theorem square_core {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {t : ℕ → ℝ}
    (ht0 : t 0 = 1)
    (ht1 : |t 1| ≤ 680205239 / 10000000000) (ht2 : |t 2| ≤ 223041029 / 250000000000)
    (ht3 : |t 3| ≤ 1 / 40000) (ht4 : |t 4| ≤ 1 / 20000000) (ht5 : |t 5| ≤ 19683 / 50000000)
    (ht6 : |t 6| ≤ 45927 / 100000000) (ht7 : |t 7| ≤ 6561 / 12500000)
    (ht8 : |t 8| ≤ 59049 / 100000000) (ht9 : |t 9| ≤ 6561 / 10000000)
    {e0 e1 e2 : ℝ} (he0 : |e0| ≤ 8837 / 5000000000) (he1 : |e1| ≤ 2 * (8837 / 5000000000))
    (he2 : |e2| ≤ 4 * (8837 / 5000000000)) :
    0 < ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0 ∧
    2575 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ≤
      3872 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ∧
    10301 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ≤
      10747 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) := by
  have h0 : (0 : ℝ) ≤ β := by linarith
  obtain ⟨u00, u01, u02, u03, u04, u05, u06, u07, u08, u09, u10, u11, u12, u13, u14, u15, u16,
    u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29⟩ := shiftPoly_upper h0 hβ2
  obtain ⟨l00, l01, l02, l10, l11, l12, l20, l21, l22⟩ := shiftPoly_lower hβ1
  have hn : ∀ k m, 0 ≤ shiftPoly 8 k m β := fun k m ↦ shiftPoly_nonneg 8 k m h0
  obtain ⟨he0a, he0b⟩ := abs_le.mp he0
  obtain ⟨he1a, he1b⟩ := abs_le.mp he1
  obtain ⟨he2a, he2b⟩ := abs_le.mp he2
  have q01 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 1) u01 ht1)
  have q02 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 2) u02 ht2)
  have q03 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 3) u03 ht3)
  have q04 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 4) u04 ht4)
  have q05 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 5) u05 ht5)
  have q06 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 6) u06 ht6)
  have q07 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 7) u07 ht7)
  have q08 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 8) u08 ht8)
  have q09 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 9) u09 ht9)
  have q13 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 3) u13 ht3)
  have q14 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 4) u14 ht4)
  have q15 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 5) u15 ht5)
  have q16 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 6) u16 ht6)
  have q17 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 7) u17 ht7)
  have q18 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 8) u18 ht8)
  have q19 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 9) u19 ht9)
  have q23 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 3) u23 ht3)
  have q24 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 4) u24 ht4)
  have q25 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 5) u25 ht5)
  have q26 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 6) u26 ht6)
  have q27 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 7) u27 ht7)
  have q28 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 8) u28 ht8)
  have q29 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 9) u29 ht9)
  have a_mu_1 : (shiftPoly 8 1 1 β - 3872 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      391524229 / 400000000 * (680205239 / 10000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u11, l11, u01, l01],
        by linarith only [u11, l11, u01, l01]⟩) ht1
  have a_mu_2 : (shiftPoly 8 1 2 β - 3872 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      1630791589 / 5000000000 * (223041029 / 250000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u12, l12, u02, l02],
        by linarith only [u12, l12, u02, l02]⟩) ht2
  have a_ml_1 : (2575 / 10000 * shiftPoly 8 0 1 β - shiftPoly 8 1 1 β) * t 1 ≤
      1278903919 / 1250000000 * (680205239 / 10000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u11, l11, u01, l01],
        by linarith only [u11, l11, u01, l01]⟩) ht1
  have a_ml_2 : (2575 / 10000 * shiftPoly 8 0 2 β - shiftPoly 8 1 2 β) * t 2 ≤
      3333949841 / 10000000000 * (223041029 / 250000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u12, l12, u02, l02],
        by linarith only [u12, l12, u02, l02]⟩) ht2
  have a_su_1 : (shiftPoly 8 2 1 β - 10747 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      3222518401 / 10000000000 * (680205239 / 10000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u01, l01],
        by linarith only [u21, l21, u01, l01]⟩) ht1
  have a_su_2 : (shiftPoly 8 2 2 β - 10747 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      11074351391 / 10000000000 * (223041029 / 250000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u22, l22, u02, l02],
        by linarith only [u22, l22, u02, l02]⟩) ht2
  have a_sl_1 : (10301 / 10000 * shiftPoly 8 0 1 β - shiftPoly 8 2 1 β) * t 1 ≤
      3374896219 / 10000000000 * (680205239 / 10000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u01, l01],
        by linarith only [u21, l21, u01, l01]⟩) ht1
  have a_sl_2 : (10301 / 10000 * shiftPoly 8 0 2 β - shiftPoly 8 2 2 β) * t 2 ≤
      11099236149 / 10000000000 * (223041029 / 250000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u22, l22, u02, l02],
        by linarith only [u22, l22, u02, l02]⟩) ht2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [
      l00, he0a, q01.1, q02.1, q03.1, q04.1, q05.1, q06.1, q07.1, q08.1, q09.1]
  · linarith only [
      u00, l10, a_ml_1, a_ml_2, he0b, he1a, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2, q09.2,
      q13.1, q14.1, q15.1, q16.1, q17.1, q18.1, q19.1]
  · linarith only [
      u10, l00, a_mu_1, a_mu_2, he1b, he0a, q13.2, q14.2, q15.2, q16.2, q17.2, q18.2, q19.2,
      q03.1, q04.1, q05.1, q06.1, q07.1, q08.1, q09.1]
  · linarith only [
      u00, l20, a_sl_1, a_sl_2, he0b, he2a, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2, q09.2,
      q23.1, q24.1, q25.1, q26.1, q27.1, q28.1, q29.1]
  · linarith only [
      u20, l00, a_su_1, a_su_2, he2b, he0a, q23.2, q24.2, q25.2, q26.2, q27.2, q28.2, q29.2,
      q03.1, q04.1, q05.1, q06.1, q07.1, q08.1, q09.1]

end Core

/-! ## Section 5. The square on the slice -/

section Square

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

theorem continuous_wilsonP (β : ℝ) (q : Plane4) : Continuous (wilsonP χ β q) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep))

/-- **The integral over the four links of a square of `χ^k exp (β χ)`** against the four outer
factors is a positive number `Z` times a finite sum over the spins and a remainder: with
`t m` the mean of the character of the spin `m / 2`, `t 0 = 1`, `|t m|` at most `m + 1` times
the product of the four levels at tilts `0 ≤ κ_i ≤ 3 β`, and the remainder at most `2^k` times
the Taylor remainder of order `K`. -/
theorem su2_sqE_pow_exp (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (p : Plaquette3D M) (V : Link3D M → SU2Group) {K : ℕ}
    (hK : 2 * β ≤ ((K : ℝ) + 1) / 2) :
    ∃ (t : ℕ → ℝ) (κ : Fin 4 → ℝ) (Z : ℝ), 0 < Z ∧ t 0 = 1 ∧
      (∀ i, 0 ≤ κ i ∧ κ i ≤ 3 * β) ∧
      (∀ m, |t m| ≤ ((m : ℝ) + 1) * ∏ i : Fin 4, |spinLevel m (κ i)|) ∧
      ∀ k : ℕ, ∃ e : ℝ, |e| ≤ 2 ^ k * (2 * (2 * β) ^ K / (K.factorial : ℝ)) ∧
        ∀ N : ℕ, K + k ≤ N →
          sqE SU2Group (wilsonP χ β) p (fun g ↦ χ g ^ k * Real.exp (β * χ g)) V =
            Z * (∑ m ∈ Finset.range N, shiftPoly K k m β * t m + e) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  obtain ⟨κ, v, hκ, hchain⟩ := su2_sqE_spinChar hM hM3 hβ p V
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ∏ i : Fin 4, tiltZ χ (κ i) := ⟨_, rfl⟩
  have hZ : 0 < Z := by
    rw [hZdef]
    exact Finset.prod_pos fun i _ ↦ tiltZ_pos hχc (κ i)
  have hsq : ∀ m, sqE SU2Group (wilsonP χ β) p (spinChar m) V =
      Z * ((∏ i : Fin 4, spinLevel m (κ i)) * spinChar m v) := by
    intro m
    rw [hchain m, Finset.prod_mul_distrib, ← hZdef]
    ring
  have hone : sqE SU2Group (wilsonP χ β) p (fun _ ↦ 1) V = Z := by
    have h := hsq 0
    have e0 : spinChar 0 = fun _ : SU2Group ↦ (1 : ℝ) := funext spinChar_zero
    rw [e0] at h
    rw [h]
    simp [spinLevel_zero]
  refine ⟨fun m ↦ (∏ i : Fin 4, spinLevel m (κ i)) * spinChar m v, κ, Z, hZ, ?_, hκ, ?_, ?_⟩
  · simp [spinLevel_zero, spinChar_zero]
  · intro m
    have h1 : |(∏ i : Fin 4, spinLevel m (κ i)) * spinChar m v| =
        (∏ i : Fin 4, |spinLevel m (κ i)|) * |spinChar m v| := by
      rw [abs_mul, Finset.abs_prod]
    have h2 : (∏ i : Fin 4, |spinLevel m (κ i)|) * |spinChar m v| ≤
        (∏ i : Fin 4, |spinLevel m (κ i)|) * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (abs_spinChar_le m v)
        (Finset.prod_nonneg fun i _ ↦ abs_nonneg (spinLevel m (κ i)))
    calc |(∏ i : Fin 4, spinLevel m (κ i)) * spinChar m v|
        = (∏ i : Fin 4, |spinLevel m (κ i)|) * |spinChar m v| := h1
      _ ≤ (∏ i : Fin 4, |spinLevel m (κ i)|) * ((m : ℝ) + 1) := h2
      _ = ((m : ℝ) + 1) * ∏ i : Fin 4, |spinLevel m (κ i)| := mul_comm _ _
  · intro k
    have hRc : Continuous fun g : SU2Group ↦ χ g ^ k * (Real.exp (β * χ g) -
        ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ)) :=
      (hχc.pow k).mul ((Real.continuous_exp.comp (continuous_const.mul hχc)).sub
        (continuous_finsetSum _ fun n _ ↦ ((continuous_const.mul hχc).pow n).div_const _))
    have hRb : ∀ g : SU2Group, |χ g ^ k * (Real.exp (β * χ g) -
        ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))| ≤
        2 ^ k * (2 * (2 * β) ^ K / (K.factorial : ℝ)) := by
      intro g
      have h2 := su2_abs_charPlaq_le_two g
      have hab : |β * χ g| ≤ 2 * β := by
        rw [abs_mul, abs_of_nonneg hβ]
        calc β * |χ g| ≤ β * 2 := mul_le_mul_of_nonneg_left h2 hβ
          _ = 2 * β := by ring
      have h1 := abs_exp_sub_taylor_le (x := β * χ g) (K := K) (hab.trans hK)
      have h3 : 2 * |β * χ g| ^ K / (K.factorial : ℝ) ≤
          2 * (2 * β) ^ K / (K.factorial : ℝ) :=
        div_factorial_le (by linarith [pow_le_pow_left₀ (abs_nonneg (β * χ g)) hab K]) K
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h2 k) (h1.trans h3) (abs_nonneg _)
        (by positivity)
    have hR := abs_sqE_le SU2Group hw hpos p hRc hRb V
    rw [hone] at hR
    refine ⟨sqE SU2Group (wilsonP χ β) p (fun g ↦ χ g ^ k * (Real.exp (β * χ g) -
      ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))) V / Z, ?_, fun N hN ↦ ?_⟩
    · rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
      exact hR
    · have hsum := sqE_sum SU2Group hw p (Finset.range N) (fun m ↦ shiftPoly K k m β)
        (φ := spinChar) continuous_spinChar V
      have hfun : (fun g : SU2Group ↦ χ g ^ k * Real.exp (β * χ g)) =
          fun g ↦ (∑ m ∈ Finset.range N, shiftPoly K k m β * spinChar m g) +
            χ g ^ k * (Real.exp (β * χ g) -
              ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ)) := by
        funext g
        rw [← pow_mul_taylor_eq K k N hN β g]
        ring
      have hPcont : Continuous fun g : SU2Group ↦
          ∑ m ∈ Finset.range N, shiftPoly K k m β * spinChar m g :=
        continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_spinChar m)
      have hcancel : Z * (sqE SU2Group (wilsonP χ β) p (fun g ↦ χ g ^ k *
          (Real.exp (β * χ g) - ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))) V /
          Z) = sqE SU2Group (wilsonP χ β) p (fun g ↦ χ g ^ k * (Real.exp (β * χ g) -
            ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))) V := by
        have hZne : Z ≠ 0 := hZ.ne'
        field_simp
      rw [hfun, sqE_add SU2Group hw p hPcont hRc V, hsum, mul_add, hcancel, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hsq m]
      ring

/-- **Lemma S.** For SU(2) at Wilson's weight with `0.32956 ≤ β ≤ 0.32957` on a slice of even
sides at least three: for every square `p` and every field, the mean of the character of the
holonomy of `p` over the four links of `p`, the links off `p` given, lies in
`[0.2575, 0.3872]`, and the mean of its square lies in `[1.0301, 1.0747]`. -/
theorem su2_square_mean_bounds (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    (V : Link3D M → SU2Group) :
    2575 / 10000 ≤ condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ∧
      condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ≤ 3872 / 10000 ∧
      10301 / 10000 ≤ condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ∧
      condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ≤ 10747 / 10000 := by
  have hβ : (0 : ℝ) ≤ β := by linarith
  have hK : 2 * β ≤ (((8 : ℕ) : ℝ) + 1) / 2 := by
    norm_num
    linarith
  obtain ⟨t, κ, Z, hZ, ht0, hκ, htb, hrep⟩ := su2_sqE_pow_exp hM hM3 hβ p V (K := 8) hK
  obtain ⟨e0, he0, h0⟩ := hrep 0
  obtain ⟨e1, he1, h1⟩ := hrep 1
  obtain ⟨e2, he2, h2⟩ := hrep 2
  have h0' := h0 10 (by norm_num)
  have h1' := h1 10 (by norm_num)
  have h2' := h2 10 (by norm_num)
  have hκ' : ∀ i, 0 ≤ κ i ∧ κ i ≤ 98871 / 100000 := fun i ↦
    ⟨(hκ i).1, by linarith [(hκ i).2]⟩
  have hprod : ∀ (m : ℕ) (ρ : ℝ), (∀ i, |spinLevel m (κ i)| ≤ ρ) →
      |t m| ≤ ((m : ℝ) + 1) * ρ ^ 4 := by
    intro m ρ h
    refine (htb m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∏ i : Fin 4, |spinLevel m (κ i)| ≤ ∏ _i : Fin 4, ρ :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ h i)
      _ = ρ ^ 4 := by simp
  have ht1 : |t 1| ≤ 680205239 / 10000000000 :=
    (hprod 1 (42944 / 100000) fun i ↦ by
      rw [abs_of_nonneg (spinLevel_one_nonneg (hκ' i).1)]
      exact level_one_le (hκ' i).1 (hκ' i).2).trans (by norm_num)
  have ht2 : |t 2| ≤ 223041029 / 250000000000 :=
    (hprod 2 (13132 / 100000) fun i ↦ level_two_le (hκ' i).1 (hκ' i).2).trans (by norm_num)
  have ht3 : |t 3| ≤ 1 / 40000 :=
    (hprod 3 (1 / 20) fun i ↦ level_three_le (hκ' i).1 (hκ' i).2).trans (by norm_num)
  have ht4 : |t 4| ≤ 1 / 20000000 :=
    (hprod 4 (1 / 100) fun i ↦ level_four_le (hκ' i).1 (hκ' i).2).trans (by norm_num)
  have ht5 : |t 5| ≤ 19683 / 50000000 :=
    (hprod 5 (9 / 100) fun i ↦
      level_high_le (hκ' i).1 (hκ' i).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht6 : |t 6| ≤ 45927 / 100000000 :=
    (hprod 6 (9 / 100) fun i ↦
      level_high_le (hκ' i).1 (hκ' i).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht7 : |t 7| ≤ 6561 / 12500000 :=
    (hprod 7 (9 / 100) fun i ↦
      level_high_le (hκ' i).1 (hκ' i).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht8 : |t 8| ≤ 59049 / 100000000 :=
    (hprod 8 (9 / 100) fun i ↦
      level_high_le (hκ' i).1 (hκ' i).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht9 : |t 9| ≤ 6561 / 10000000 :=
    (hprod 9 (9 / 100) fun i ↦
      level_high_le (hκ' i).1 (hκ' i).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have hε : 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ 8837 / 5000000000 := by
    have hp : (2 * β) ^ 8 ≤ (2 * (32957 / 100000)) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 8
    calc 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ)
        ≤ 2 * (2 * (32957 / 100000)) ^ 8 / ((8 : ℕ).factorial : ℝ) :=
          div_factorial_le (by linarith) 8
      _ ≤ 8837 / 5000000000 := by norm_num [Nat.factorial]
  have he0' : |e0| ≤ 8837 / 5000000000 := by
    refine he0.trans ?_
    rw [pow_zero, one_mul]
    exact hε
  have he1' : |e1| ≤ 2 * (8837 / 5000000000) := by
    refine he1.trans ?_
    rw [pow_one]
    linarith
  have he2' : |e2| ≤ 4 * (8837 / 5000000000) := by
    refine he2.trans ?_
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    linarith
  obtain ⟨c0, c1, c2, c3, c4⟩ :=
    square_core hβ1 hβ2 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 he0' he1' he2'
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hm1 : condList SU2Group (wilsonP χ β) (sqLinks p)
      (fun V ↦ χ (plaquetteHolonomy3D V p)) V =
      sqE SU2Group (wilsonP χ β) p (fun g ↦ χ g ^ 1 * Real.exp (β * χ g)) V /
        sqE SU2Group (wilsonP χ β) p (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
    have h := condList_sq_eq SU2Group hM3 hpos p (χ) V
    have ea : (fun g : SU2Group ↦ χ g ^ 1 * Real.exp (β * χ g)) =
        fun g ↦ χ g * wilsonP χ β (spatPlane p.2) g := by
      funext g
      rw [pow_one]
    have eb : (fun g : SU2Group ↦ χ g ^ 0 * Real.exp (β * χ g)) =
        fun g ↦ wilsonP χ β (spatPlane p.2) g := by
      funext g
      rw [pow_zero, one_mul]
    rw [ea, eb]
    exact h
  have hm2 : condList SU2Group (wilsonP χ β) (sqLinks p)
      (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V =
      sqE SU2Group (wilsonP χ β) p (fun g ↦ χ g ^ 2 * Real.exp (β * χ g)) V /
        sqE SU2Group (wilsonP χ β) p (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
    have h := condList_sq_eq SU2Group hM3 hpos p (fun g ↦ χ g ^ 2) V
    have eb : (fun g : SU2Group ↦ χ g ^ 0 * Real.exp (β * χ g)) =
        fun g ↦ wilsonP χ β (spatPlane p.2) g := by
      funext g
      rw [pow_zero, one_mul]
    rw [eb]
    exact h
  rw [hm1, hm2, h0', h1', h2', mul_div_mul_left _ _ hZ.ne', mul_div_mul_left _ _ hZ.ne']
  exact ⟨(le_div_iff₀ c0).mpr c1, (div_le_iff₀ c0).mpr c2, (le_div_iff₀ c0).mpr c3,
    (div_le_iff₀ c0).mpr c4⟩

/-- **The square against a function free of its links.** For a continuous `Φ` that does not
depend on the four links of `p`: the integral of `(χ_p − 0.32235) Φ` against the weight of the
slice is at most `0.06485` times the integral of `|Φ|`. -/
theorem su2_integral_square_sub_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    |∫ V, (χ (plaquetteHolonomy3D V p) - 32235 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      6485 / 100000 *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hW0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun q _ ↦ (hpos _ _).le
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hC := continuous_condList SU2Group hw hpos (sqLinks p) hX
  have htower := integral_condList SU2Group hw hpos (sqLinks p) hX hΦc hΦ
  have ea : ∀ Y : (Link3D M → SU2Group) → ℝ, Continuous Y →
      ∫ V, (Y V - 32235 / 100000) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) =
        ∫ V, Y V * Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
          32235 / 100000 *
            ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    intro Y hY
    have i1 : Integrable (fun V : Link3D M → SU2Group ↦
        Y V * Φ V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
      ((hY.mul hΦc).mul hW).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun V : Link3D M → SU2Group ↦
        32235 / 100000 * (Φ V * spatW SU2Group (wilsonP χ β) V))
        (sliceHaar3D SU2Group M) :=
      (continuous_const.mul (hΦc.mul hW)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (Y V - 32235 / 100000) * Φ V * spatW SU2Group (wilsonP χ β) V =
      Y V * Φ V * spatW SU2Group (wilsonP χ β) V -
        32235 / 100000 * (Φ V * spatW SU2Group (wilsonP χ β) V)
    ring
  have e1 : ∫ V, (χ (plaquetteHolonomy3D V p) - 32235 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      ∫ V, (condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 32235 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    rw [ea _ hX, ea _ hC, htower]
  have hbound : ∀ V : Link3D M → SU2Group,
      |(condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 32235 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V| ≤
      6485 / 100000 * (|Φ V| * spatW SU2Group (wilsonP χ β) V) := by
    intro V
    obtain ⟨b1, b2, _, _⟩ := su2_square_mean_bounds hM hM3 hβ1 hβ2 p V
    have habs : |condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 32235 / 100000| ≤ 6485 / 100000 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_of_nonneg (hW0 V), mul_assoc]
    exact mul_le_mul_of_nonneg_right habs (mul_nonneg (abs_nonneg _) (hW0 V))
  have i3 : Integrable (fun V : Link3D M → SU2Group ↦
      |(condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 32235 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V|) (sliceHaar3D SU2Group M) :=
    ((((hC.sub continuous_const).mul hΦc).mul hW).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i4 : Integrable (fun V : Link3D M → SU2Group ↦
      6485 / 100000 * (|Φ V| * spatW SU2Group (wilsonP χ β) V))
      (sliceHaar3D SU2Group M) :=
    (continuous_const.mul (hΦc.abs.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [e1]
  calc |∫ V, (condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 32235 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)|
      ≤ ∫ V, |(condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 32235 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V| ∂(sliceHaar3D SU2Group M) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ V, 6485 / 100000 * (|Φ V| * spatW SU2Group (wilsonP χ β) V)
          ∂(sliceHaar3D SU2Group M) := integral_mono i3 i4 hbound
    _ = 6485 / 100000 *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
        integral_const_mul _ _
/-- **The first two moments of a square against a non-negative function free of its links.**
For a continuous `Φ ≥ 0` that does not depend on the four links of `p`, with `I` the integral of
`Φ` against the weight of the slice: the integral of `χ_p Φ` lies in `[0.2575 I, 0.3872 I]` and
the integral of `χ_p² Φ` in `[1.0301 I, 1.0747 I]`. -/
theorem su2_integral_square_moments_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    2575 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
        ∫ V, χ (plaquetteHolonomy3D V p) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      ∫ V, χ (plaquetteHolonomy3D V p) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        3872 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ∧
      10301 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
        ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        10747 / 10000 *
          ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hW0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun q _ ↦ (hpos _ _).le
  have hX1 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hX2 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) ^ 2 :=
    hX1.pow 2
  have key : ∀ X : (Link3D M → SU2Group) → ℝ, Continuous X → ∀ lo hi : ℝ,
      (∀ V, lo ≤ condList SU2Group (wilsonP χ β) (sqLinks p) X V ∧
        condList SU2Group (wilsonP χ β) (sqLinks p) X V ≤ hi) →
      lo * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
          ∫ V, X V * Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ∧
        ∫ V, X V * Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
          hi * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    intro X hX lo hi hb
    have hC := continuous_condList SU2Group hw hpos (sqLinks p) hX
    have iC : Integrable (fun V : Link3D M → SU2Group ↦
        condList SU2Group (wilsonP χ β) (sqLinks p) X V * Φ V *
          spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
      ((hC.mul hΦc).mul hW).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have ic : ∀ c : ℝ, Integrable (fun V : Link3D M → SU2Group ↦
        c * (Φ V * spatW SU2Group (wilsonP χ β) V)) (sliceHaar3D SU2Group M) := fun c ↦
      (continuous_const.mul (hΦc.mul hW)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h0 : ∀ V : Link3D M → SU2Group, 0 ≤ Φ V * spatW SU2Group (wilsonP χ β) V :=
      fun V ↦ mul_nonneg (hΦ0 V) (hW0 V)
    have hlo : ∀ V : Link3D M → SU2Group, lo * (Φ V * spatW SU2Group (wilsonP χ β) V) ≤
        condList SU2Group (wilsonP χ β) (sqLinks p) X V * Φ V *
          spatW SU2Group (wilsonP χ β) V := fun V ↦ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb V).1 (h0 V)
    have hhi : ∀ V : Link3D M → SU2Group,
        condList SU2Group (wilsonP χ β) (sqLinks p) X V * Φ V *
          spatW SU2Group (wilsonP χ β) V ≤
        hi * (Φ V * spatW SU2Group (wilsonP χ β) V) := fun V ↦ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb V).2 (h0 V)
    rw [integral_condList SU2Group hw hpos (sqLinks p) hX hΦc hΦ,
      ← integral_const_mul lo, ← integral_const_mul hi]
    exact ⟨integral_mono (ic lo) iC hlo, integral_mono iC (ic hi) hhi⟩
  have k1 := key _ hX1 (2575 / 10000) (3872 / 10000) fun V ↦
    ⟨(su2_square_mean_bounds hM hM3 hβ1 hβ2 p V).1,
      (su2_square_mean_bounds hM hM3 hβ1 hβ2 p V).2.1⟩
  have k2 := key _ hX2 (10301 / 10000) (10747 / 10000) fun V ↦
    ⟨(su2_square_mean_bounds hM hM3 hβ1 hβ2 p V).2.2.1,
      (su2_square_mean_bounds hM hM3 hβ1 hβ2 p V).2.2.2⟩
  exact ⟨k1.1, k1.2, k2.1, k2.2⟩

end Square

end

end Aperanton.SquareMeanOfSU2OnTheSlice4D
