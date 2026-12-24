/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SevenCoefficientsOfASumOfSpinCharactersOfSU2AndTheDataOfTheLoweredNetArrival4D
import Aperanton.FirstRungOfSU2FromTheSpinOneAtOneLinkInTheSeaCutAtTheSpinOne4D
import Aperanton.FloorOfTheWeightedSecondMomentsOfTheCyclesOfTheLengthsFourAndSix4D

/-!
# The chain of the weight of SU(2) cut at the spin three under the lowered step, on the window
of the first rung

Namespace `Aperanton.ChainOfTheWeightOnTheWindow4D`.

On the window `0.32956 ≤ β ≤ 0.32957` the weight cut at the spin three is the polynomial of the
vector `w0 β = (1, c₁, …, c₆)`, `c_m = cJ β m`, and the sea cut at the spin one that of
`h0 β = (1, c₁, c₂, 0, 0, 0, 0)`. The step of the lowered net arrival
(`SevenCoefficientsOfASumOfSpinCharactersOfSU2AndTheDataOfTheLoweredNetArrival4D`) takes a
vector `a` to the vector `nxV θ a` that goes on and to the member `bkV θ a` of the branch.

* `tiltB_window`, `tiltZ_window`, `cJ_window`, `cJ_one_window`, …, `cJ_six_window`, `boxW_cJ`,
  `boxH_cJ`: THE BOX. The Haar mean of Wilson's weight is in `[1.0552968495, 1.0553002663]`,
  and `c₁ ∈ [0.3237518, 0.323764]`, `c₂ ∈ [0.0528717002, 0.0528751668]`,
  `c₃ ∈ [0.00577687410, 0.00577742634]`, `c₄ ∈ [0.000474244132, 0.000474303807]`,
  `c₅ ∈ [0.0000311778849, 0.0000311828008]`, `c₆ ∈ [0.00000170916090, 0.00000170953402]`.
* `v0`, …, `v5`, `k6`, `nxV_v0`, …, `nxV_v5`: THE CHAIN at `θ = 1/25`, for six numbers in the
  box: the six vectors that go on from `(1, c₁, …, c₆)`, the sixth a constant; the first four
  steps take `ρ = (d₀ − θ t)/4`, the last two the negative `ρ = − θ t/(4 − θ)`.
* `bkV_v0`, …, `bkV_v5`: the member of the branch of every member of the chain is a constant:
  `4 c₄ + 10 c₆`, `20 c₅`, `120 c₆`, `0`, `0`, `0`.
* `v1_le`, …, `v5_le`, `k6_le`, `bc0_le`, `bc1_le`, `bc2_le`: the `n`-th member is at most
  `bⁿ` times the first coefficient by coefficient, `b = 3297/10000`, and its constant of the
  branch at most `lam bⁿ`, `lam = 192/100000`.
* `TailEq`, `nxV_congr_tail`, `bkV_congr_tail`: the vector that goes on and the member of the
  branch do not read the constant of a vector. `snn_X_mul_der_sub`: `X Q' − (Q − a₀)` is in
  the cone for a vector that is not negative. `rV`, `polyV_split`, `snn_rV`,
  `snn_X_mul_der_sub_split`: with `R` the part of `Q` at the spins from one,
  `Q = a₀ + a₁ X + R` and `X Q' − (a₁ X + R + R)` is in the cone.
* `SeaW`, `SeaW.of_v0`, …, `SeaW.of_v5`, `SeaW.of_flat`, `SeaW.const`, `SeaW.of_dV_v0`,
  `SeaW.nonneg`, `SeaW.mult_nonneg`, `SeaW.le`, `SeaW.nxt`, `SeaW.brn`, `SeaW.brn_flat`: THE SEA
  WITH ITS MULTIPLIERS. `SeaW c₁ … c₆ a m`: the constant of `a` is in `[0, m]` and its other
  coefficients are those of the `n`-th member of the chain with `bⁿ ≤ m`, or zero. Such a
  vector is not negative and at most `m` times the first member; the vector that goes on is in
  the sea with the multiplier `b m`, and the member of the branch is a constant in the sea with
  the multiplier `lam m`. The derivative of the weight, the member a start leaves at the link
  it has passed, is in the sea with the multiplier `b` (its constant `c₁ + c₃ + c₅ ≤ b`).
* `u0`, `u1`, `SeaH`, `SeaH.of_u0`, `SeaH.of_u1`, `SeaH.of_flat`, `SeaH.const`,
  `SeaH.of_dV_u0`, `SeaH.nonneg`, `SeaH.mult_nonneg`, `SeaH.le`, `SeaH.nxt`, `SeaH.brn`,
  `SeaH.brn_flat`: the same for the sea cut at the spin one at `θ = 0`, with `b = 3267/10000`
  and no branch: the chain `(1, c₁, c₂)`, `(c₁, 2 c₂)`, the constant `2 c₂`.
* `w0`, `h0`, `r0`, `wP_eq_polyV`, `h2P_eq_polyV`, `r3P_eq_polyV`, `snn_smul_wP_sub`,
  `snn_smul_h2P_sub`: the two seas and the part of the spins three halves to three as
  polynomials of vectors; a member of the sea with the multiplier `m` is under `m` times the
  polynomial of the sea in the order of the cone.

The numbers: every comparison is linear in the six numbers and holds at every point of the
box. The closest are `2 (c₂ + c₄ + c₆) ≤ b c₁`, `3 (c₃ + c₅) ≤ b c₂` and
`4 (c₄ + c₆) ≤ b c₃`, whose two sides are within one part in two thousand: for the weight
that is not cut the derivative is `β` times the weight, and `b − β ≥ 0.00013` on the window.

The field it works towards: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359).

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open Polynomial

namespace Aperanton.ChainOfTheWeightOnTheWindow4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.SevenCoefficientsOfTheLoweredRule4D
open Aperanton.CutOfTheSpinsAboveThree4D (cJ cJ_one cJ_eq_div ballot_tabC)
open Aperanton.TelescopedSplitOfTheCutLayer4D (ballot_tabD)
open Aperanton.FirstRungFromTheCutPartAtOneLink4D (rP hP wP)
open Aperanton.FirstRungFromTheSpinOneSea4D (h2P s2P r3P)
open Aperanton.BallotMomentsOfSU2 (tiltB tiltPoly abs_tiltB_sub_le tiltPoly_mono
  div_factorial_le tiltB_zero)
open Aperanton.LevelOfSU2Rises4D (tiltZ)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.FloorOfTheFamilyFourSix4D (level_one_window_ge)
open Aperanton.PairCeilingsFourSix4D (level_one_window_le)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The floors and the ceilings of the coefficients on the window -/

/-- The integral of the tilt against the character of a spin on the window, between its Taylor
polynomials of the order twelve at the two ends, up to `29/10^12`. -/
theorem tiltB_window (m : ℕ) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    tiltPoly 12 m (32956 / 100000) - 29 / 10 ^ 12 ≤ tiltB m β ∧
      tiltB m β ≤ tiltPoly 12 m (32957 / 100000) + 29 / 10 ^ 12 := by
  have hβ0 : 0 ≤ β := by linarith
  have habs : |β| = β := abs_of_nonneg hβ0
  have hK : 2 * (32957 / 100000 : ℝ) ≤ (((12 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have h0 := abs_le.mp (abs_tiltB_sub_le m (K := 12) (κ := β) (by rw [habs]; linarith))
  rw [habs] at h0
  have hlo : tiltPoly 12 m (32956 / 100000) ≤ tiltPoly 12 m β :=
    tiltPoly_mono 12 m (by norm_num) hβ1
  have hhi : tiltPoly 12 m β ≤ tiltPoly 12 m (32957 / 100000) := tiltPoly_mono 12 m hβ0 hβ2
  have hρ : 2 * (2 * β) ^ 12 / ((12 : ℕ).factorial : ℝ) ≤ 29 / 10 ^ 12 := by
    have hp : (2 * β) ^ 12 ≤ (2 * (32957 / 100000 : ℝ)) ^ 12 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 12
    have h := div_factorial_le
      (show 2 * (2 * β) ^ 12 ≤ 2 * (2 * (32957 / 100000 : ℝ)) ^ 12 by linarith) 12
    refine h.trans ?_
    norm_num [Nat.factorial]
  exact ⟨by linarith [h0.1], by linarith [h0.2]⟩

/-- The Haar mean of Wilson's weight on the window, to ten places. -/
theorem tiltZ_window {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    10552968495 / 10 ^ 10 ≤ tiltZ χ β ∧ tiltZ χ β ≤ 10553002663 / 10 ^ 10 := by
  have h := tiltB_window 0 hβ1 hβ2
  rw [tiltB_zero] at h
  have hlo : (10552968495 / 10 ^ 10 : ℝ) + 29 / 10 ^ 12 ≤ tiltPoly 12 0 (32956 / 100000) := by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabC, Nat.factorial]
  have hhi : tiltPoly 12 0 (32957 / 100000) + 29 / 10 ^ 12 ≤ (10553002663 / 10 ^ 10 : ℝ) := by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabC, Nat.factorial]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A floor and a ceiling of a coefficient of the weight on the window from the Taylor
polynomials of the order twelve at the two ends. -/
theorem cJ_window (m : ℕ) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {lo hi : ℝ} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hl : lo * (10553002663 / 10 ^ 10) ≤ tiltPoly 12 m (32956 / 100000) - 29 / 10 ^ 12)
    (hh : tiltPoly 12 m (32957 / 100000) + 29 / 10 ^ 12 ≤ hi * (10552968495 / 10 ^ 10)) :
    lo ≤ cJ β m ∧ cJ β m ≤ hi := by
  have hZ := tiltZ_window hβ1 hβ2
  have hZpos : 0 < tiltZ χ β := by linarith [hZ.1]
  have hB := tiltB_window m hβ1 hβ2
  have h1 : lo * tiltZ χ β ≤ lo * (10553002663 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left hZ.2 hlo0
  have h2 : hi * (10552968495 / 10 ^ 10) ≤ hi * tiltZ χ β :=
    mul_le_mul_of_nonneg_left hZ.1 hhi0
  rw [cJ_eq_div]
  exact ⟨(le_div_iff₀ hZpos).mpr (by linarith [hB.1]),
    (div_le_iff₀ hZpos).mpr (by linarith [hB.2])⟩

/-- The coefficient of the spin one half on the window. -/
theorem cJ_one_window {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    3237518 / 10 ^ 7 ≤ cJ β 1 ∧ cJ β 1 ≤ 323764 / 10 ^ 6 := by
  have h1 := level_one_window_ge hβ1
  have h2 := level_one_window_le (by linarith : (0 : ℝ) ≤ β) hβ2
  rw [cJ_one]
  exact ⟨by linarith, by linarith⟩

/-- The coefficient of the spin one on the window. -/
theorem cJ_two_window {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    528717002 / 10 ^ 10 ≤ cJ β 2 ∧ cJ β 2 ≤ 528751668 / 10 ^ 10 :=
  cJ_window 2 hβ1 hβ2 (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])

/-- The coefficient of the spin three halves on the window. -/
theorem cJ_three_window {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    577687410 / 10 ^ 11 ≤ cJ β 3 ∧ cJ β 3 ≤ 577742634 / 10 ^ 11 :=
  cJ_window 3 hβ1 hβ2 (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])

/-- The coefficient of the spin two on the window. -/
theorem cJ_four_window {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    474244132 / 10 ^ 12 ≤ cJ β 4 ∧ cJ β 4 ≤ 474303807 / 10 ^ 12 :=
  cJ_window 4 hβ1 hβ2 (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])

/-- The coefficient of the spin five halves on the window. -/
theorem cJ_five_window {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    311778849 / 10 ^ 13 ≤ cJ β 5 ∧ cJ β 5 ≤ 311828008 / 10 ^ 13 :=
  cJ_window 5 hβ1 hβ2 (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])

/-- The coefficient of the spin three on the window. -/
theorem cJ_six_window {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    170916090 / 10 ^ 14 ≤ cJ β 6 ∧ cJ β 6 ≤ 170953402 / 10 ^ 14 :=
  cJ_window 6 hβ1 hβ2 (by norm_num) (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])

/-- **The box** of the six coefficients of the weight on the window. -/
structure BoxW (c1 c2 c3 c4 c5 c6 : ℝ) : Prop where
  /-- The floor of the coefficient of the spin one half. -/
  l1 : 3237518 / 10 ^ 7 ≤ c1
  /-- The ceiling of the coefficient of the spin one half. -/
  u1 : c1 ≤ 323764 / 10 ^ 6
  /-- The floor of the coefficient of the spin one. -/
  l2 : 528717002 / 10 ^ 10 ≤ c2
  /-- The ceiling of the coefficient of the spin one. -/
  u2 : c2 ≤ 528751668 / 10 ^ 10
  /-- The floor of the coefficient of the spin three halves. -/
  l3 : 577687410 / 10 ^ 11 ≤ c3
  /-- The ceiling of the coefficient of the spin three halves. -/
  u3 : c3 ≤ 577742634 / 10 ^ 11
  /-- The floor of the coefficient of the spin two. -/
  l4 : 474244132 / 10 ^ 12 ≤ c4
  /-- The ceiling of the coefficient of the spin two. -/
  u4 : c4 ≤ 474303807 / 10 ^ 12
  /-- The floor of the coefficient of the spin five halves. -/
  l5 : 311778849 / 10 ^ 13 ≤ c5
  /-- The ceiling of the coefficient of the spin five halves. -/
  u5 : c5 ≤ 311828008 / 10 ^ 13
  /-- The floor of the coefficient of the spin three. -/
  l6 : 170916090 / 10 ^ 14 ≤ c6
  /-- The ceiling of the coefficient of the spin three. -/
  u6 : c6 ≤ 170953402 / 10 ^ 14

/-- The box of the two coefficients of the sea cut at the spin one on the window. -/
structure BoxH (c1 c2 : ℝ) : Prop where
  /-- The floor of the coefficient of the spin one half. -/
  l1 : 3237518 / 10 ^ 7 ≤ c1
  /-- The ceiling of the coefficient of the spin one half. -/
  u1 : c1 ≤ 323764 / 10 ^ 6
  /-- The floor of the coefficient of the spin one. -/
  l2 : 528717002 / 10 ^ 10 ≤ c2
  /-- The ceiling of the coefficient of the spin one. -/
  u2 : c2 ≤ 528751668 / 10 ^ 10

/-- The coefficients of the weight on the window are in the box. -/
theorem boxW_cJ {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    BoxW (cJ β 1) (cJ β 2) (cJ β 3) (cJ β 4) (cJ β 5) (cJ β 6) :=
  ⟨(cJ_one_window hβ1 hβ2).1, (cJ_one_window hβ1 hβ2).2, (cJ_two_window hβ1 hβ2).1,
    (cJ_two_window hβ1 hβ2).2, (cJ_three_window hβ1 hβ2).1, (cJ_three_window hβ1 hβ2).2,
    (cJ_four_window hβ1 hβ2).1, (cJ_four_window hβ1 hβ2).2, (cJ_five_window hβ1 hβ2).1,
    (cJ_five_window hβ1 hβ2).2, (cJ_six_window hβ1 hβ2).1, (cJ_six_window hβ1 hβ2).2⟩

theorem boxH_cJ {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    BoxH (cJ β 1) (cJ β 2) :=
  ⟨(cJ_one_window hβ1 hβ2).1, (cJ_one_window hβ1 hβ2).2, (cJ_two_window hβ1 hβ2).1,
    (cJ_two_window hβ1 hβ2).2⟩

/-- Linear arithmetic with the twelve bounds of a box. -/
local macro "boxw_arith " h:ident : tactic =>
  `(tactic| linarith [($h).l1, ($h).u1, ($h).l2, ($h).u2, ($h).l3, ($h).u3, ($h).l4, ($h).u4,
    ($h).l5, ($h).u5, ($h).l6, ($h).u6])

/-- Linear arithmetic with the four bounds of the box of the sea cut at the spin one. -/
local macro "boxh_arith " h:ident : tactic =>
  `(tactic| linarith [($h).l1, ($h).u1, ($h).l2, ($h).u2])

/-! ## Section 2. The chain of the weight cut at the spin three -/

/-- The parameter of the lowering in the sea of the weight cut at the spin three. -/
def thW : ℝ := 1 / 25

/-- The ratio of the members of the chain. -/
def bW : ℝ := 3297 / 10000

/-- The ceiling of the constant of the branch over the multiplier. -/
def lamW : ℝ := 192 / 100000

theorem thW_nonneg : 0 ≤ thW := by
  unfold thW
  norm_num

theorem thW_le_one : thW ≤ 1 := by
  unfold thW
  norm_num

theorem bW_nonneg : 0 ≤ bW := by
  unfold bW
  norm_num

theorem lamW_nonneg : 0 ≤ lamW := by
  unfold lamW
  norm_num

/-- The vector of the weight cut at the spin three. -/
def v0 (c1 c2 c3 c4 c5 c6 : ℝ) : Vec := ⟨1, c1, c2, c3, c4, c5, c6⟩

/-- The first vector that goes on. -/
def v1 (c1 c2 c3 c4 c5 c6 : ℝ) : Vec :=
  ⟨101 / 100 * c1 - 49 / 100 * c3 - 299 / 100 * c5, 2 * (c2 + c4 + c6), 3 * (c3 + c5),
    4 * (c4 + c6), 5 * c5, 6 * c6, 0⟩

/-- The second vector that goes on. -/
def v2 (c2 c3 c4 c5 c6 : ℝ) : Vec :=
  ⟨101 / 50 * c2 + 3 / 50 * c4 - 447 / 25 * c6, 6 * c3 + 16 * c5, 12 * c4 + 30 * c6, 20 * c5,
    30 * c6, 0, 0⟩

/-- The third vector that goes on. -/
def v3 (c3 c4 c5 c6 : ℝ) : Vec :=
  ⟨303 / 50 * c3 + 159 / 25 * c5, 24 * c4 + 120 * c6, 60 * c5, 120 * c6, 0, 0, 0⟩

/-- The fourth vector that goes on. -/
def v4 (c4 c5 c6 : ℝ) : Vec := ⟨606 / 25 * c4 + 312 / 5 * c6, 120 * c5, 360 * c6, 0, 0, 0, 0⟩

/-- The fifth vector that goes on. -/
def v5 (c5 c6 : ℝ) : Vec := ⟨4000 / 33 * c5, 720 * c6, 0, 0, 0, 0, 0⟩

/-- The constant that goes on from the fifth vector. -/
def k6 (c6 : ℝ) : ℝ := 8000 / 11 * c6

section Chain

variable {c1 c2 c3 c4 c5 c6 : ℝ}

theorem v0_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : (v0 c1 c2 c3 c4 c5 c6).Nonneg := by
  simp only [Vec.Nonneg, v0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> boxw_arith hb

theorem nxV_v0 (hb : BoxW c1 c2 c3 c4 c5 c6) :
    nxV thW (v0 c1 c2 c3 c4 c5 c6) = v1 c1 c2 c3 c4 c5 c6 := by
  have h1 : thW * tV (v0 c1 c2 c3 c4 c5 c6) ≤ d0V (v0 c1 c2 c3 c4 c5 c6) := by
    simp only [thW, tV, d0V, v0]
    boxw_arith hb
  have h2 : (d0V (v0 c1 c2 c3 c4 c5 c6) - thW * tV (v0 c1 c2 c3 c4 c5 c6)) / 4 ≤
      (1 - thW) * tV (v0 c1 c2 c3 c4 c5 c6) := by
    simp only [thW, tV, d0V, v0]
    boxw_arith hb
  rw [nxV_eq, rhoV_of_le h1 h2]
  simp only [thW, tV, d0V, v0, v1]
  congr 1
  ring

theorem nxV_v1 (hb : BoxW c1 c2 c3 c4 c5 c6) :
    nxV thW (v1 c1 c2 c3 c4 c5 c6) = v2 c2 c3 c4 c5 c6 := by
  have h1 : thW * tV (v1 c1 c2 c3 c4 c5 c6) ≤ d0V (v1 c1 c2 c3 c4 c5 c6) := by
    simp only [thW, tV, d0V, v1]
    boxw_arith hb
  have h2 : (d0V (v1 c1 c2 c3 c4 c5 c6) - thW * tV (v1 c1 c2 c3 c4 c5 c6)) / 4 ≤
      (1 - thW) * tV (v1 c1 c2 c3 c4 c5 c6) := by
    simp only [thW, tV, d0V, v1]
    boxw_arith hb
  rw [nxV_eq, rhoV_of_le h1 h2]
  simp only [thW, tV, d0V, v1, v2]
  congr 1 <;> ring

theorem nxV_v2 (hb : BoxW c1 c2 c3 c4 c5 c6) :
    nxV thW (v2 c2 c3 c4 c5 c6) = v3 c3 c4 c5 c6 := by
  have h1 : thW * tV (v2 c2 c3 c4 c5 c6) ≤ d0V (v2 c2 c3 c4 c5 c6) := by
    simp only [thW, tV, d0V, v2]
    boxw_arith hb
  have h2 : (d0V (v2 c2 c3 c4 c5 c6) - thW * tV (v2 c2 c3 c4 c5 c6)) / 4 ≤
      (1 - thW) * tV (v2 c2 c3 c4 c5 c6) := by
    simp only [thW, tV, d0V, v2]
    boxw_arith hb
  rw [nxV_eq, rhoV_of_le h1 h2]
  simp only [thW, tV, d0V, v2, v3]
  congr 1 <;> ring

theorem nxV_v3 (hb : BoxW c1 c2 c3 c4 c5 c6) :
    nxV thW (v3 c3 c4 c5 c6) = v4 c4 c5 c6 := by
  have h1 : thW * tV (v3 c3 c4 c5 c6) ≤ d0V (v3 c3 c4 c5 c6) := by
    simp only [thW, tV, d0V, v3]
    boxw_arith hb
  have h2 : (d0V (v3 c3 c4 c5 c6) - thW * tV (v3 c3 c4 c5 c6)) / 4 ≤
      (1 - thW) * tV (v3 c3 c4 c5 c6) := by
    simp only [thW, tV, d0V, v3]
    boxw_arith hb
  rw [nxV_eq, rhoV_of_le h1 h2]
  simp only [thW, tV, d0V, v3, v4]
  congr 1 <;> ring

theorem nxV_v4 (hb : BoxW c1 c2 c3 c4 c5 c6) : nxV thW (v4 c4 c5 c6) = v5 c5 c6 := by
  have h : d0V (v4 c4 c5 c6) < thW * tV (v4 c4 c5 c6) := by
    simp only [thW, tV, d0V, v4]
    boxw_arith hb
  rw [nxV_eq, rhoV_of_lt h]
  simp only [thW, tV, d0V, v4, v5]
  congr 1 <;> ring

theorem nxV_v5 (hb : BoxW c1 c2 c3 c4 c5 c6) : nxV thW (v5 c5 c6) = constV (k6 c6) := by
  have h : d0V (v5 c5 c6) < thW * tV (v5 c5 c6) := by
    simp only [thW, tV, d0V, v5]
    boxw_arith hb
  rw [nxV_eq, rhoV_of_lt h]
  simp only [thW, tV, d0V, v5, constV, k6]
  congr 1 <;> ring

theorem v1_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : (v1 c1 c2 c3 c4 c5 c6).Nonneg := by
  rw [← nxV_v0 hb]
  exact nonneg_nxV thW_nonneg thW_le_one (v0_nonneg hb)

theorem v2_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : (v2 c2 c3 c4 c5 c6).Nonneg := by
  rw [← nxV_v1 hb]
  exact nonneg_nxV thW_nonneg thW_le_one (v1_nonneg hb)

theorem v3_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : (v3 c3 c4 c5 c6).Nonneg := by
  rw [← nxV_v2 hb]
  exact nonneg_nxV thW_nonneg thW_le_one (v2_nonneg hb)

theorem v4_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : (v4 c4 c5 c6).Nonneg := by
  rw [← nxV_v3 hb]
  exact nonneg_nxV thW_nonneg thW_le_one (v3_nonneg hb)

theorem v5_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : (v5 c5 c6).Nonneg := by
  rw [← nxV_v4 hb]
  exact nonneg_nxV thW_nonneg thW_le_one (v4_nonneg hb)

theorem k6_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : 0 ≤ k6 c6 := by
  unfold k6
  boxw_arith hb

/-! ### The members of the branch -/

theorem bkV_v0 (hb : BoxW c1 c2 c3 c4 c5 c6) :
    bkV thW (v0 c1 c2 c3 c4 c5 c6) = constV (4 * c4 + 10 * c6) := by
  refine bkV_eq_constV (θ := thW) (a := v0 c1 c2 c3 c4 c5 c6) ?_ ?_ ?_ ?_
  · simp only [thW, v0]
    boxw_arith hb
  · simp only [v0]
    boxw_arith hb
  · simp only [v0]
    boxw_arith hb
  · simp only [v0]
    boxw_arith hb

theorem bkV_v1 (hb : BoxW c1 c2 c3 c4 c5 c6) :
    bkV thW (v1 c1 c2 c3 c4 c5 c6) = constV (20 * c5) := by
  have h1 : 2 * (v1 c1 c2 c3 c4 c5 c6).a3 + 12 * (v1 c1 c2 c3 c4 c5 c6).a5 ≤
      thW * (v1 c1 c2 c3 c4 c5 c6).a1 := by
    simp only [thW, v1]
    boxw_arith hb
  have h2 : 6 * (v1 c1 c2 c3 c4 c5 c6).a4 + 24 * (v1 c1 c2 c3 c4 c5 c6).a6 ≤
      (v1 c1 c2 c3 c4 c5 c6).a2 := by
    simp only [v1]
    boxw_arith hb
  have h3 : 12 * (v1 c1 c2 c3 c4 c5 c6).a5 ≤ 2 * (v1 c1 c2 c3 c4 c5 c6).a3 := by
    simp only [v1]
    boxw_arith hb
  have h4 : 20 * (v1 c1 c2 c3 c4 c5 c6).a6 ≤ 3 * (v1 c1 c2 c3 c4 c5 c6).a4 := by
    simp only [v1]
    boxw_arith hb
  rw [bkV_eq_constV h1 h2 h3 h4]
  simp only [v1]
  congr 1
  ring

theorem bkV_v2 (hb : BoxW c1 c2 c3 c4 c5 c6) :
    bkV thW (v2 c2 c3 c4 c5 c6) = constV (120 * c6) := by
  have h1 : 2 * (v2 c2 c3 c4 c5 c6).a3 + 12 * (v2 c2 c3 c4 c5 c6).a5 ≤
      thW * (v2 c2 c3 c4 c5 c6).a1 := by
    simp only [thW, v2]
    boxw_arith hb
  have h2 : 6 * (v2 c2 c3 c4 c5 c6).a4 + 24 * (v2 c2 c3 c4 c5 c6).a6 ≤
      (v2 c2 c3 c4 c5 c6).a2 := by
    simp only [v2]
    boxw_arith hb
  have h3 : 12 * (v2 c2 c3 c4 c5 c6).a5 ≤ 2 * (v2 c2 c3 c4 c5 c6).a3 := by
    simp only [v2]
    boxw_arith hb
  have h4 : 20 * (v2 c2 c3 c4 c5 c6).a6 ≤ 3 * (v2 c2 c3 c4 c5 c6).a4 := by
    simp only [v2]
    boxw_arith hb
  rw [bkV_eq_constV h1 h2 h3 h4]
  simp only [v2]
  congr 1
  ring

theorem bkV_v3 (hb : BoxW c1 c2 c3 c4 c5 c6) : bkV thW (v3 c3 c4 c5 c6) = constV 0 := by
  have h1 : 2 * (v3 c3 c4 c5 c6).a3 + 12 * (v3 c3 c4 c5 c6).a5 ≤
      thW * (v3 c3 c4 c5 c6).a1 := by
    simp only [thW, v3]
    boxw_arith hb
  have h2 : 6 * (v3 c3 c4 c5 c6).a4 + 24 * (v3 c3 c4 c5 c6).a6 ≤ (v3 c3 c4 c5 c6).a2 := by
    simp only [v3]
    boxw_arith hb
  have h3 : 12 * (v3 c3 c4 c5 c6).a5 ≤ 2 * (v3 c3 c4 c5 c6).a3 := by
    simp only [v3]
    boxw_arith hb
  have h4 : 20 * (v3 c3 c4 c5 c6).a6 ≤ 3 * (v3 c3 c4 c5 c6).a4 := by
    simp only [v3]
    boxw_arith hb
  rw [bkV_eq_constV h1 h2 h3 h4]
  simp only [v3]
  congr 1
  ring

theorem bkV_v4 (hb : BoxW c1 c2 c3 c4 c5 c6) : bkV thW (v4 c4 c5 c6) = constV 0 := by
  have h1 : 2 * (v4 c4 c5 c6).a3 + 12 * (v4 c4 c5 c6).a5 ≤ thW * (v4 c4 c5 c6).a1 := by
    simp only [thW, v4]
    boxw_arith hb
  have h2 : 6 * (v4 c4 c5 c6).a4 + 24 * (v4 c4 c5 c6).a6 ≤ (v4 c4 c5 c6).a2 := by
    simp only [v4]
    boxw_arith hb
  have h3 : 12 * (v4 c4 c5 c6).a5 ≤ 2 * (v4 c4 c5 c6).a3 := by
    simp only [v4]
    boxw_arith hb
  have h4 : 20 * (v4 c4 c5 c6).a6 ≤ 3 * (v4 c4 c5 c6).a4 := by
    simp only [v4]
    boxw_arith hb
  rw [bkV_eq_constV h1 h2 h3 h4]
  simp only [v4]
  congr 1
  ring

theorem bkV_v5 (hb : BoxW c1 c2 c3 c4 c5 c6) : bkV thW (v5 c5 c6) = constV 0 := by
  have h1 : 2 * (v5 c5 c6).a3 + 12 * (v5 c5 c6).a5 ≤ thW * (v5 c5 c6).a1 := by
    simp only [thW, v5]
    boxw_arith hb
  have h2 : 6 * (v5 c5 c6).a4 + 24 * (v5 c5 c6).a6 ≤ (v5 c5 c6).a2 := by
    simp only [v5]
    boxw_arith hb
  have h3 : 12 * (v5 c5 c6).a5 ≤ 2 * (v5 c5 c6).a3 := by
    simp only [v5]
    boxw_arith hb
  have h4 : 20 * (v5 c5 c6).a6 ≤ 3 * (v5 c5 c6).a4 := by
    simp only [v5]
    boxw_arith hb
  rw [bkV_eq_constV h1 h2 h3 h4]
  simp only [v5]
  congr 1
  ring

/-! ### The comparisons with the first member -/

theorem v0_le (c1 c2 c3 c4 c5 c6 : ℝ) :
    (v0 c1 c2 c3 c4 c5 c6).Le (smulV 1 (v0 c1 c2 c3 c4 c5 c6)) := by
  simp only [Vec.Le, smulV, v0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem v1_le (hb : BoxW c1 c2 c3 c4 c5 c6) :
    (v1 c1 c2 c3 c4 c5 c6).Le (smulV bW (v0 c1 c2 c3 c4 c5 c6)) := by
  simp only [Vec.Le, smulV, v1, v0, bW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> boxw_arith hb

theorem v2_le (hb : BoxW c1 c2 c3 c4 c5 c6) :
    (v2 c2 c3 c4 c5 c6).Le (smulV (bW ^ 2) (v0 c1 c2 c3 c4 c5 c6)) := by
  simp only [Vec.Le, smulV, v2, v0, bW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> boxw_arith hb

theorem v3_le (hb : BoxW c1 c2 c3 c4 c5 c6) :
    (v3 c3 c4 c5 c6).Le (smulV (bW ^ 3) (v0 c1 c2 c3 c4 c5 c6)) := by
  simp only [Vec.Le, smulV, v3, v0, bW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> boxw_arith hb

theorem v4_le (hb : BoxW c1 c2 c3 c4 c5 c6) :
    (v4 c4 c5 c6).Le (smulV (bW ^ 4) (v0 c1 c2 c3 c4 c5 c6)) := by
  simp only [Vec.Le, smulV, v4, v0, bW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> boxw_arith hb

theorem v5_le (hb : BoxW c1 c2 c3 c4 c5 c6) :
    (v5 c5 c6).Le (smulV (bW ^ 5) (v0 c1 c2 c3 c4 c5 c6)) := by
  simp only [Vec.Le, smulV, v5, v0, bW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> boxw_arith hb

theorem k6_le (hb : BoxW c1 c2 c3 c4 c5 c6) : k6 c6 ≤ bW ^ 6 := by
  simp only [k6, bW]
  boxw_arith hb

theorem bc0_le (hb : BoxW c1 c2 c3 c4 c5 c6) : 4 * c4 + 10 * c6 ≤ lamW * 1 := by
  simp only [lamW]
  boxw_arith hb

theorem bc1_le (hb : BoxW c1 c2 c3 c4 c5 c6) : 20 * c5 ≤ lamW * bW := by
  simp only [lamW, bW]
  boxw_arith hb

theorem bc2_le (hb : BoxW c1 c2 c3 c4 c5 c6) : 120 * c6 ≤ lamW * bW ^ 2 := by
  simp only [lamW, bW]
  boxw_arith hb

end Chain

/-! ## Section 3. The constant of a vector plays no part in its step -/

/-- Two vectors with the same coefficients except the constant. -/
def TailEq (a b : Vec) : Prop :=
  a.a1 = b.a1 ∧ a.a2 = b.a2 ∧ a.a3 = b.a3 ∧ a.a4 = b.a4 ∧ a.a5 = b.a5 ∧ a.a6 = b.a6

theorem TailEq.refl (a : Vec) : TailEq a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The vector that goes on does not read the constant. -/
theorem nxV_congr_tail (θ : ℝ) {a b : Vec} (h : TailEq a b) : nxV θ a = nxV θ b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have ht : tV a = tV b := by
    unfold tV
    rw [h1, h3, h5]
  have hd : d0V a = d0V b := by
    unfold d0V
    rw [h3, h5]
  have hr : rhoV θ a = rhoV θ b := by
    unfold rhoV
    rw [ht, hd]
  rw [nxV_eq, nxV_eq, ht, hr, h2, h3, h4, h5, h6]

/-- The member of the branch does not read the constant. -/
theorem bkV_congr_tail (θ : ℝ) {a b : Vec} (h : TailEq a b) : bkV θ a = bkV θ b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hm : muV θ a = muV θ b := by
    unfold muV
    rw [h1, h3, h5]
  unfold bkV
  rw [hm, h2, h3, h4, h5, h6]

theorem nonneg_of_tailEq {a b : Vec} (h0 : 0 ≤ a.a0) (h : TailEq a b) (hb : b.Nonneg) :
    a.Nonneg := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨h0, b1.trans_eq h1.symm, b2.trans_eq h2.symm, b3.trans_eq h3.symm,
    b4.trans_eq h4.symm, b5.trans_eq h5.symm, b6.trans_eq h6.symm⟩

theorem nonneg_of_flatV {a : Vec} (h0 : 0 ≤ a.a0) (h : flatV a) : a.Nonneg := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h0, h1.ge, h2.ge, h3.ge, h4.ge, h5.ge, h6.ge⟩

theorem le_smulV_of_tailEq {a b w : Vec} {m : ℝ} (h0 : a.a0 ≤ m * w.a0) (h : TailEq a b)
    (hb : b.Le (smulV m w)) : a.Le (smulV m w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨h0, h1.trans_le b1, h2.trans_le b2, h3.trans_le b3, h4.trans_le b4, h5.trans_le b5,
    h6.trans_le b6⟩

theorem le_smulV_of_flatV {a w : Vec} {m : ℝ} (h0 : a.a0 ≤ m * w.a0) (h : flatV a)
    (hw : w.Nonneg) (hm : 0 ≤ m) : a.Le (smulV m w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨-, w1, w2, w3, w4, w5, w6⟩ := hw
  exact ⟨h0, h1.trans_le (mul_nonneg hm w1), h2.trans_le (mul_nonneg hm w2),
    h3.trans_le (mul_nonneg hm w3), h4.trans_le (mul_nonneg hm w4),
    h5.trans_le (mul_nonneg hm w5), h6.trans_le (mul_nonneg hm w6)⟩

/-- The constant of the vector that goes on from a flat vector is zero. -/
theorem nxV_a0_of_flatV (θ : ℝ) {a : Vec} (h : flatV a) : (nxV θ a).a0 = 0 := by
  have e : (nxV θ a).a0 = tV a - rhoV θ a := rfl
  rw [e, tV_of_flatV h, rhoV_of_flatV θ h, sub_zero]

/-- **`X Q' − (Q − a₀)` is in the cone**, for a vector that is not negative: its coefficients
are `2 (a₂ + a₄ + a₆)`, `4 a₃ + 4 a₅`, `a₂ + 6 a₄ + 6 a₆`, `2 a₃ + 8 a₅`, `3 a₄ + 10 a₆`,
`4 a₅`, `5 a₆`. The statement a start asks of the members at the far site of its link. -/
theorem snn_X_mul_der_sub {a : Vec} (ha : a.Nonneg) :
    SNN (X * derivative (polyV a) - (polyV a - C a.a0)) := by
  rw [derivative_polyV, X_mul_polyV (a := dV a) rfl, ← polyV_constV a.a0]
  simp only [polyV_subV]
  apply snn_polyV
  obtain ⟨-, -, h2, h3, h4, h5, h6⟩ := ha
  simp only [Vec.Nonneg, subV, xV, dV, constV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The part of a vector at the spins from one. -/
def rV (a : Vec) : Vec := ⟨0, 0, a.a2, a.a3, a.a4, a.a5, a.a6⟩

/-- A polynomial is its constant, its multiple of `X` and its part at the spins from one. -/
theorem polyV_split (a : Vec) : polyV a = C a.a0 + C a.a1 * X + polyV (rV a) := by
  simp only [polyV, rV, map_zero]
  ring

theorem snn_rV {a : Vec} (ha : a.Nonneg) : SNN (polyV (rV a)) := by
  obtain ⟨-, -, h2, h3, h4, h5, h6⟩ := ha
  exact snn_polyV ⟨le_refl 0, le_refl 0, h2, h3, h4, h5, h6⟩

/-- **`X Q' − (a₁ X + R + R)` is in the cone**, `R` the part of `Q` at the spins from one, for
a vector that is not negative: its coefficients are `2 (a₂ + a₄ + a₆)`, `4 a₃ + 4 a₅`,
`6 a₄ + 6 a₆`, `a₃ + 8 a₅`, `2 a₄ + 10 a₆`, `3 a₅`, `4 a₆`. The statement the start of the spin
one asks of the members at the far site of its link. -/
theorem snn_X_mul_der_sub_split {a : Vec} (ha : a.Nonneg) :
    SNN (X * derivative (polyV a) - (C a.a1 * X + polyV (rV a) + polyV (rV a))) := by
  rw [derivative_polyV, X_mul_polyV (a := dV a) rfl, ← polyV_xmV a.a1, sub_add_eq_sub_sub,
    sub_add_eq_sub_sub]
  simp only [polyV_subV]
  apply snn_polyV
  obtain ⟨-, -, h2, h3, h4, h5, h6⟩ := ha
  simp only [Vec.Nonneg, subV, xV, dV, xmV, rV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## Section 4. The sea of the weight cut at the spin three with its multipliers -/

/-- **A member of the sea of the weight cut at the spin three with a multiplier `m`**: a vector
whose constant is in `[0, m]` and whose other coefficients are those of the `n`-th member of
the chain of the weight with `bⁿ ≤ m`, or are zero. -/
def SeaW (c1 c2 c3 c4 c5 c6 : ℝ) (a : Vec) (m : ℝ) : Prop :=
  0 ≤ a.a0 ∧ a.a0 ≤ m ∧
    ((TailEq a (v0 c1 c2 c3 c4 c5 c6) ∧ 1 ≤ m) ∨ (TailEq a (v1 c1 c2 c3 c4 c5 c6) ∧ bW ≤ m) ∨
      (TailEq a (v2 c2 c3 c4 c5 c6) ∧ bW ^ 2 ≤ m) ∨ (TailEq a (v3 c3 c4 c5 c6) ∧ bW ^ 3 ≤ m) ∨
      (TailEq a (v4 c4 c5 c6) ∧ bW ^ 4 ≤ m) ∨ (TailEq a (v5 c5 c6) ∧ bW ^ 5 ≤ m) ∨ flatV a)

section SeaOfTheWeight

variable {c1 c2 c3 c4 c5 c6 : ℝ}

theorem v1_a0_le (hb : BoxW c1 c2 c3 c4 c5 c6) : (v1 c1 c2 c3 c4 c5 c6).a0 ≤ bW := by
  simp only [v1, bW]
  boxw_arith hb

theorem v2_a0_le (hb : BoxW c1 c2 c3 c4 c5 c6) : (v2 c2 c3 c4 c5 c6).a0 ≤ bW ^ 2 := by
  simp only [v2, bW]
  boxw_arith hb

theorem v3_a0_le (hb : BoxW c1 c2 c3 c4 c5 c6) : (v3 c3 c4 c5 c6).a0 ≤ bW ^ 3 := by
  simp only [v3, bW]
  boxw_arith hb

theorem v4_a0_le (hb : BoxW c1 c2 c3 c4 c5 c6) : (v4 c4 c5 c6).a0 ≤ bW ^ 4 := by
  simp only [v4, bW]
  boxw_arith hb

theorem v5_a0_le (hb : BoxW c1 c2 c3 c4 c5 c6) : (v5 c5 c6).a0 ≤ bW ^ 5 := by
  simp only [v5, bW]
  boxw_arith hb

/-- The constant of the derivative of the weight is under `b`. -/
theorem t0_le (hb : BoxW c1 c2 c3 c4 c5 c6) : c1 + c3 + c5 ≤ bW := by
  simp only [bW]
  boxw_arith hb

theorem t0_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : 0 ≤ c1 + c3 + c5 := by
  boxw_arith hb

theorem bc0_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : 0 ≤ 4 * c4 + 10 * c6 := by
  boxw_arith hb

theorem bc1_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : 0 ≤ 20 * c5 := by
  boxw_arith hb

theorem bc2_nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) : 0 ≤ 120 * c6 := by
  boxw_arith hb

/-- The first member is in the sea with every multiplier from one on. -/
theorem SeaW.of_v0 {m : ℝ} (hm : 1 ≤ m) :
    SeaW c1 c2 c3 c4 c5 c6 (v0 c1 c2 c3 c4 c5 c6) m :=
  ⟨zero_le_one, hm, Or.inl ⟨TailEq.refl _, hm⟩⟩

theorem SeaW.of_v1 (hb : BoxW c1 c2 c3 c4 c5 c6) {m : ℝ} (hm : bW ≤ m) :
    SeaW c1 c2 c3 c4 c5 c6 (v1 c1 c2 c3 c4 c5 c6) m :=
  ⟨(v1_nonneg hb).1, (v1_a0_le hb).trans hm, Or.inr (Or.inl ⟨TailEq.refl _, hm⟩)⟩

theorem SeaW.of_v2 (hb : BoxW c1 c2 c3 c4 c5 c6) {m : ℝ} (hm : bW ^ 2 ≤ m) :
    SeaW c1 c2 c3 c4 c5 c6 (v2 c2 c3 c4 c5 c6) m :=
  ⟨(v2_nonneg hb).1, (v2_a0_le hb).trans hm, Or.inr (Or.inr (Or.inl ⟨TailEq.refl _, hm⟩))⟩

theorem SeaW.of_v3 (hb : BoxW c1 c2 c3 c4 c5 c6) {m : ℝ} (hm : bW ^ 3 ≤ m) :
    SeaW c1 c2 c3 c4 c5 c6 (v3 c3 c4 c5 c6) m :=
  ⟨(v3_nonneg hb).1, (v3_a0_le hb).trans hm,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨TailEq.refl _, hm⟩)))⟩

theorem SeaW.of_v4 (hb : BoxW c1 c2 c3 c4 c5 c6) {m : ℝ} (hm : bW ^ 4 ≤ m) :
    SeaW c1 c2 c3 c4 c5 c6 (v4 c4 c5 c6) m :=
  ⟨(v4_nonneg hb).1, (v4_a0_le hb).trans hm,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨TailEq.refl _, hm⟩))))⟩

theorem SeaW.of_v5 (hb : BoxW c1 c2 c3 c4 c5 c6) {m : ℝ} (hm : bW ^ 5 ≤ m) :
    SeaW c1 c2 c3 c4 c5 c6 (v5 c5 c6) m :=
  ⟨(v5_nonneg hb).1, (v5_a0_le hb).trans hm,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨TailEq.refl _, hm⟩)))))⟩

/-- A flat vector with its constant in `[0, m]` is in the sea. -/
theorem SeaW.of_flat {a : Vec} {m : ℝ} (h0 : 0 ≤ a.a0) (h0m : a.a0 ≤ m) (hf : flatV a) :
    SeaW c1 c2 c3 c4 c5 c6 a m :=
  ⟨h0, h0m, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf)))))⟩

/-- A constant in `[0, m]` is in the sea. -/
theorem SeaW.const {c m : ℝ} (hc : 0 ≤ c) (hcm : c ≤ m) :
    SeaW c1 c2 c3 c4 c5 c6 (constV c) m :=
  SeaW.of_flat hc hcm (flatV_constV c)

/-- **The derivative of the weight is in the sea** with every multiplier from `b` on: the
member a start leaves at the link it has passed. -/
theorem SeaW.of_dV_v0 (hb : BoxW c1 c2 c3 c4 c5 c6) {m : ℝ} (hm : bW ≤ m) :
    SeaW c1 c2 c3 c4 c5 c6 (dV (v0 c1 c2 c3 c4 c5 c6)) m :=
  ⟨t0_nonneg hb, (t0_le hb).trans hm,
    Or.inr (Or.inl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hm⟩)⟩

theorem SeaW.mult_nonneg {a : Vec} {m : ℝ} (h : SeaW c1 c2 c3 c4 c5 c6 a m) : 0 ≤ m :=
  h.1.trans h.2.1

theorem SeaW.nonneg (hb : BoxW c1 c2 c3 c4 c5 c6) {a : Vec} {m : ℝ}
    (h : SeaW c1 c2 c3 c4 c5 c6 a m) : a.Nonneg := by
  rcases h with ⟨h0, -, ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | hf⟩
  · exact nonneg_of_tailEq h0 ht (v0_nonneg hb)
  · exact nonneg_of_tailEq h0 ht (v1_nonneg hb)
  · exact nonneg_of_tailEq h0 ht (v2_nonneg hb)
  · exact nonneg_of_tailEq h0 ht (v3_nonneg hb)
  · exact nonneg_of_tailEq h0 ht (v4_nonneg hb)
  · exact nonneg_of_tailEq h0 ht (v5_nonneg hb)
  · exact nonneg_of_flatV h0 hf

/-- A member of the sea with the multiplier `m` is at most `m` times the first member. -/
theorem SeaW.le (hb : BoxW c1 c2 c3 c4 c5 c6) {a : Vec} {m : ℝ}
    (h : SeaW c1 c2 c3 c4 c5 c6 a m) : a.Le (smulV m (v0 c1 c2 c3 c4 c5 c6)) := by
  have hm0 := h.mult_nonneg
  have hw := v0_nonneg hb
  rcases h with ⟨-, h0m, ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩ | hf⟩
  · exact le_smulV_of_tailEq (h0m.trans_eq (mul_one m).symm) ht
      ((v0_le c1 c2 c3 c4 c5 c6).of_le_smulV hw hm)
  · exact le_smulV_of_tailEq (h0m.trans_eq (mul_one m).symm) ht
      ((v1_le hb).of_le_smulV hw hm)
  · exact le_smulV_of_tailEq (h0m.trans_eq (mul_one m).symm) ht
      ((v2_le hb).of_le_smulV hw hm)
  · exact le_smulV_of_tailEq (h0m.trans_eq (mul_one m).symm) ht
      ((v3_le hb).of_le_smulV hw hm)
  · exact le_smulV_of_tailEq (h0m.trans_eq (mul_one m).symm) ht
      ((v4_le hb).of_le_smulV hw hm)
  · exact le_smulV_of_tailEq (h0m.trans_eq (mul_one m).symm) ht
      ((v5_le hb).of_le_smulV hw hm)
  · exact le_smulV_of_flatV (h0m.trans_eq (mul_one m).symm) hf hw hm0

/-- **The vector that goes on from a member of the sea** is in the sea with `b` times the
multiplier. -/
theorem SeaW.nxt (hb : BoxW c1 c2 c3 c4 c5 c6) {a : Vec} {m : ℝ}
    (h : SeaW c1 c2 c3 c4 c5 c6 a m) : SeaW c1 c2 c3 c4 c5 c6 (nxV thW a) (bW * m) := by
  have hb0 := bW_nonneg
  have hm0 := h.mult_nonneg
  rcases h with ⟨-, -, ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩ | hf⟩
  · rw [nxV_congr_tail thW ht, nxV_v0 hb]
    exact SeaW.of_v1 hb (le_mul_of_one_le_right hb0 hm)
  · rw [nxV_congr_tail thW ht, nxV_v1 hb]
    have e : bW ^ 2 = bW * bW := by ring
    exact SeaW.of_v2 hb (e.trans_le (mul_le_mul_of_nonneg_left hm hb0))
  · rw [nxV_congr_tail thW ht, nxV_v2 hb]
    have e : bW ^ 3 = bW * bW ^ 2 := by ring
    exact SeaW.of_v3 hb (e.trans_le (mul_le_mul_of_nonneg_left hm hb0))
  · rw [nxV_congr_tail thW ht, nxV_v3 hb]
    have e : bW ^ 4 = bW * bW ^ 3 := by ring
    exact SeaW.of_v4 hb (e.trans_le (mul_le_mul_of_nonneg_left hm hb0))
  · rw [nxV_congr_tail thW ht, nxV_v4 hb]
    have e : bW ^ 5 = bW * bW ^ 4 := by ring
    exact SeaW.of_v5 hb (e.trans_le (mul_le_mul_of_nonneg_left hm hb0))
  · rw [nxV_congr_tail thW ht, nxV_v5 hb]
    have e : bW ^ 6 = bW * bW ^ 5 := by ring
    exact SeaW.const (k6_nonneg hb)
      ((k6_le hb).trans (e.trans_le (mul_le_mul_of_nonneg_left hm hb0)))
  · have e := nxV_a0_of_flatV thW hf
    exact SeaW.of_flat e.ge (e.le.trans (mul_nonneg hb0 hm0)) (flatV_nxV_of_flatV thW hf)

/-- **The member of the branch of a member of the sea** is a constant in the sea with `lam`
times the multiplier. -/
theorem SeaW.brn (hb : BoxW c1 c2 c3 c4 c5 c6) {a : Vec} {m : ℝ}
    (h : SeaW c1 c2 c3 c4 c5 c6 a m) : SeaW c1 c2 c3 c4 c5 c6 (bkV thW a) (lamW * m) := by
  have hl0 := lamW_nonneg
  have hz : (0 : ℝ) ≤ lamW * m := mul_nonneg hl0 h.mult_nonneg
  rcases h with ⟨-, -, ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | hf⟩
  · rw [bkV_congr_tail thW ht, bkV_v0 hb]
    exact SeaW.const (bc0_nonneg hb) ((bc0_le hb).trans (mul_le_mul_of_nonneg_left hm hl0))
  · rw [bkV_congr_tail thW ht, bkV_v1 hb]
    exact SeaW.const (bc1_nonneg hb) ((bc1_le hb).trans (mul_le_mul_of_nonneg_left hm hl0))
  · rw [bkV_congr_tail thW ht, bkV_v2 hb]
    exact SeaW.const (bc2_nonneg hb) ((bc2_le hb).trans (mul_le_mul_of_nonneg_left hm hl0))
  · rw [bkV_congr_tail thW ht, bkV_v3 hb]
    exact SeaW.const (le_refl 0) hz
  · rw [bkV_congr_tail thW ht, bkV_v4 hb]
    exact SeaW.const (le_refl 0) hz
  · rw [bkV_congr_tail thW ht, bkV_v5 hb]
    exact SeaW.const (le_refl 0) hz
  · rw [bkV_of_flatV thW hf]
    exact SeaW.const (le_refl 0) hz

/-- The member of the branch of a member of the sea is flat. -/
theorem SeaW.brn_flat (hb : BoxW c1 c2 c3 c4 c5 c6) {a : Vec} {m : ℝ}
    (h : SeaW c1 c2 c3 c4 c5 c6 a m) : flatV (bkV thW a) := by
  rcases h with ⟨-, -, ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | hf⟩
  · rw [bkV_congr_tail thW ht, bkV_v0 hb]
    exact flatV_constV _
  · rw [bkV_congr_tail thW ht, bkV_v1 hb]
    exact flatV_constV _
  · rw [bkV_congr_tail thW ht, bkV_v2 hb]
    exact flatV_constV _
  · rw [bkV_congr_tail thW ht, bkV_v3 hb]
    exact flatV_constV _
  · rw [bkV_congr_tail thW ht, bkV_v4 hb]
    exact flatV_constV _
  · rw [bkV_congr_tail thW ht, bkV_v5 hb]
    exact flatV_constV _
  · exact flatV_bkV_of_flatV thW hf

end SeaOfTheWeight

/-! ## Section 5. The sea cut at the spin one -/

/-- The ratio of the members of the chain of the sea cut at the spin one. -/
def bH : ℝ := 3267 / 10000

theorem bH_nonneg : 0 ≤ bH := by
  unfold bH
  norm_num

/-- The vector of the sea cut at the spin one. -/
def u0 (c1 c2 : ℝ) : Vec := ⟨1, c1, c2, 0, 0, 0, 0⟩

/-- The vector that goes on from the sea cut at the spin one. -/
def u1 (c1 c2 : ℝ) : Vec := ⟨c1, 2 * c2, 0, 0, 0, 0, 0⟩

/-- **A member of the sea cut at the spin one with a multiplier `m`.** -/
def SeaH (c1 c2 : ℝ) (a : Vec) (m : ℝ) : Prop :=
  0 ≤ a.a0 ∧ a.a0 ≤ m ∧
    ((TailEq a (u0 c1 c2) ∧ 1 ≤ m) ∨ (TailEq a (u1 c1 c2) ∧ bH ≤ m) ∨ flatV a)

section SeaCutAtTheSpinOne

variable {c1 c2 : ℝ}

theorem u0_nonneg (hb : BoxH c1 c2) : (u0 c1 c2).Nonneg := by
  simp only [Vec.Nonneg, u0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> boxh_arith hb

theorem u1_nonneg (hb : BoxH c1 c2) : (u1 c1 c2).Nonneg := by
  simp only [Vec.Nonneg, u1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> boxh_arith hb

theorem nxV_u0 (hb : BoxH c1 c2) : nxV 0 (u0 c1 c2) = u1 c1 c2 := by
  have h1 : (0 : ℝ) * tV (u0 c1 c2) ≤ d0V (u0 c1 c2) := by
    simp only [tV, d0V, u0]
    boxh_arith hb
  have h2 : (d0V (u0 c1 c2) - 0 * tV (u0 c1 c2)) / 4 ≤ (1 - 0) * tV (u0 c1 c2) := by
    simp only [tV, d0V, u0]
    boxh_arith hb
  rw [nxV_eq, rhoV_of_le h1 h2]
  simp only [tV, d0V, u0, u1]
  congr 1 <;> ring

theorem nxV_u1 (hb : BoxH c1 c2) : nxV 0 (u1 c1 c2) = constV (2 * c2) := by
  have h1 : (0 : ℝ) * tV (u1 c1 c2) ≤ d0V (u1 c1 c2) := by
    simp only [tV, d0V, u1]
    boxh_arith hb
  have h2 : (d0V (u1 c1 c2) - 0 * tV (u1 c1 c2)) / 4 ≤ (1 - 0) * tV (u1 c1 c2) := by
    simp only [tV, d0V, u1]
    boxh_arith hb
  rw [nxV_eq, rhoV_of_le h1 h2]
  simp only [tV, d0V, u1, constV]
  congr 1 <;> ring

theorem bkV_u0 (hb : BoxH c1 c2) : bkV 0 (u0 c1 c2) = constV 0 := by
  have h1 : 2 * (u0 c1 c2).a3 + 12 * (u0 c1 c2).a5 ≤ 0 * (u0 c1 c2).a1 := by
    simp only [u0]
    boxh_arith hb
  have h2 : 6 * (u0 c1 c2).a4 + 24 * (u0 c1 c2).a6 ≤ (u0 c1 c2).a2 := by
    simp only [u0]
    boxh_arith hb
  have h3 : 12 * (u0 c1 c2).a5 ≤ 2 * (u0 c1 c2).a3 := by
    simp only [u0]
    boxh_arith hb
  have h4 : 20 * (u0 c1 c2).a6 ≤ 3 * (u0 c1 c2).a4 := by
    simp only [u0]
    boxh_arith hb
  rw [bkV_eq_constV h1 h2 h3 h4]
  simp only [u0]
  congr 1
  ring

theorem bkV_u1 (c1 c2 : ℝ) : bkV 0 (u1 c1 c2) = constV 0 := by
  have h1 : 2 * (u1 c1 c2).a3 + 12 * (u1 c1 c2).a5 ≤ 0 * (u1 c1 c2).a1 := by
    simp only [u1]
    linarith
  have h2 : 6 * (u1 c1 c2).a4 + 24 * (u1 c1 c2).a6 ≤ (u1 c1 c2).a2 := by
    simp only [u1]
    linarith
  have h3 : 12 * (u1 c1 c2).a5 ≤ 2 * (u1 c1 c2).a3 := by
    simp only [u1]
    linarith
  have h4 : 20 * (u1 c1 c2).a6 ≤ 3 * (u1 c1 c2).a4 := by
    simp only [u1]
    linarith
  rw [bkV_eq_constV h1 h2 h3 h4]
  simp only [u1]
  congr 1
  ring

theorem u0_le (c1 c2 : ℝ) : (u0 c1 c2).Le (smulV 1 (u0 c1 c2)) := by
  simp only [Vec.Le, smulV, u0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem u1_le (hb : BoxH c1 c2) : (u1 c1 c2).Le (smulV bH (u0 c1 c2)) := by
  simp only [Vec.Le, smulV, u1, u0, bH]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> boxh_arith hb

theorem c1_le (hb : BoxH c1 c2) : c1 ≤ bH := by
  simp only [bH]
  boxh_arith hb

theorem two_c2_le (hb : BoxH c1 c2) : 2 * c2 ≤ bH ^ 2 := by
  simp only [bH]
  boxh_arith hb

theorem two_c2_nonneg (hb : BoxH c1 c2) : 0 ≤ 2 * c2 := by
  boxh_arith hb

theorem SeaH.of_u0 {m : ℝ} (hm : 1 ≤ m) : SeaH c1 c2 (u0 c1 c2) m :=
  ⟨zero_le_one, hm, Or.inl ⟨TailEq.refl _, hm⟩⟩

theorem SeaH.of_u1 (hb : BoxH c1 c2) {m : ℝ} (hm : bH ≤ m) : SeaH c1 c2 (u1 c1 c2) m :=
  ⟨(u1_nonneg hb).1, (c1_le hb).trans hm, Or.inr (Or.inl ⟨TailEq.refl _, hm⟩)⟩

theorem SeaH.of_flat {a : Vec} {m : ℝ} (h0 : 0 ≤ a.a0) (h0m : a.a0 ≤ m) (hf : flatV a) :
    SeaH c1 c2 a m :=
  ⟨h0, h0m, Or.inr (Or.inr hf)⟩

theorem SeaH.const {c m : ℝ} (hc : 0 ≤ c) (hcm : c ≤ m) : SeaH c1 c2 (constV c) m :=
  SeaH.of_flat hc hcm (flatV_constV c)

/-- **The derivative of the sea cut at the spin one is in that sea** with every multiplier
from `b` on. -/
theorem SeaH.of_dV_u0 (hb : BoxH c1 c2) {m : ℝ} (hm : bH ≤ m) :
    SeaH c1 c2 (dV (u0 c1 c2)) m := by
  refine ⟨?_, ?_, Or.inr (Or.inl ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hm⟩)⟩
  · change (0 : ℝ) ≤ c1 + 0 + 0
    boxh_arith hb
  · change c1 + 0 + 0 ≤ m
    have h := c1_le hb
    linarith
  · change 2 * (c2 + 0 + 0) = 2 * c2
    ring
  · change 3 * ((0 : ℝ) + 0) = 0
    ring
  · change 4 * ((0 : ℝ) + 0) = 0
    ring
  · change 5 * (0 : ℝ) = 0
    ring
  · change 6 * (0 : ℝ) = 0
    ring
  · rfl

theorem SeaH.mult_nonneg {a : Vec} {m : ℝ} (h : SeaH c1 c2 a m) : 0 ≤ m :=
  h.1.trans h.2.1

theorem SeaH.nonneg (hb : BoxH c1 c2) {a : Vec} {m : ℝ} (h : SeaH c1 c2 a m) :
    a.Nonneg := by
  rcases h with ⟨h0, -, ⟨ht, -⟩ | ⟨ht, -⟩ | hf⟩
  · exact nonneg_of_tailEq h0 ht (u0_nonneg hb)
  · exact nonneg_of_tailEq h0 ht (u1_nonneg hb)
  · exact nonneg_of_flatV h0 hf

theorem SeaH.le (hb : BoxH c1 c2) {a : Vec} {m : ℝ} (h : SeaH c1 c2 a m) :
    a.Le (smulV m (u0 c1 c2)) := by
  have hm0 := h.mult_nonneg
  have hw := u0_nonneg hb
  rcases h with ⟨-, h0m, ⟨ht, hm⟩ | ⟨ht, hm⟩ | hf⟩
  · exact le_smulV_of_tailEq (h0m.trans_eq (mul_one m).symm) ht
      ((u0_le c1 c2).of_le_smulV hw hm)
  · exact le_smulV_of_tailEq (h0m.trans_eq (mul_one m).symm) ht
      ((u1_le hb).of_le_smulV hw hm)
  · exact le_smulV_of_flatV (h0m.trans_eq (mul_one m).symm) hf hw hm0

theorem SeaH.nxt (hb : BoxH c1 c2) {a : Vec} {m : ℝ} (h : SeaH c1 c2 a m) :
    SeaH c1 c2 (nxV 0 a) (bH * m) := by
  have hb0 := bH_nonneg
  have hm0 := h.mult_nonneg
  rcases h with ⟨-, -, ⟨ht, hm⟩ | ⟨ht, hm⟩ | hf⟩
  · rw [nxV_congr_tail 0 ht, nxV_u0 hb]
    exact SeaH.of_u1 hb (le_mul_of_one_le_right hb0 hm)
  · rw [nxV_congr_tail 0 ht, nxV_u1 hb]
    have e : bH ^ 2 = bH * bH := by ring
    exact SeaH.const (two_c2_nonneg hb)
      ((two_c2_le hb).trans (e.trans_le (mul_le_mul_of_nonneg_left hm hb0)))
  · have e := nxV_a0_of_flatV 0 hf
    exact SeaH.of_flat e.ge (e.le.trans (mul_nonneg hb0 hm0)) (flatV_nxV_of_flatV 0 hf)

theorem SeaH.brn (hb : BoxH c1 c2) {a : Vec} {m : ℝ} (h : SeaH c1 c2 a m) :
    SeaH c1 c2 (bkV 0 a) (0 * m) := by
  have hz : (0 : ℝ) ≤ 0 * m := (zero_mul m).ge
  rcases h with ⟨-, -, ⟨ht, -⟩ | ⟨ht, -⟩ | hf⟩
  · rw [bkV_congr_tail 0 ht, bkV_u0 hb]
    exact SeaH.const (le_refl 0) hz
  · rw [bkV_congr_tail 0 ht, bkV_u1 c1 c2]
    exact SeaH.const (le_refl 0) hz
  · rw [bkV_of_flatV 0 hf]
    exact SeaH.const (le_refl 0) hz

theorem SeaH.brn_flat (hb : BoxH c1 c2) {a : Vec} {m : ℝ} (h : SeaH c1 c2 a m) :
    flatV (bkV 0 a) := by
  rcases h with ⟨-, -, ⟨ht, -⟩ | ⟨ht, -⟩ | hf⟩
  · rw [bkV_congr_tail 0 ht, bkV_u0 hb]
    exact flatV_constV _
  · rw [bkV_congr_tail 0 ht, bkV_u1 c1 c2]
    exact flatV_constV _
  · exact flatV_bkV_of_flatV 0 hf

end SeaCutAtTheSpinOne

/-! ## Section 6. The two seas as polynomials of vectors -/

/-- The vector of the weight cut at the spin three at a coupling. -/
def w0 (β : ℝ) : Vec := v0 (cJ β 1) (cJ β 2) (cJ β 3) (cJ β 4) (cJ β 5) (cJ β 6)

/-- The vector of the sea cut at the spin one at a coupling. -/
def h0 (β : ℝ) : Vec := u0 (cJ β 1) (cJ β 2)

/-- The vector of the part of the spins three halves to three at a coupling. -/
def r0 (β : ℝ) : Vec := ⟨0, 0, 0, cJ β 3, cJ β 4, cJ β 5, cJ β 6⟩

theorem rP_expand (β : ℝ) :
    rP β = C (cJ β 2) * sP 2 + C (cJ β 3) * sP 3 + C (cJ β 4) * sP 4 + C (cJ β 5) * sP 5 +
      C (cJ β 6) * sP 6 := by
  unfold rP
  have h : Finset.Icc (2 : ℕ) 6 = {2, 3, 4, 5, 6} := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem r3P_expand (β : ℝ) :
    r3P β = C (cJ β 3) * sP 3 + C (cJ β 4) * sP 4 + C (cJ β 5) * sP 5 + C (cJ β 6) * sP 6 := by
  unfold r3P
  have h : Finset.Icc (3 : ℕ) 6 = {3, 4, 5, 6} := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **The weight cut at the spin three is the polynomial of its vector.** -/
theorem wP_eq_polyV (β : ℝ) : wP β = polyV (w0 β) := by
  unfold wP hP
  rw [rP_expand, ← cJ_one]
  simp only [polyV, w0, v0, map_one]
  ring

/-- **The sea cut at the spin one is the polynomial of its vector.** -/
theorem h2P_eq_polyV (β : ℝ) : h2P β = polyV (h0 β) := by
  unfold h2P hP s2P
  rw [← cJ_one]
  simp only [polyV, h0, u0, map_one, map_zero, zero_mul, add_zero]

/-- **The part of the spins three halves to three is the polynomial of its vector.** -/
theorem r3P_eq_polyV (β : ℝ) : r3P β = polyV (r0 β) := by
  rw [r3P_expand]
  simp only [polyV, r0, map_zero, zero_mul, zero_add]

/-- A member of the sea of the weight with the multiplier `m` is under `m` times the weight
cut at the spin three in the order of the cone. -/
theorem snn_smul_wP_sub {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {a : Vec} {m : ℝ}
    (h : SeaW (cJ β 1) (cJ β 2) (cJ β 3) (cJ β 4) (cJ β 5) (cJ β 6) a m) :
    SNN (C m * wP β - polyV a) := by
  rw [wP_eq_polyV]
  exact snn_smul_polyV_sub (h.le (boxW_cJ hβ1 hβ2))

/-- A member of the sea cut at the spin one with the multiplier `m` is under `m` times that
sea in the order of the cone. -/
theorem snn_smul_h2P_sub {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {a : Vec} {m : ℝ} (h : SeaH (cJ β 1) (cJ β 2) a m) : SNN (C m * h2P β - polyV a) := by
  rw [h2P_eq_polyV]
  exact snn_smul_polyV_sub (h.le (boxH_cJ hβ1 hβ2))

end

end Aperanton.ChainOfTheWeightOnTheWindow4D
