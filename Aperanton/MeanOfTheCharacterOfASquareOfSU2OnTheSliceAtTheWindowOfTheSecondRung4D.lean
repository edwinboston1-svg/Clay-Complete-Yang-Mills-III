/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfTheCharacterOfASquareOfSU2OnTheSliceGivenTheLinksOffIt4D
import Aperanton.RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D
import Aperanton.LayerOfSU2CutAtTheSpinThreeSplitByTheFirstTwoLinksInARank4D

/-!
# The mean of the character of a square of SU(2) on the slice, the links off it given, on the
# window of the second rung

Namespace `Aperanton.SquareMeanOfSU2AtTheSecondWindow4D`.

## The statement it supplies
For SU(2) at Wilson's weight with `0.48890 ≤ β ≤ 0.48892` on a slice of even sides at least
three, for every square `p` and every field: the mean of the character `χ` of the holonomy of
`p` over the four links of `p`, the links off `p` given, lies in `[0.2716, 0.6353]`, and the
mean of `χ²` lies in `[1.0062, 1.2011]`. With it, for a continuous `Φ` free of the links
of `p`, the integral of `(χ_p − 0.45345) Φ` against the weight of the slice is at most
`0.18185` times the integral of `|Φ|`; and for `Φ ≥ 0` the integrals of `χ_p Φ` and of
`χ_p² Φ` lie between the same numbers times the integral of `Φ`.

## What it proves
* `level_le_at`: a ceiling of the level of a spin on `0 ≤ κ ≤ κ'` from the Taylor polynomials
  at `κ'`, with the division by the total of the tilt (the level of a spin does not fall when
  the tilt rises).
* `ballot_tab_high`: the rows ten to thirteen of the ballot triangle in the columns three to
  nine.
* `level_second_le`: the levels of the spins one half to nine halves on `0 ≤ κ ≤ 1.46676`.
* `shiftPoly_upper_second`, `shiftPoly_lower_second`: the coefficients on the window.
* `square_core_second`: the two ratios from the coefficients.
* `su2_square_mean_bounds_second`: the mean of `χ` and of `χ²` of a square, the links off it
  given.
* `su2_integral_square_sub_le_second`: the square against a function free of its links.
* `su2_integral_square_moments_le_second`: the first two moments of a square against a
  non-negative function free of its links.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the sides of the slice are even and at least three.

## The field it works towards
The hypothesis `hν` of `su2_second_rung_from_tenth_of_three_quarters` and the hypothesis `h` of
`su2_second_rung_from_tenth_of_centred`: both are sums of squares of covariances under the
weight of the slice at the couplings of this window, and these are the means and the second
moments of a square under that weight, the links off the square given.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SquareMeanOfSU2AtTheSecondWindow4D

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
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D (spinLevel_mono)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The levels of the spins on the tilts up to three times the coupling -/

section Levels

/-- **A ceiling of the level of a spin from the Taylor polynomials at the right end.** On
`0 ≤ κ ≤ κ'` the level of the spin `m / 2` is at most `ρ` as soon as the Taylor polynomial of
its numerator at `κ'` with the remainder is at most `(m + 1) ρ` times the Taylor polynomial of
the total of the tilt at `κ'` less the remainder. -/
theorem level_le_at (m : ℕ) {K : ℕ} {κ κ' ρ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ κ')
    (hK : 2 * κ' ≤ ((K : ℝ) + 1) / 2) (hρ : 0 ≤ ρ)
    (hnum : tiltPoly K m κ' + 2 * (2 * κ') ^ K / (K.factorial : ℝ) ≤
      ((m : ℝ) + 1) * ρ * (tiltPoly K 0 κ' - 2 * (2 * κ') ^ K / (K.factorial : ℝ))) :
    |spinLevel m κ| ≤ ρ := by
  have hκ'0 : 0 ≤ κ' := hκ0.trans hκ
  rw [abs_of_nonneg (spinLevel_nonneg m hκ0)]
  refine (spinLevel_mono m hκ0 hκ).trans ?_
  have habs : 2 * |κ'| ≤ ((K : ℝ) + 1) / 2 := by rwa [abs_of_nonneg hκ'0]
  have hB := abs_le.mp (abs_tiltB_sub_le m habs)
  have hZ := abs_le.mp (abs_tiltB_sub_le 0 habs)
  rw [abs_of_nonneg hκ'0] at hB hZ
  rw [tiltB_zero] at hZ
  have hZpos : 0 < tiltZ χ κ' := tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) κ'
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [spinLevel_eq, div_le_iff₀ (mul_pos hm hZpos)]
  have h1 : tiltB m κ' ≤ tiltPoly K m κ' + 2 * (2 * κ') ^ K / (K.factorial : ℝ) := by
    linarith [hB.2]
  have h2 : tiltPoly K 0 κ' - 2 * (2 * κ') ^ K / (K.factorial : ℝ) ≤ tiltZ χ κ' := by
    linarith [hZ.1]
  calc tiltB m κ' ≤ tiltPoly K m κ' + 2 * (2 * κ') ^ K / (K.factorial : ℝ) := h1
    _ ≤ ((m : ℝ) + 1) * ρ * (tiltPoly K 0 κ' - 2 * (2 * κ') ^ K / (K.factorial : ℝ)) := hnum
    _ ≤ ((m : ℝ) + 1) * ρ * tiltZ χ κ' :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hm.le hρ)
    _ = ρ * (((m : ℝ) + 1) * tiltZ χ κ') := by ring

set_option maxRecDepth 100000 in
/-- The rows ten to thirteen of the ballot triangle in the columns three to nine. -/
theorem ballot_tab_high :
    ballot 10 3 = 0 ∧ ballot 10 4 = 75 ∧ ballot 10 5 = 0 ∧ ballot 10 6 = 35 ∧
    ballot 10 7 = 0 ∧ ballot 10 8 = 9 ∧ ballot 10 9 = 0 ∧ ballot 11 3 = 165 ∧
    ballot 11 4 = 0 ∧ ballot 11 5 = 110 ∧ ballot 11 6 = 0 ∧ ballot 11 7 = 44 ∧
    ballot 11 8 = 0 ∧ ballot 11 9 = 10 ∧ ballot 12 3 = 0 ∧ ballot 12 4 = 275 ∧
    ballot 12 5 = 0 ∧ ballot 12 6 = 154 ∧ ballot 12 7 = 0 ∧ ballot 12 8 = 54 ∧
    ballot 12 9 = 0 ∧ ballot 13 3 = 572 ∧ ballot 13 4 = 0 ∧ ballot 13 5 = 429 ∧
    ballot 13 6 = 0 ∧ ballot 13 7 = 208 ∧ ballot 13 8 = 0 ∧ ballot 13 9 = 65 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option maxHeartbeats 1600000 in
-- nine sums of fourteen terms in exact rationals
/-- **The levels of the spins one half to nine halves on `0 ≤ κ ≤ 1.46676`**, three times the
right end of the window. -/
theorem level_second_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 146676 / 100000) :
    |spinLevel 1 κ| ≤ 56058 / 100000 ∧
    |spinLevel 2 κ| ≤ 23570 / 100000 ∧
    |spinLevel 3 κ| ≤ 78524 / 1000000 ∧
    |spinLevel 4 κ| ≤ 21566 / 1000000 ∧
    |spinLevel 5 κ| ≤ 5028 / 1000000 ∧
    |spinLevel 6 κ| ≤ 1019 / 1000000 ∧
    |spinLevel 7 κ| ≤ 185 / 1000000 ∧
    |spinLevel 8 κ| ≤ 33 / 1000000 ∧
    |spinLevel 9 κ| ≤ 8 / 1000000 := by
  have hK : 2 * (146676 / 100000 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact level_le_at 1 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])
  · exact level_le_at 2 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])
  · exact level_le_at 3 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])
  · exact level_le_at 4 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])
  · exact level_le_at 5 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])
  · exact level_le_at 6 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])
  · exact level_le_at 7 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])
  · exact level_le_at 8 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])
  · exact level_le_at 9 (K := 14) h0 h hK (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, ballot_tab_high, Nat.factorial])

end Levels

/-! ## Section 2. The coefficients on the window -/

section Window

theorem shiftPoly_upper_second {β : ℝ} (h0 : 0 ≤ β) (h : β ≤ 48892 / 100000) :
    shiftPoly 8 0 0 β ≤ 11243780262 / 10000000000 ∧
    shiftPoly 8 0 1 β ≤ 5290602137 / 10000000000 ∧
    shiftPoly 8 0 2 β ≤ 1268348044 / 10000000000 ∧
    shiftPoly 8 0 3 β ≤ 204286022 / 10000000000 ∧
    shiftPoly 8 0 4 β ≤ 24757495 / 10000000000 ∧
    shiftPoly 8 0 5 β ≤ 2407637 / 10000000000 ∧
    shiftPoly 8 0 6 β ≤ 189712 / 10000000000 ∧
    shiftPoly 8 0 7 β ≤ 13251 / 10000000000 ∧
    shiftPoly 8 0 8 β ≤ 0 / 10000000000 ∧
    shiftPoly 8 0 9 β ≤ 0 / 10000000000 ∧
    shiftPoly 8 1 0 β ≤ 5290602137 / 10000000000 ∧
    shiftPoly 8 1 1 β ≤ 12512128305 / 10000000000 ∧
    shiftPoly 8 1 2 β ≤ 5494888159 / 10000000000 ∧
    shiftPoly 8 1 3 β ≤ 1293105538 / 10000000000 ∧
    shiftPoly 8 1 4 β ≤ 206693658 / 10000000000 ∧
    shiftPoly 8 1 5 β ≤ 24947206 / 10000000000 ∧
    shiftPoly 8 1 6 β ≤ 2420887 / 10000000000 ∧
    shiftPoly 8 1 7 β ≤ 189712 / 10000000000 ∧
    shiftPoly 8 1 8 β ≤ 13251 / 10000000000 ∧
    shiftPoly 8 1 9 β ≤ 0 / 10000000000 ∧
    shiftPoly 8 2 0 β ≤ 12512128305 / 10000000000 ∧
    shiftPoly 8 2 1 β ≤ 10785490296 / 10000000000 ∧
    shiftPoly 8 2 2 β ≤ 13805233842 / 10000000000 ∧
    shiftPoly 8 2 3 β ≤ 5701581817 / 10000000000 ∧
    shiftPoly 8 2 4 β ≤ 1318052744 / 10000000000 ∧
    shiftPoly 8 2 5 β ≤ 209114545 / 10000000000 ∧
    shiftPoly 8 2 6 β ≤ 25136918 / 10000000000 ∧
    shiftPoly 8 2 7 β ≤ 2434138 / 10000000000 ∧
    shiftPoly 8 2 8 β ≤ 189712 / 10000000000 ∧
    shiftPoly 8 2 9 β ≤ 13251 / 10000000000 := by
  refine ⟨
    (shiftPoly_mono 8 0 0 h0 h).trans ?_,
    (shiftPoly_mono 8 0 1 h0 h).trans ?_,
    (shiftPoly_mono 8 0 2 h0 h).trans ?_,
    (shiftPoly_mono 8 0 3 h0 h).trans ?_,
    (shiftPoly_mono 8 0 4 h0 h).trans ?_,
    (shiftPoly_mono 8 0 5 h0 h).trans ?_,
    (shiftPoly_mono 8 0 6 h0 h).trans ?_,
    (shiftPoly_mono 8 0 7 h0 h).trans ?_,
    (shiftPoly_mono 8 0 8 h0 h).trans ?_,
    (shiftPoly_mono 8 0 9 h0 h).trans ?_,
    (shiftPoly_mono 8 1 0 h0 h).trans ?_,
    (shiftPoly_mono 8 1 1 h0 h).trans ?_,
    (shiftPoly_mono 8 1 2 h0 h).trans ?_,
    (shiftPoly_mono 8 1 3 h0 h).trans ?_,
    (shiftPoly_mono 8 1 4 h0 h).trans ?_,
    (shiftPoly_mono 8 1 5 h0 h).trans ?_,
    (shiftPoly_mono 8 1 6 h0 h).trans ?_,
    (shiftPoly_mono 8 1 7 h0 h).trans ?_,
    (shiftPoly_mono 8 1 8 h0 h).trans ?_,
    (shiftPoly_mono 8 1 9 h0 h).trans ?_,
    (shiftPoly_mono 8 2 0 h0 h).trans ?_,
    (shiftPoly_mono 8 2 1 h0 h).trans ?_,
    (shiftPoly_mono 8 2 2 h0 h).trans ?_,
    (shiftPoly_mono 8 2 3 h0 h).trans ?_,
    (shiftPoly_mono 8 2 4 h0 h).trans ?_,
    (shiftPoly_mono 8 2 5 h0 h).trans ?_,
    (shiftPoly_mono 8 2 6 h0 h).trans ?_,
    (shiftPoly_mono 8 2 7 h0 h).trans ?_,
    (shiftPoly_mono 8 2 8 h0 h).trans ?_,
    (shiftPoly_mono 8 2 9 h0 h).trans ?_⟩ <;>
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]

theorem shiftPoly_lower_second {β : ℝ} (h : 48890 / 100000 ≤ β) :
    11243674455 / 10000000000 ≤ shiftPoly 8 0 0 β ∧
    5290351896 / 10000000000 ≤ shiftPoly 8 0 1 β ∧
    1268238155 / 10000000000 ≤ shiftPoly 8 0 2 β ∧
    5290351896 / 10000000000 ≤ shiftPoly 8 1 0 β ∧
    12511912610 / 10000000000 ≤ shiftPoly 8 1 1 β ∧
    5494612057 / 10000000000 ≤ shiftPoly 8 1 2 β ∧
    12511912610 / 10000000000 ≤ shiftPoly 8 2 0 β ∧
    10784963953 / 10000000000 ≤ shiftPoly 8 2 1 β ∧
    13804904132 / 10000000000 ≤ shiftPoly 8 2 2 β := by
  have h0 : (0 : ℝ) ≤ 48890 / 100000 := by norm_num
  refine ⟨
    le_trans ?_ (shiftPoly_mono 8 0 0 h0 h),
    le_trans ?_ (shiftPoly_mono 8 0 1 h0 h),
    le_trans ?_ (shiftPoly_mono 8 0 2 h0 h),
    le_trans ?_ (shiftPoly_mono 8 1 0 h0 h),
    le_trans ?_ (shiftPoly_mono 8 1 1 h0 h),
    le_trans ?_ (shiftPoly_mono 8 1 2 h0 h),
    le_trans ?_ (shiftPoly_mono 8 2 0 h0 h),
    le_trans ?_ (shiftPoly_mono 8 2 1 h0 h),
    le_trans ?_ (shiftPoly_mono 8 2 2 h0 h)⟩ <;>
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]

end Window

/-! ## Section 3. The two ratios -/

section Core

set_option maxHeartbeats 1600000 in
-- five linear inequalities, each over some sixty hypotheses
/-- **The two ratios on the window of the second rung.** With `t 0 = 1`, the sizes of `t 1`,
…, `t 9` under the fourth powers of the levels and the remainders under the Taylor remainder:
the denominator is positive, the ratio of the first moment lies in `[0.2716, 0.6353]` and the
ratio of the second in `[1.0062, 1.2011]`. -/
theorem square_core_second {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht1 : |t 1| ≤ 197506045055 / 1000000000000)
    (ht2 : |t 2| ≤ 9258904078 / 1000000000000)
    (ht3 : |t 3| ≤ 152079141 / 1000000000000)
    (ht4 : |t 4| ≤ 1081555 / 1000000000000)
    (ht5 : |t 5| ≤ 3835 / 1000000000000)
    (ht6 : |t 6| ≤ 8 / 1000000000000)
    (ht7 : |t 7| ≤ 1 / 1000000000000)
    (ht8 : |t 8| ≤ 1 / 1000000000000)
    (ht9 : |t 9| ≤ 1 / 1000000000000)
    {e0 e1 e2 : ℝ} (he0 : |e0| ≤ 414622 / 10000000000) (he1 : |e1| ≤ 2 * (414622 / 10000000000))
    (he2 : |e2| ≤ 4 * (414622 / 10000000000)) :
    0 < ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0 ∧
    2716 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ≤
      6353 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ∧
    10062 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ≤
      12011 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) := by
  have h0 : (0 : ℝ) ≤ β := by linarith
  obtain ⟨u00, u01, u02, u03, u04, u05, u06, u07, u08, u09, u10, u11, u12, u13, u14, u15, u16,
    u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28,
    u29⟩ := shiftPoly_upper_second h0 hβ2
  obtain ⟨l00, l01, l02, l10, l11, l12, l20, l21, l22⟩ := shiftPoly_lower_second hβ1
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
  have a_mu_1 : (shiftPoly 8 1 1 β - 6353 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      9151167746 / 10000000000 * (197506045055 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u11, l11, u01, l01],
        by linarith only [u11, l11, u01, l01]⟩) ht1
  have a_ml_1 : (2716 / 10000 * shiftPoly 8 0 1 β - shiftPoly 8 1 1 β) * t 1 ≤
      11075268731 / 10000000000 * (197506045055 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u11, l11, u01, l01],
        by linarith only [u11, l11, u01, l01]⟩) ht1
  have a_su_1 : (shiftPoly 8 2 1 β - 12011 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      4431248634 / 10000000000 * (197506045055 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u01, l01],
        by linarith only [u21, l21, u01, l01]⟩) ht1
  have a_sl_1 : (10062 / 10000 * shiftPoly 8 0 1 β - shiftPoly 8 2 1 β) * t 1 ≤
      5462338219 / 10000000000 * (197506045055 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u01, l01],
        by linarith only [u21, l21, u01, l01]⟩) ht1
  have a_mu_2 : (shiftPoly 8 1 2 β - 6353 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      4689176460 / 10000000000 * (9258904078 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u12, l12, u02, l02],
        by linarith only [u12, l12, u02, l02]⟩) ht2
  have a_ml_2 : (2716 / 10000 * shiftPoly 8 0 2 β - shiftPoly 8 1 2 β) * t 2 ≤
      5150434677 / 10000000000 * (9258904078 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u12, l12, u02, l02],
        by linarith only [u12, l12, u02, l02]⟩) ht2
  have a_su_2 : (shiftPoly 8 2 2 β - 12011 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      12281952995 / 10000000000 * (9258904078 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u22, l22, u02, l02],
        by linarith only [u22, l22, u02, l02]⟩) ht2
  have a_sl_2 : (10062 / 10000 * shiftPoly 8 0 2 β - shiftPoly 8 2 2 β) * t 2 ≤
      12529132611 / 10000000000 * (9258904078 / 1000000000000) :=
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

/-! ## Section 4. The square on the window of the second rung -/

section Square

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The mean of a square on the window of the second rung.** For SU(2) at Wilson's weight with
`0.48890 ≤ β ≤ 0.48892` on a slice of even
sides at least three: for every square `p` and every field, the mean of the character of the
holonomy of `p` over the four links of `p`, the links off `p` given, lies in
`[0.2716, 0.6353]`, and the mean of its square lies in `[1.0062, 1.2011]`. -/
theorem su2_square_mean_bounds_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    (V : Link3D M → SU2Group) :
    2716 / 10000 ≤ condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ∧
      condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ≤ 6353 / 10000 ∧
      10062 / 10000 ≤ condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ∧
      condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ≤ 12011 / 10000 := by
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
  have hκ' : ∀ i, 0 ≤ κ i ∧ κ i ≤ 146676 / 100000 := fun i ↦
    ⟨(hκ i).1, by linarith [(hκ i).2]⟩
  have hprod : ∀ (m : ℕ) (ρ : ℝ), (∀ i, |spinLevel m (κ i)| ≤ ρ) →
      |t m| ≤ ((m : ℝ) + 1) * ρ ^ 4 := by
    intro m ρ h
    refine (htb m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∏ i : Fin 4, |spinLevel m (κ i)| ≤ ∏ _i : Fin 4, ρ :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ h i)
      _ = ρ ^ 4 := by simp
  have ht1 : |t 1| ≤ 197506045055 / 1000000000000 :=
    (hprod 1 (56058 / 100000) fun i ↦
      (level_second_le (hκ' i).1 (hκ' i).2).1).trans (by norm_num)
  have ht2 : |t 2| ≤ 9258904078 / 1000000000000 :=
    (hprod 2 (23570 / 100000) fun i ↦
      (level_second_le (hκ' i).1 (hκ' i).2).2.1).trans (by norm_num)
  have ht3 : |t 3| ≤ 152079141 / 1000000000000 :=
    (hprod 3 (78524 / 1000000) fun i ↦
      (level_second_le (hκ' i).1 (hκ' i).2).2.2.1).trans (by norm_num)
  have ht4 : |t 4| ≤ 1081555 / 1000000000000 :=
    (hprod 4 (21566 / 1000000) fun i ↦
      (level_second_le (hκ' i).1 (hκ' i).2).2.2.2.1).trans (by norm_num)
  have ht5 : |t 5| ≤ 3835 / 1000000000000 :=
    (hprod 5 (5028 / 1000000) fun i ↦
      (level_second_le (hκ' i).1 (hκ' i).2).2.2.2.2.1).trans (by norm_num)
  have ht6 : |t 6| ≤ 8 / 1000000000000 :=
    (hprod 6 (1019 / 1000000) fun i ↦
      (level_second_le (hκ' i).1 (hκ' i).2).2.2.2.2.2.1).trans (by norm_num)
  have ht7 : |t 7| ≤ 1 / 1000000000000 :=
    (hprod 7 (185 / 1000000) fun i ↦
      (level_second_le (hκ' i).1 (hκ' i).2).2.2.2.2.2.2.1).trans (by norm_num)
  have ht8 : |t 8| ≤ 1 / 1000000000000 :=
    (hprod 8 (33 / 1000000) fun i ↦
      (level_second_le (hκ' i).1 (hκ' i).2).2.2.2.2.2.2.2.1).trans (by norm_num)
  have ht9 : |t 9| ≤ 1 / 1000000000000 :=
    (hprod 9 (8 / 1000000) fun i ↦
      (level_second_le (hκ' i).1 (hκ' i).2).2.2.2.2.2.2.2.2).trans (by norm_num)
  have hε : 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ 414622 / 10000000000 := by
    have hp : (2 * β) ^ 8 ≤ (2 * (48892 / 100000)) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 8
    calc 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ)
        ≤ 2 * (2 * (48892 / 100000)) ^ 8 / ((8 : ℕ).factorial : ℝ) :=
          div_factorial_le (by linarith) 8
      _ ≤ 414622 / 10000000000 := by norm_num [Nat.factorial]
  have he0' : |e0| ≤ 414622 / 10000000000 := by
    refine he0.trans ?_
    rw [pow_zero, one_mul]
    exact hε
  have he1' : |e1| ≤ 2 * (414622 / 10000000000) := by
    refine he1.trans ?_
    rw [pow_one]
    linarith
  have he2' : |e2| ≤ 4 * (414622 / 10000000000) := by
    refine he2.trans ?_
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    linarith
  obtain ⟨c0, c1, c2, c3, c4⟩ :=
    square_core_second hβ1 hβ2 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 he0' he1' he2'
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
depend on the four links of `p`: the integral of `(χ_p − 0.45345) Φ` against the weight of the
slice is at most `0.18185` times the integral of `|Φ|`. -/
theorem su2_integral_square_sub_le_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    |∫ V, (χ (plaquetteHolonomy3D V p) - 45345 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      18185 / 100000 *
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
      ∫ V, (Y V - 45345 / 100000) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) =
        ∫ V, Y V * Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
          45345 / 100000 *
            ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    intro Y hY
    have i1 : Integrable (fun V : Link3D M → SU2Group ↦
        Y V * Φ V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
      ((hY.mul hΦc).mul hW).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun V : Link3D M → SU2Group ↦
        45345 / 100000 * (Φ V * spatW SU2Group (wilsonP χ β) V))
        (sliceHaar3D SU2Group M) :=
      (continuous_const.mul (hΦc.mul hW)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (Y V - 45345 / 100000) * Φ V * spatW SU2Group (wilsonP χ β) V =
      Y V * Φ V * spatW SU2Group (wilsonP χ β) V -
        45345 / 100000 * (Φ V * spatW SU2Group (wilsonP χ β) V)
    ring
  have e1 : ∫ V, (χ (plaquetteHolonomy3D V p) - 45345 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      ∫ V, (condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 45345 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    rw [ea _ hX, ea _ hC, htower]
  have hbound : ∀ V : Link3D M → SU2Group,
      |(condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 45345 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V| ≤
      18185 / 100000 * (|Φ V| * spatW SU2Group (wilsonP χ β) V) := by
    intro V
    obtain ⟨b1, b2, _, _⟩ := su2_square_mean_bounds_second hM hM3 hβ1 hβ2 p V
    have habs : |condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 45345 / 100000| ≤ 18185 / 100000 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_of_nonneg (hW0 V), mul_assoc]
    exact mul_le_mul_of_nonneg_right habs (mul_nonneg (abs_nonneg _) (hW0 V))
  have i3 : Integrable (fun V : Link3D M → SU2Group ↦
      |(condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 45345 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V|) (sliceHaar3D SU2Group M) :=
    ((((hC.sub continuous_const).mul hΦc).mul hW).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i4 : Integrable (fun V : Link3D M → SU2Group ↦
      18185 / 100000 * (|Φ V| * spatW SU2Group (wilsonP χ β) V))
      (sliceHaar3D SU2Group M) :=
    (continuous_const.mul (hΦc.abs.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [e1]
  calc |∫ V, (condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 45345 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)|
      ≤ ∫ V, |(condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 45345 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V| ∂(sliceHaar3D SU2Group M) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ V, 18185 / 100000 * (|Φ V| * spatW SU2Group (wilsonP χ β) V)
          ∂(sliceHaar3D SU2Group M) := integral_mono i3 i4 hbound
    _ = 18185 / 100000 *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
        integral_const_mul _ _
/-- **The first two moments of a square against a non-negative function free of its links.**
For a continuous `Φ ≥ 0` that does not depend on the four links of `p`, with `I` the integral of
`Φ` against the weight of the slice: the integral of `χ_p Φ` lies in `[0.2716 I, 0.6353 I]` and
the integral of `χ_p² Φ` in `[1.0062 I, 1.2011 I]`. -/
theorem su2_integral_square_moments_le_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    2716 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
        ∫ V, χ (plaquetteHolonomy3D V p) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      ∫ V, χ (plaquetteHolonomy3D V p) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        6353 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ∧
      10062 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
        ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        12011 / 10000 *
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
  have k1 := key _ hX1 (2716 / 10000) (6353 / 10000) fun V ↦
    ⟨(su2_square_mean_bounds_second hM hM3 hβ1 hβ2 p V).1,
      (su2_square_mean_bounds_second hM hM3 hβ1 hβ2 p V).2.1⟩
  have k2 := key _ hX2 (10062 / 10000) (12011 / 10000) fun V ↦
    ⟨(su2_square_mean_bounds_second hM hM3 hβ1 hβ2 p V).2.2.1,
      (su2_square_mean_bounds_second hM hM3 hβ1 hβ2 p V).2.2.2⟩
  exact ⟨k1.1, k1.2, k2.1, k2.2⟩

end Square

end

end Aperanton.SquareMeanOfSU2AtTheSecondWindow4D
