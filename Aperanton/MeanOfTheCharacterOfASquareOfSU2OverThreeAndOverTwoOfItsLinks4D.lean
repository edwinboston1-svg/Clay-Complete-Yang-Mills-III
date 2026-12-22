/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfAFunctionOfTheHolonomyOfASquareOverSomeOfItsLinksTheOthersGiven4D

/-!
# The mean of the character of a square of SU(2) over three and over two of its links

## What it binds
`someLinks`, `someE`, `condList_some_eq`, `su2_someE_pow_exp`, `abs_integral_sub_mul_free_le`,
`integral_mul_free_mem_Icc` of the set `1222lo`; `condList` of root 1997; `shiftPoly`,
`shiftPoly_upper`, `shiftPoly_lower`, `level_one_le`, `level_two_le`, `level_three_le`,
`level_four_le`, `level_high_le` of root 2005; `spatW` of `Aperanton.BondMoveDecimation4D`;
`wilsonP` of `Aperanton.LayerBlockSplit4D`.

## The statement it supplies
Lemma O of `hand_20261210b/d2_1221/PROOF.md` (section 5) in the form that conditions on the
links of a square that a trail of the other family uses. For SU(2) at Wilson's weight with
`0.32956 ≤ β ≤ 0.32957` on a slice of even sides at least three, for every square `p` and every
field: the mean of the character `χ` of the holonomy of `p` over three of its links, the fourth
link and the links off `p` given, lies in `[0.1631, 0.4687]` and the mean of `χ²` in
`[0.9929, 1.1070]`; over two of its links the two means lie in `[−0.0937, 0.6504]` and
`[0.8554, 1.2074]`. So for a continuous `Φ` that depends on at most one link of `p`, the integral
of `(χ_p − 0.32235) Φ` against the weight of the slice is at most `0.15925` times the integral
of `|Φ|`, and at most `0.41605` times it when `Φ` depends on at most two links of `p`; root 2005
has `0.06485` for a `Φ` free of the four links. The line works toward the hypothesis `h` of
`su2_first_rung_from_tenth_of_centred` (root 1976) and its form with the bar `1/50`
(root 1994): the pairs of families in which a trail of one runs through links of a square of the
other.

## What it proves
* `three_core`, `two_core`: the two ratios from the coefficients, the sizes of the means of the
  characters and the remainders.
* `su2_three_links_mean_bounds`, `su2_two_links_mean_bounds`: the ranges of the two means.
* `su2_integral_three_links_sub_le`, `su2_integral_two_links_sub_le`,
  `su2_integral_three_links_moments_le`, `su2_integral_two_links_moments_le`: a square against a
  function free of three, or of two, of its links.
* `othersOf`, `othersOfTwo`, `othersOf_spec`, `othersOfTwo_spec`, `mem_othersOf`,
  `mem_othersOfTwo`: the places of a square other than one, or two, given places.
* `su2_integral_square_sub_le_of_free_off_one`, `su2_integral_square_sub_le_of_free_off_two`:
  the same for a function that depends on at most one, or at most two, links of the square.

## From which hypotheses
`32956/100000 ≤ β ≤ 32957/100000`; the sides of the slice are even and at least three; the
places of a list are different.

## The domain of the theorems
SU(2) at Wilson's weight on the window of the first rung.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.ThreeAndTwoLinksOfASquare4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.SomeLinksOfASquare4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The two ratios -/

section Core

set_option maxHeartbeats 1600000 in
-- five linear inequalities, each over some forty hypotheses
/-- **The two ratios for three links.** With `t 0 = 1`, the sizes of `t 1`, …, `t 9` under the
third powers of the levels and the remainders under the Taylor remainder: the denominator is
positive, the ratio of the first moment lies in `[0.1631, 0.4687]` and the ratio of the second in
`[0.9929, 1.1070]`. -/
theorem three_core {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {t : ℕ → ℝ}
    (ht0 : t 0 = 1)
    (ht1 : |t 1| ≤ 197991931 / 1250000000) (ht2 : |t 2| ≤ 1698454377 / 250000000000)
    (ht3 : |t 3| ≤ 1 / 2000) (ht4 : |t 4| ≤ 1 / 200000) (ht5 : |t 5| ≤ 2187 / 500000)
    (ht6 : |t 6| ≤ 5103 / 1000000) (ht7 : |t 7| ≤ 729 / 125000) (ht8 : |t 8| ≤ 6561 / 1000000)
    (ht9 : |t 9| ≤ 729 / 100000)
    {e0 e1 e2 : ℝ} (he0 : |e0| ≤ 8837 / 5000000000) (he1 : |e1| ≤ 2 * (8837 / 5000000000))
    (he2 : |e2| ≤ 4 * (8837 / 5000000000)) :
    0 < ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0 ∧
    1631 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ≤
      4687 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ∧
    9929 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ≤
      11070 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) := by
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
  have a_mu_1 : (shiftPoly 8 1 1 β - 4687 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      950965747 / 1000000000 * (197991931 / 1250000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u11, l11, u01, l01],
        by linarith only [u11, l11, u01, l01]⟩) ht1
  have a_mu_2 : (shiftPoly 8 1 2 β - 4687 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      3216109909 / 10000000000 * (1698454377 / 250000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u12, l12, u02, l02],
        by linarith only [u12, l12, u02, l02]⟩) ht2
  have a_ml_1 : (1631 / 10000 * shiftPoly 8 0 1 β - shiftPoly 8 1 1 β) * t 1 ≤
      2638438253 / 2500000000 * (197991931 / 1250000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u11, l11, u01, l01],
        by linarith only [u11, l11, u01, l01]⟩) ht1
  have a_ml_2 : (1631 / 10000 * shiftPoly 8 0 2 β - shiftPoly 8 1 2 β) * t 2 ≤
      42332759 / 125000000 * (1698454377 / 250000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u12, l12, u02, l02],
        by linarith only [u12, l12, u02, l02]⟩) ht2
  have a_su_1 : (shiftPoly 8 2 1 β - 11070 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      1556082031 / 5000000000 * (197991931 / 1250000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u01, l01],
        by linarith only [u21, l21, u01, l01]⟩) ht1
  have a_su_2 : (shiftPoly 8 2 2 β - 11070 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      1105632947 / 1000000000 * (1698454377 / 250000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u22, l22, u02, l02],
        by linarith only [u22, l22, u02, l02]⟩) ht2
  have a_sl_1 : (9929 / 10000 * shiftPoly 8 0 1 β - shiftPoly 8 2 1 β) * t 1 ≤
      3501991619 / 10000000000 * (197991931 / 1250000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u01, l01],
        by linarith only [u21, l21, u01, l01]⟩) ht1
  have a_sl_2 : (9929 / 10000 * shiftPoly 8 0 2 β - shiftPoly 8 2 2 β) * t 2 ≤
      5559996023 / 5000000000 * (1698454377 / 250000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u22, l22, u02, l02],
        by linarith only [u22, l22, u02, l02]⟩) ht2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [
      l00, he0a, q01.1, q02.1, q03.1, q04.1, q05.1, q06.1, q07.1, q08.1, q09.1]
  · linarith only [
      u00, l00, u10, l10, a_ml_1, a_ml_2, he0a, he0b, he1a, he1b, q03.1, q04.1, q05.1, q06.1,
      q07.1, q08.1, q09.1, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2, q09.2, q13.1, q14.1, q15.1,
      q16.1, q17.1, q18.1, q19.1, q13.2, q14.2, q15.2, q16.2, q17.2, q18.2, q19.2]
  · linarith only [
      u00, l00, u10, l10, a_mu_1, a_mu_2, he0a, he0b, he1a, he1b, q03.1, q04.1, q05.1, q06.1,
      q07.1, q08.1, q09.1, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2, q09.2, q13.1, q14.1, q15.1,
      q16.1, q17.1, q18.1, q19.1, q13.2, q14.2, q15.2, q16.2, q17.2, q18.2, q19.2]
  · linarith only [
      u00, l00, u20, l20, a_sl_1, a_sl_2, he0a, he0b, he2a, he2b, q03.1, q04.1, q05.1, q06.1,
      q07.1, q08.1, q09.1, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2, q09.2, q23.1, q24.1, q25.1,
      q26.1, q27.1, q28.1, q29.1, q23.2, q24.2, q25.2, q26.2, q27.2, q28.2, q29.2]
  · linarith only [
      u00, l00, u20, l20, a_su_1, a_su_2, he0a, he0b, he2a, he2b, q03.1, q04.1, q05.1, q06.1,
      q07.1, q08.1, q09.1, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2, q09.2, q23.1, q24.1, q25.1,
      q26.1, q27.1, q28.1, q29.1, q23.2, q24.2, q25.2, q26.2, q27.2, q28.2, q29.2]

set_option maxHeartbeats 1600000 in
-- five linear inequalities, each over some forty hypotheses
/-- **The two ratios for two links.** With `t 0 = 1`, the sizes of `t 1`, …, `t 9` under the
second powers of the levels and the remainders under the Taylor remainder: the denominator is
positive, the ratio of the first moment lies in `[−0.0937, 0.6504]` and the ratio of the second in
`[0.8554, 1.2074]`. -/
theorem two_core {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {t : ℕ → ℝ}
    (ht0 : t 0 = 1)
    (ht1 : |t 1| ≤ 3601928 / 9765625) (ht2 : |t 2| ≤ 32334267 / 625000000)
    (ht3 : |t 3| ≤ 1 / 100) (ht4 : |t 4| ≤ 1 / 2000) (ht5 : |t 5| ≤ 243 / 5000)
    (ht6 : |t 6| ≤ 567 / 10000) (ht7 : |t 7| ≤ 81 / 1250) (ht8 : |t 8| ≤ 729 / 10000)
    (ht9 : |t 9| ≤ 81 / 1000)
    {e0 e1 e2 : ℝ} (he0 : |e0| ≤ 8837 / 5000000000) (he1 : |e1| ≤ 2 * (8837 / 5000000000))
    (he2 : |e2| ≤ 4 * (8837 / 5000000000)) :
    0 < ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0 ∧
    -937 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ≤
      6504 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ∧
    8554 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ≤
      12074 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) := by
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
  have a_mu_1 : (shiftPoly 8 1 1 β - 6504 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      1777774321 / 2000000000 * (3601928 / 9765625) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u11, l11, u01, l01],
        by linarith only [u11, l11, u01, l01]⟩) ht1
  have a_mu_2 : (shiftPoly 8 1 2 β - 6504 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      3114729627 / 10000000000 * (32334267 / 625000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u12, l12, u02, l02],
        by linarith only [u12, l12, u02, l02]⟩) ht2
  have a_ml_1 : (-937 / 10000 * shiftPoly 8 0 1 β - shiftPoly 8 1 1 β) * t 1 ≤
      11431131667 / 10000000000 * (3601928 / 9765625) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u11, l11, u01, l01],
        by linarith only [u11, l11, u01, l01]⟩) ht1
  have a_ml_2 : (-937 / 10000 * shiftPoly 8 0 2 β - shiftPoly 8 1 2 β) * t 2 ≤
      3529906623 / 10000000000 * (32334267 / 625000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u12, l12, u02, l02],
        by linarith only [u12, l12, u02, l02]⟩) ht2
  have a_su_1 : (shiftPoly 8 2 1 β - 12074 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      346142893 / 1250000000 * (3601928 / 9765625) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u01, l01],
        by linarith only [u21, l21, u01, l01]⟩) ht1
  have a_su_2 : (shiftPoly 8 2 2 β - 12074 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      5500155433 / 5000000000 * (32334267 / 625000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u22, l22, u02, l02],
        by linarith only [u22, l22, u02, l02]⟩) ht2
  have a_sl_1 : (8554 / 10000 * shiftPoly 8 0 1 β - shiftPoly 8 2 1 β) * t 1 ≤
      1985883141 / 5000000000 * (3601928 / 9765625) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u01, l01],
        by linarith only [u21, l21, u01, l01]⟩) ht1
  have a_sl_2 : (8554 / 10000 * shiftPoly 8 0 2 β - shiftPoly 8 2 2 β) * t 2 ≤
      349897211 / 312500000 * (32334267 / 625000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u22, l22, u02, l02],
        by linarith only [u22, l22, u02, l02]⟩) ht2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [
      l00, he0a, q01.1, q02.1, q03.1, q04.1, q05.1, q06.1, q07.1, q08.1, q09.1]
  · linarith only [
      u00, l00, u10, l10, a_ml_1, a_ml_2, he0a, he0b, he1a, he1b, q03.1, q04.1, q05.1, q06.1,
      q07.1, q08.1, q09.1, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2, q09.2, q13.1, q14.1, q15.1,
      q16.1, q17.1, q18.1, q19.1, q13.2, q14.2, q15.2, q16.2, q17.2, q18.2, q19.2]
  · linarith only [
      u00, l00, u10, l10, a_mu_1, a_mu_2, he0a, he0b, he1a, he1b, q03.1, q04.1, q05.1, q06.1,
      q07.1, q08.1, q09.1, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2, q09.2, q13.1, q14.1, q15.1,
      q16.1, q17.1, q18.1, q19.1, q13.2, q14.2, q15.2, q16.2, q17.2, q18.2, q19.2]
  · linarith only [
      u00, l00, u20, l20, a_sl_1, a_sl_2, he0a, he0b, he2a, he2b, q03.1, q04.1, q05.1, q06.1,
      q07.1, q08.1, q09.1, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2, q09.2, q23.1, q24.1, q25.1,
      q26.1, q27.1, q28.1, q29.1, q23.2, q24.2, q25.2, q26.2, q27.2, q28.2, q29.2]
  · linarith only [
      u00, l00, u20, l20, a_su_1, a_su_2, he0a, he0b, he2a, he2b, q03.1, q04.1, q05.1, q06.1,
      q07.1, q08.1, q09.1, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2, q09.2, q23.1, q24.1, q25.1,
      q26.1, q27.1, q28.1, q29.1, q23.2, q24.2, q25.2, q26.2, q27.2, q28.2, q29.2]

end Core

/-! ## Section 2. The ranges of the means -/

section Bounds

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The mean of the character of a square over three of its links.** For SU(2) at Wilson's weight
with `0.32956 ≤ β ≤ 0.32957` on a slice of even sides at least three: for every square `p`, every
list `is` of three different places and every field, the mean of the character of the holonomy of
`p` over the links at those places, all other links given, lies in `[0.1631, 0.4687]`, and
the mean of its square lies in `[0.9929, 1.1070]`. -/
theorem su2_three_links_mean_bounds (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    (V : Link3D M → SU2Group) {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3) :
    1631 / 10000 ≤ condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ∧
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ≤ 4687 / 10000 ∧
      9929 / 10000 ≤ condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ∧
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ≤ 11070 / 10000 := by
  have hβ : (0 : ℝ) ≤ β := by linarith
  have hK : 2 * β ≤ (((8 : ℕ) : ℝ) + 1) / 2 := by
    norm_num
    linarith
  obtain ⟨t, Z, hZ, ht0, htb, hrep⟩ := su2_someE_pow_exp hM hM3 hβ p V hnd (K := 8) hK
  obtain ⟨e0, he0, h0⟩ := hrep 0
  obtain ⟨e1, he1, h1⟩ := hrep 1
  obtain ⟨e2, he2, h2⟩ := hrep 2
  have h0' := h0 10 (by norm_num)
  have h1' := h1 10 (by norm_num)
  have h2' := h2 10 (by norm_num)
  have hprod : ∀ (m : ℕ) (ρ : ℝ),
      (∀ κ : ℝ, 0 ≤ κ → κ ≤ 98871 / 100000 → |spinLevel m κ| ≤ ρ) →
      |t m| ≤ ((m : ℝ) + 1) * ρ ^ 3 := by
    intro m ρ h
    have h' := htb m ρ fun κ hκ0 hκ3 ↦ h κ hκ0 (by linarith)
    rw [hlen] at h'
    exact h'
  have ht1 : |t 1| ≤ 197991931 / 1250000000 :=
    (hprod 1 (42944 / 100000) fun κ hκ0 hκ1 ↦ by
      rw [abs_of_nonneg (spinLevel_one_nonneg hκ0)]
      exact level_one_le hκ0 hκ1).trans (by norm_num)
  have ht2 : |t 2| ≤ 1698454377 / 250000000000 :=
    (hprod 2 (13132 / 100000) fun κ hκ0 hκ1 ↦ level_two_le hκ0 hκ1).trans (by norm_num)
  have ht3 : |t 3| ≤ 1 / 2000 :=
    (hprod 3 (1 / 20) fun κ hκ0 hκ1 ↦ level_three_le hκ0 hκ1).trans (by norm_num)
  have ht4 : |t 4| ≤ 1 / 200000 :=
    (hprod 4 (1 / 100) fun κ hκ0 hκ1 ↦ level_four_le hκ0 hκ1).trans (by norm_num)
  have ht5 : |t 5| ≤ 2187 / 500000 :=
    (hprod 5 (9 / 100) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht6 : |t 6| ≤ 5103 / 1000000 :=
    (hprod 6 (9 / 100) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht7 : |t 7| ≤ 729 / 125000 :=
    (hprod 7 (9 / 100) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht8 : |t 8| ≤ 6561 / 1000000 :=
    (hprod 8 (9 / 100) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht9 : |t 9| ≤ 729 / 100000 :=
    (hprod 9 (9 / 100) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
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
    three_core hβ1 hβ2 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 he0' he1' he2'
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hm1 : condList SU2Group (wilsonP χ β) (someLinks p is)
      (fun V ↦ χ (plaquetteHolonomy3D V p)) V =
      someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 1 * Real.exp (β * χ g)) V /
        someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
    have h := condList_some_eq SU2Group hM3 hpos p is (χ) V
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
  have hm2 : condList SU2Group (wilsonP χ β) (someLinks p is)
      (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V =
      someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 2 * Real.exp (β * χ g)) V /
        someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
    have h := condList_some_eq SU2Group hM3 hpos p is (fun g ↦ χ g ^ 2) V
    have eb : (fun g : SU2Group ↦ χ g ^ 0 * Real.exp (β * χ g)) =
        fun g ↦ wilsonP χ β (spatPlane p.2) g := by
      funext g
      rw [pow_zero, one_mul]
    rw [eb]
    exact h
  rw [hm1, hm2, h0', h1', h2', mul_div_mul_left _ _ hZ.ne', mul_div_mul_left _ _ hZ.ne']
  exact ⟨(le_div_iff₀ c0).mpr c1, (div_le_iff₀ c0).mpr c2, (le_div_iff₀ c0).mpr c3,
    (div_le_iff₀ c0).mpr c4⟩

/-- **The mean of the character of a square over two of its links.** For SU(2) at Wilson's weight
with `0.32956 ≤ β ≤ 0.32957` on a slice of even sides at least three: for every square `p`, every
list `is` of two different places and every field, the mean of the character of the holonomy of
`p` over the links at those places, all other links given, lies in `[−0.0937, 0.6504]`, and
the mean of its square lies in `[0.8554, 1.2074]`. -/
theorem su2_two_links_mean_bounds (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    (V : Link3D M → SU2Group) {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 2) :
    -937 / 10000 ≤ condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ∧
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ≤ 6504 / 10000 ∧
      8554 / 10000 ≤ condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ∧
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ≤ 12074 / 10000 := by
  have hβ : (0 : ℝ) ≤ β := by linarith
  have hK : 2 * β ≤ (((8 : ℕ) : ℝ) + 1) / 2 := by
    norm_num
    linarith
  obtain ⟨t, Z, hZ, ht0, htb, hrep⟩ := su2_someE_pow_exp hM hM3 hβ p V hnd (K := 8) hK
  obtain ⟨e0, he0, h0⟩ := hrep 0
  obtain ⟨e1, he1, h1⟩ := hrep 1
  obtain ⟨e2, he2, h2⟩ := hrep 2
  have h0' := h0 10 (by norm_num)
  have h1' := h1 10 (by norm_num)
  have h2' := h2 10 (by norm_num)
  have hprod : ∀ (m : ℕ) (ρ : ℝ),
      (∀ κ : ℝ, 0 ≤ κ → κ ≤ 98871 / 100000 → |spinLevel m κ| ≤ ρ) →
      |t m| ≤ ((m : ℝ) + 1) * ρ ^ 2 := by
    intro m ρ h
    have h' := htb m ρ fun κ hκ0 hκ3 ↦ h κ hκ0 (by linarith)
    rw [hlen] at h'
    exact h'
  have ht1 : |t 1| ≤ 3601928 / 9765625 :=
    (hprod 1 (42944 / 100000) fun κ hκ0 hκ1 ↦ by
      rw [abs_of_nonneg (spinLevel_one_nonneg hκ0)]
      exact level_one_le hκ0 hκ1).trans (by norm_num)
  have ht2 : |t 2| ≤ 32334267 / 625000000 :=
    (hprod 2 (13132 / 100000) fun κ hκ0 hκ1 ↦ level_two_le hκ0 hκ1).trans (by norm_num)
  have ht3 : |t 3| ≤ 1 / 100 :=
    (hprod 3 (1 / 20) fun κ hκ0 hκ1 ↦ level_three_le hκ0 hκ1).trans (by norm_num)
  have ht4 : |t 4| ≤ 1 / 2000 :=
    (hprod 4 (1 / 100) fun κ hκ0 hκ1 ↦ level_four_le hκ0 hκ1).trans (by norm_num)
  have ht5 : |t 5| ≤ 243 / 5000 :=
    (hprod 5 (9 / 100) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht6 : |t 6| ≤ 567 / 10000 :=
    (hprod 6 (9 / 100) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht7 : |t 7| ≤ 81 / 1250 :=
    (hprod 7 (9 / 100) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht8 : |t 8| ≤ 729 / 10000 :=
    (hprod 8 (9 / 100) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht9 : |t 9| ≤ 81 / 1000 :=
    (hprod 9 (9 / 100) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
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
    two_core hβ1 hβ2 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 he0' he1' he2'
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hm1 : condList SU2Group (wilsonP χ β) (someLinks p is)
      (fun V ↦ χ (plaquetteHolonomy3D V p)) V =
      someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 1 * Real.exp (β * χ g)) V /
        someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
    have h := condList_some_eq SU2Group hM3 hpos p is (χ) V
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
  have hm2 : condList SU2Group (wilsonP χ β) (someLinks p is)
      (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V =
      someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 2 * Real.exp (β * χ g)) V /
        someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
    have h := condList_some_eq SU2Group hM3 hpos p is (fun g ↦ χ g ^ 2) V
    have eb : (fun g : SU2Group ↦ χ g ^ 0 * Real.exp (β * χ g)) =
        fun g ↦ wilsonP χ β (spatPlane p.2) g := by
      funext g
      rw [pow_zero, one_mul]
    rw [eb]
    exact h
  rw [hm1, hm2, h0', h1', h2', mul_div_mul_left _ _ hZ.ne', mul_div_mul_left _ _ hZ.ne']
  exact ⟨(le_div_iff₀ c0).mpr c1, (div_le_iff₀ c0).mpr c2, (le_div_iff₀ c0).mpr c3,
    (div_le_iff₀ c0).mpr c4⟩

/-- **A square against a function free of three of its links.** For a continuous `Φ` that does not
depend on the links of `p` at three different places, the integral of `(χ_p − 0.32235) Φ` against
the weight of the slice is at most `0.15925` times the integral of `|Φ|`. -/
theorem su2_integral_three_links_sub_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ someLinks p is, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    |∫ V, (χ (plaquetteHolonomy3D V p) - 32235 / 100000) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M)| ≤
      15925 / 100000 *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hX1 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  refine abs_integral_sub_mul_free_le SU2Group hw hpos (someLinks p is) hX1 hΦc hΦ fun V ↦ ?_
  obtain ⟨b1, b2, _, _⟩ := su2_three_links_mean_bounds hM hM3 hβ1 hβ2 p V hnd hlen
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The first two moments of a square against a non-negative function free of three of its
links**, with `I` the integral of `Φ` against the weight of the slice: the integral of `χ_p Φ`
lies in `[0.1631 I, 0.4687 I]` and the integral of `χ_p² Φ` in `[0.9929 I, 1.1070 I]`. -/
theorem su2_integral_three_links_moments_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ someLinks p is, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    1631 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        ∫ V, χ (plaquetteHolonomy3D V p) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      ∫ V, χ (plaquetteHolonomy3D V p) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        4687 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      9929 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        11070 / 10000 *
          ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hX1 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hX2 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) ^ 2 :=
    hX1.pow 2
  have k1 := integral_mul_free_mem_Icc SU2Group hw hpos (someLinks p is) hX1 hΦc hΦ hΦ0
    (lo := 1631 / 10000) (hi := 4687 / 10000) fun V ↦
    ⟨(su2_three_links_mean_bounds hM hM3 hβ1 hβ2 p V hnd hlen).1,
      (su2_three_links_mean_bounds hM hM3 hβ1 hβ2 p V hnd hlen).2.1⟩
  have k2 := integral_mul_free_mem_Icc SU2Group hw hpos (someLinks p is) hX2 hΦc hΦ hΦ0
    (lo := 9929 / 10000) (hi := 11070 / 10000) fun V ↦
    ⟨(su2_three_links_mean_bounds hM hM3 hβ1 hβ2 p V hnd hlen).2.2.1,
      (su2_three_links_mean_bounds hM hM3 hβ1 hβ2 p V hnd hlen).2.2.2⟩
  exact ⟨k1.1, k1.2, k2.1, k2.2⟩

/-- **A square against a function free of two of its links.** For a continuous `Φ` that does not
depend on the links of `p` at two different places, the integral of `(χ_p − 0.32235) Φ` against
the weight of the slice is at most `0.41605` times the integral of `|Φ|`. -/
theorem su2_integral_two_links_sub_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 2)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ someLinks p is, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    |∫ V, (χ (plaquetteHolonomy3D V p) - 32235 / 100000) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M)| ≤
      41605 / 100000 *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hX1 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  refine abs_integral_sub_mul_free_le SU2Group hw hpos (someLinks p is) hX1 hΦc hΦ fun V ↦ ?_
  obtain ⟨b1, b2, _, _⟩ := su2_two_links_mean_bounds hM hM3 hβ1 hβ2 p V hnd hlen
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The first two moments of a square against a non-negative function free of two of its
links**, with `I` the integral of `Φ` against the weight of the slice: the integral of `χ_p Φ`
lies in `[−0.0937 I, 0.6504 I]` and the integral of `χ_p² Φ` in `[0.8554 I, 1.2074 I]`. -/
theorem su2_integral_two_links_moments_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 2)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ someLinks p is, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    -937 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        ∫ V, χ (plaquetteHolonomy3D V p) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      ∫ V, χ (plaquetteHolonomy3D V p) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        6504 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      8554 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        12074 / 10000 *
          ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hX1 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hX2 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) ^ 2 :=
    hX1.pow 2
  have k1 := integral_mul_free_mem_Icc SU2Group hw hpos (someLinks p is) hX1 hΦc hΦ hΦ0
    (lo := -937 / 10000) (hi := 6504 / 10000) fun V ↦
    ⟨(su2_two_links_mean_bounds hM hM3 hβ1 hβ2 p V hnd hlen).1,
      (su2_two_links_mean_bounds hM hM3 hβ1 hβ2 p V hnd hlen).2.1⟩
  have k2 := integral_mul_free_mem_Icc SU2Group hw hpos (someLinks p is) hX2 hΦc hΦ hΦ0
    (lo := 8554 / 10000) (hi := 12074 / 10000) fun V ↦
    ⟨(su2_two_links_mean_bounds hM hM3 hβ1 hβ2 p V hnd hlen).2.2.1,
      (su2_two_links_mean_bounds hM hM3 hβ1 hβ2 p V hnd hlen).2.2.2⟩
  exact ⟨k1.1, k1.2, k2.1, k2.2⟩

end Bounds

/-! ## Section 3. A function that depends on at most one, or at most two, links of the square -/

section Kept

/-- The places of a square other than `j`. -/
def othersOf (j : Fin 4) : List (Fin 4) :=
  ([0, 1, 2, 3] : List (Fin 4)).filter fun i ↦ i ≠ j

/-- The places of a square other than `j₁` and `j₂`. -/
def othersOfTwo (j₁ j₂ : Fin 4) : List (Fin 4) :=
  ([0, 1, 2, 3] : List (Fin 4)).filter fun i ↦ i ≠ j₁ ∧ i ≠ j₂

theorem othersOf_spec : ∀ j : Fin 4, (othersOf j).Nodup ∧ (othersOf j).length = 3 := by
  decide

theorem othersOfTwo_spec : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
    (othersOfTwo j₁ j₂).Nodup ∧ (othersOfTwo j₁ j₂).length = 2 := by
  decide

theorem mem_othersOf : ∀ i j : Fin 4, i ∈ othersOf j ↔ i ≠ j := by
  decide

theorem mem_othersOfTwo : ∀ i j₁ j₂ : Fin 4, i ∈ othersOfTwo j₁ j₂ ↔ i ≠ j₁ ∧ i ≠ j₂ := by
  decide

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **A square against a function that depends on at most one of its links.** For a continuous
`Φ` that does not depend on the links of `p` at the places other than `j`, the integral of
`(χ_p − 0.32235) Φ` against the weight of the slice is at most `0.15925` times the integral of
`|Φ|`. -/
theorem su2_integral_square_sub_le_of_free_off_one (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    (j : Fin 4) {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V (plaqLinks3D p i) x) = Φ V) :
    |∫ V, (χ (plaquetteHolonomy3D V p) - 32235 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      15925 / 100000 *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  obtain ⟨hnd, hlen⟩ := othersOf_spec j
  refine su2_integral_three_links_sub_le hM hM3 hβ1 hβ2 p hnd hlen hΦc fun e he V x ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_someLinks.mp he
  exact hΦ i ((mem_othersOf i j).mp hi) V x

/-- **A square against a function that depends on at most two of its links.** For a continuous
`Φ` that does not depend on the links of `p` at the places other than `j₁` and `j₂`, the
integral of `(χ_p − 0.32235) Φ` against the weight of the slice is at most `0.41605` times the
integral of `|Φ|`. -/
theorem su2_integral_square_sub_le_of_free_off_two (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {j₁ j₂ : Fin 4} (hj : j₁ ≠ j₂) {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ i : Fin 4, i ≠ j₁ → i ≠ j₂ → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V (plaqLinks3D p i) x) = Φ V) :
    |∫ V, (χ (plaquetteHolonomy3D V p) - 32235 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      41605 / 100000 *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  obtain ⟨hnd, hlen⟩ := othersOfTwo_spec j₁ j₂ hj
  refine su2_integral_two_links_sub_le hM hM3 hβ1 hβ2 p hnd hlen hΦc fun e he V x ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_someLinks.mp he
  obtain ⟨h1, h2⟩ := (mem_othersOfTwo i j₁ j₂).mp hi
  exact hΦ i h1 h2 V x

end Kept

end

end Aperanton.ThreeAndTwoLinksOfASquare4D
