/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MomentsOfTheCharacterOfSU2AreBallotNumbersAndTheLevelsOfATilt4D
import Aperanton.FactorForEveryLinkOfAWordOfSU2OneLinkAtATimeOverAnySetOfLinks4D
import Aperanton.NoOtherSquareHoldsTwoLinksOfASquareOfTheSlice4D

/-!
# The level of SU(2) near a line on the whole interval, and a factor for every link of a chain

## What it binds
`su2Level` of root 1981 and `su2Level_eq` of root 1985; `spinLevel` of root 1989; `ballot`,
`tiltPoly`, `tiltB`, `abs_tiltB_sub_le`, `tiltB_zero`, `one_le_tiltZ`, `spinLevel_eq`,
`spinLevel_one_eq`, `spinLevel_one_nonneg`, `spinLevel_one_le` of root 1999; `WordBound`,
`wordBound_step`, `wordBound_peel`, `wordBound_ranked`, `wordBound_chain`,
`norm_integral_trail_le`, `incid`, `nbhd`, `plaqLinkSet`, `fst_injOn_incid` of root 1998;
`eq_of_two_common_links` of root 1992; `spatW`, `sliceHaar3D` (the law of the slice) and
`wilsonP` of `Aperanton.LayerBlockSplit4D` at `charPlaq SU2Group su2FundRep` (Wilson's weight
of SU(2), the weight of the hypothesis `h` of `su2_first_rung_from_tenth_of_centred`,
root 1976).

## The statement it supplies
Root 1998 bounds the mean of a word under the law of the slice by a factor for every link of
any finite set of links, from one hypothesis on numbers: `|Re su2Level (β r) - c r| ≤ η` for
`0 ≤ r ≤ 4`. This module proves that enclosure at `c = 139/1000` and `η = 33/1000` for
`32956/100000 ≤ β ≤ 32957/100000`, the window of root 1976. On that window the statements of
root 1998 hold with no hypothesis on numbers, and the bound of the words over a chain of
links takes one count of links as its hypothesis.

## What it proves
* `ballot_row_zero`, `ballot_row_one`, `factorial_values`, `tiltPoly_fourteen_zero`,
  `tiltPoly_fourteen_one`: the Taylor polynomials of order fourteen of root 1999 in closed
  form, `1 + κ^2/2 + κ^4/12 + ⋯ + κ^12/3628800` and `κ + κ^3/3 + κ^5/24 + ⋯ + κ^13/14515200`.
* `tangent_two` to `tangent_six`, `pow_add_le_mul`: a power lies above its tangent lines and
  below a power of the end of the interval times a lower power.
* `upFlat`, `upFlat_eq`, `upFlat_ge`, `loFlat`, `loFlat_eq`, `loFlat_ge`: on `0 ≤ κ ≤ 33/25`
  the polynomial `2 (33/1000 + (1318/3125) κ) Z - N` and the polynomial
  `N - 2 ((21089/50000) κ - 33/1000) Z`, with `Z` and `N` the two Taylor polynomials, are at
  least `3/1000`.
* `taylor_remainder_le`: the remainder `2 (2 κ)^14 / 14!` is at most `1/50000` there.
* `spinLevel_one_between`: for `0 ≤ κ ≤ 33/25` the level of the spin one half lies between
  `(21089/50000) κ - 33/1000` and `(1318/3125) κ + 33/1000`.
* `su2Level_re_eq`, `su2Level_norm_eq`, `su2Level_near_line`: the enclosure of root 1998,
  `|Re su2Level (β r) - (139/1000) r| ≤ 33/1000` for `0 ≤ r ≤ 4` on the window.
* `su2Level_four_norm_le`: `‖su2Level (4 β)‖ ≤ 5251/10000` for `0 ≤ β ≤ 32957/100000`, the
  factor of Lemma F (b) of root 1985 as a number.
* `su2_wordBound_step`, `su2_wordBound_peel`, `su2_wordBound_ranked`: the statements of root
  1998 on the window, with no hypothesis on numbers.
* `chain_squares_of_links`: on sides at least three, if at most one other link of `U` not
  before `e` lies on the squares at `e`, at most one square at `e` holds such a link.
* `su2_wordBound_chain`, `su2_norm_integral_trail_chain_le`: the words over every subset `T`
  of a chain are bounded by `2 (27/40) ^ card T`, and so is the trace of the product of the
  matrices of the links of a list of different links that holds `T`.

## From which hypotheses
`32956/100000 ≤ β ≤ 32957/100000`; the sides of the slice are even, and at least three where
a chain is counted by its links; the matrix functions of a word and the function `Φ` as in
root 1998.

## The domain of the theorems
SU(2) with the defining representation at Wilson's weight; every slice of even sides.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.LevelOfSU2NearALine4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.LinkOfSU2OnTheSlice4D (su2Level)
open Aperanton.LevelOfSU2Rises4D (tiltZ su2Level_eq)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.BallotMomentsOfSU2
open Aperanton.TwoLinksOfASquare4D (eq_of_two_common_links)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The two Taylor polynomials of order fourteen in closed form -/

section ClosedForms

set_option maxRecDepth 100000 in
/-- The ballot numbers of the spin zero, the rows `0` to `13`. -/
theorem ballot_row_zero :
    ballot 0 0 = 1 ∧ ballot 1 0 = 0 ∧ ballot 2 0 = 1 ∧ ballot 3 0 = 0 ∧ ballot 4 0 = 2 ∧
      ballot 5 0 = 0 ∧ ballot 6 0 = 5 ∧ ballot 7 0 = 0 ∧ ballot 8 0 = 14 ∧ ballot 9 0 = 0 ∧
      ballot 10 0 = 42 ∧ ballot 11 0 = 0 ∧ ballot 12 0 = 132 ∧ ballot 13 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 100000 in
/-- The ballot numbers of the spin one half, the rows `0` to `13`. -/
theorem ballot_row_one :
    ballot 0 1 = 0 ∧ ballot 1 1 = 1 ∧ ballot 2 1 = 0 ∧ ballot 3 1 = 2 ∧ ballot 4 1 = 0 ∧
      ballot 5 1 = 5 ∧ ballot 6 1 = 0 ∧ ballot 7 1 = 14 ∧ ballot 8 1 = 0 ∧ ballot 9 1 = 42 ∧
      ballot 10 1 = 0 ∧ ballot 11 1 = 132 ∧ ballot 12 1 = 0 ∧ ballot 13 1 = 429 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 100000 in
/-- The factorials to fourteen. -/
theorem factorial_values :
    Nat.factorial 0 = 1 ∧ Nat.factorial 1 = 1 ∧ Nat.factorial 2 = 2 ∧ Nat.factorial 3 = 6 ∧
      Nat.factorial 4 = 24 ∧ Nat.factorial 5 = 120 ∧ Nat.factorial 6 = 720 ∧
      Nat.factorial 7 = 5040 ∧ Nat.factorial 8 = 40320 ∧ Nat.factorial 9 = 362880 ∧
      Nat.factorial 10 = 3628800 ∧ Nat.factorial 11 = 39916800 ∧
      Nat.factorial 12 = 479001600 ∧ Nat.factorial 13 = 6227020800 ∧
      Nat.factorial 14 = 87178291200 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The Taylor polynomial of order fourteen of the weight against the trivial character. -/
theorem tiltPoly_fourteen_zero (κ : ℝ) :
    tiltPoly 14 0 κ = 1 + κ ^ 2 / 2 + κ ^ 4 / 12 + κ ^ 6 / 144 + κ ^ 8 / 2880 +
      κ ^ 10 / 86400 + κ ^ 12 / 3628800 := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := ballot_row_zero
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, -⟩ := factorial_values
  unfold tiltPoly
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13]
  push_cast
  ring

/-- The Taylor polynomial of order fourteen of the weight against the character of the spin
one half. -/
theorem tiltPoly_fourteen_one (κ : ℝ) :
    tiltPoly 14 1 κ = κ + κ ^ 3 / 3 + κ ^ 5 / 24 + κ ^ 7 / 360 + κ ^ 9 / 8640 +
      κ ^ 11 / 302400 + κ ^ 13 / 14515200 := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := ballot_row_one
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, -⟩ := factorial_values
  unfold tiltPoly
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13]
  push_cast
  ring

end ClosedForms

/-! ## Section 2. Tangent lines of the powers -/

section Tangents

theorem tangent_two (κ a : ℝ) : 2 * a * κ - a ^ 2 ≤ κ ^ 2 := by
  nlinarith [sq_nonneg (κ - a)]

theorem tangent_three {κ a : ℝ} (h0 : 0 ≤ κ) (ha : 0 ≤ a) :
    3 * a ^ 2 * κ - 2 * a ^ 3 ≤ κ ^ 3 := by
  have hq : 0 ≤ κ + 2 * a := by linarith
  nlinarith [mul_nonneg (sq_nonneg (κ - a)) hq]

theorem tangent_four {κ a : ℝ} (h0 : 0 ≤ κ) (ha : 0 ≤ a) :
    4 * a ^ 3 * κ - 3 * a ^ 4 ≤ κ ^ 4 := by
  have hq : 0 ≤ κ ^ 2 + 2 * a * κ + 3 * a ^ 2 := by positivity
  nlinarith [mul_nonneg (sq_nonneg (κ - a)) hq]

theorem tangent_five {κ a : ℝ} (h0 : 0 ≤ κ) (ha : 0 ≤ a) :
    5 * a ^ 4 * κ - 4 * a ^ 5 ≤ κ ^ 5 := by
  have hq : 0 ≤ κ ^ 3 + 2 * a * κ ^ 2 + 3 * a ^ 2 * κ + 4 * a ^ 3 := by positivity
  nlinarith [mul_nonneg (sq_nonneg (κ - a)) hq]

theorem tangent_six {κ a : ℝ} (h0 : 0 ≤ κ) (ha : 0 ≤ a) :
    6 * a ^ 5 * κ - 5 * a ^ 6 ≤ κ ^ 6 := by
  have hq : 0 ≤ κ ^ 4 + 2 * a * κ ^ 3 + 3 * a ^ 2 * κ ^ 2 + 4 * a ^ 3 * κ + 5 * a ^ 4 := by
    positivity
  nlinarith [mul_nonneg (sq_nonneg (κ - a)) hq]

/-- On `0 ≤ κ ≤ b` a power is at most a power of `b` times a lower power. -/
theorem pow_add_le_mul {κ b : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ b) (m n : ℕ) :
    κ ^ (m + n) ≤ b ^ n * κ ^ m := by
  rw [pow_add, mul_comm (κ ^ m)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 n) (pow_nonneg h0 m)

end Tangents

/-! ## Section 3. The two polynomials of the enclosure -/

section Flat

/-- The polynomial `2 (33/1000 + (1318/3125) κ) Z - N` in powers of `κ`, with `Z` and `N` the
Taylor polynomials of order fourteen. -/
def upFlat (κ : ℝ) : ℝ :=
  33 / 500 - 489 / 3125 * κ + 33 / 1000 * κ ^ 2 + 829 / 9375 * κ ^ 3 + 11 / 2000 * κ ^ 4 +
    2147 / 75000 * κ ^ 5 + 11 / 24000 * κ ^ 6 + 77 / 25000 * κ ^ 7 + 11 / 480000 * κ ^ 8 +
    4783 / 27000000 * κ ^ 9 + 11 / 14400000 * κ ^ 10 + 6101 / 945000000 * κ ^ 11 +
    11 / 604800000 * κ ^ 12 + 2473 / 15120000000 * κ ^ 13

theorem upFlat_eq (κ : ℝ) :
    2 * (33 / 1000 + 1318 / 3125 * κ) * tiltPoly 14 0 κ - tiltPoly 14 1 κ = upFlat κ := by
  rw [tiltPoly_fourteen_zero, tiltPoly_fourteen_one]
  unfold upFlat
  ring

/-- On `0 ≤ κ ≤ 33/25` the first polynomial is at least `3/1000`: the tangent lines of
`κ^2`, `κ^3` and `κ^5` at `3/5`, and the other terms from `κ^4` on are not negative. -/
theorem upFlat_ge {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 33 / 25) : 3 / 1000 ≤ upFlat κ := by
  have ha : (0 : ℝ) ≤ 3 / 5 := by norm_num
  unfold upFlat
  linarith [tangent_two κ (3 / 5), tangent_three h0 ha, tangent_five h0 ha, pow_nonneg h0 4,
    pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8, pow_nonneg h0 9, pow_nonneg h0 10,
    pow_nonneg h0 11, pow_nonneg h0 12, pow_nonneg h0 13]

/-- The polynomial `N - 2 ((21089/50000) κ - 33/1000) Z` in powers of `κ`. -/
def loFlat (κ : ℝ) : ℝ :=
  33 / 500 + 3911 / 25000 * κ + 33 / 1000 * κ ^ 2 - 13267 / 150000 * κ ^ 3 +
    11 / 2000 * κ ^ 4 - 2863 / 100000 * κ ^ 5 + 11 / 24000 * κ ^ 6 -
    11089 / 3600000 * κ ^ 7 + 11 / 480000 * κ ^ 8 - 38267 / 216000000 * κ ^ 9 +
    11 / 14400000 * κ ^ 10 - 10847 / 1680000000 * κ ^ 11 + 11 / 604800000 * κ ^ 12 -
    14839 / 90720000000 * κ ^ 13

theorem loFlat_eq (κ : ℝ) :
    tiltPoly 14 1 κ - 2 * (21089 / 50000 * κ - 33 / 1000) * tiltPoly 14 0 κ = loFlat κ := by
  rw [tiltPoly_fourteen_zero, tiltPoly_fourteen_one]
  unfold loFlat
  ring

/-- On `0 ≤ κ ≤ 33/25` the second polynomial is at least `3/1000`: the tangent lines of `κ^4`
and `κ^6` at `33/25`, the odd powers from `κ^5` on at most a power of `33/25` times `κ^3`,
then `κ^3 ≤ (33/25) κ^2` and `κ^2 ≤ (33/25) κ`. -/
theorem loFlat_ge {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 33 / 25) : 3 / 1000 ≤ loFlat κ := by
  have hb : (0 : ℝ) ≤ 33 / 25 := by norm_num
  unfold loFlat
  linarith [tangent_four h0 hb, tangent_six h0 hb, pow_nonneg h0 8, pow_nonneg h0 10,
    pow_nonneg h0 12,
    (pow_add_le_mul h0 h1 1 1 : κ ^ 2 ≤ (33 / 25) ^ 1 * κ ^ 1),
    (pow_add_le_mul h0 h1 2 1 : κ ^ 3 ≤ (33 / 25) ^ 1 * κ ^ 2),
    (pow_add_le_mul h0 h1 3 2 : κ ^ 5 ≤ (33 / 25) ^ 2 * κ ^ 3),
    (pow_add_le_mul h0 h1 3 4 : κ ^ 7 ≤ (33 / 25) ^ 4 * κ ^ 3),
    (pow_add_le_mul h0 h1 3 6 : κ ^ 9 ≤ (33 / 25) ^ 6 * κ ^ 3),
    (pow_add_le_mul h0 h1 3 8 : κ ^ 11 ≤ (33 / 25) ^ 8 * κ ^ 3),
    (pow_add_le_mul h0 h1 3 10 : κ ^ 13 ≤ (33 / 25) ^ 10 * κ ^ 3)]

end Flat

/-! ## Section 4. The level of the spin one half between two lines -/

section Level

/-- The remainder of the Taylor polynomials of order fourteen on `0 ≤ κ ≤ 33/25`. -/
theorem taylor_remainder_le {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 33 / 25) :
    2 * (2 * |κ|) ^ 14 / ((Nat.factorial 14 : ℕ) : ℝ) ≤ 1 / 50000 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, f14⟩ := factorial_values
  have h : (2 * κ) ^ 14 ≤ (66 / 25 : ℝ) ^ 14 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 14
  have h2 : (2 : ℝ) * (66 / 25) ^ 14 ≤ 1 / 50000 * 87178291200 := by norm_num
  rw [abs_of_nonneg h0, f14, div_le_iff₀ (by positivity)]
  push_cast
  linarith

/-- **The level of the spin one half between two lines** on `0 ≤ κ ≤ 33/25`. -/
theorem spinLevel_one_between {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 33 / 25) :
    21089 / 50000 * κ - 33 / 1000 ≤ spinLevel 1 κ ∧
      spinLevel 1 κ ≤ 1318 / 3125 * κ + 33 / 1000 := by
  have habs : |κ| = κ := abs_of_nonneg h0
  have hK : 2 * |κ| ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by
    rw [habs]
    push_cast
    linarith
  have hε := taylor_remainder_le h0 h1
  have hN := abs_le.mp ((abs_tiltB_sub_le 1 hK).trans hε)
  have hZ := abs_le.mp ((abs_tiltB_sub_le 0 hK).trans hε)
  rw [tiltB_zero] at hZ
  have hZ1 := one_le_tiltZ κ
  have hlev : spinLevel 1 κ = tiltB 1 κ / (2 * tiltZ χ κ) := by
    rw [spinLevel_eq]
    norm_num
  have hZpos : 0 < 2 * tiltZ χ κ := by linarith
  constructor
  · rcases le_total (21089 / 50000 * κ) (33 / 1000) with hs | hs
    · exact (by linarith : 21089 / 50000 * κ - 33 / 1000 ≤ 0).trans (spinLevel_one_nonneg h0)
    · have hA : 0 ≤ 21089 / 50000 * κ - 33 / 1000 := by linarith
      rw [hlev, le_div_iff₀ hZpos]
      linarith [hN.1, loFlat_ge h0 h1, loFlat_eq κ, mul_le_mul_of_nonneg_left hZ.2 hA]
  · have hA : 0 ≤ 1318 / 3125 * κ + 33 / 1000 := by linarith
    have hz : tiltPoly 14 0 κ - tiltZ χ κ ≤ 1 / 50000 := by linarith [hZ.1]
    rw [hlev, div_le_iff₀ hZpos]
    linarith [hN.2, upFlat_ge h0 h1, upFlat_eq κ, mul_le_mul_of_nonneg_left hz hA]

end Level

/-! ## Section 5. The enclosure of the level of SU(2) -/

section Enclosure

/-- The real part of the level of SU(2) is the level of the spin one half. -/
theorem su2Level_re_eq (κ : ℝ) : (su2Level κ).re = spinLevel 1 κ := by
  rw [su2Level_eq, Complex.ofReal_re, spinLevel_one_eq]

/-- For `κ ≥ 0` the norm of the level of SU(2) is the level of the spin one half. -/
theorem su2Level_norm_eq {κ : ℝ} (h0 : 0 ≤ κ) : ‖su2Level κ‖ = spinLevel 1 κ := by
  rw [su2Level_eq, Complex.norm_real, ← spinLevel_one_eq,
    Real.norm_of_nonneg (spinLevel_one_nonneg h0)]

/-- **The enclosure of root 1998.** For `32956/100000 ≤ β ≤ 32957/100000` and `0 ≤ r ≤ 4`
the real part of the level at `β r` is within `33/1000` of `(139/1000) r`. -/
theorem su2Level_near_line {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4) :
    |(su2Level (β * r)).re - 139 / 1000 * r| ≤ 33 / 1000 := by
  have hβ0 : 0 ≤ β := by linarith
  have hκ0 : 0 ≤ β * r := mul_nonneg hβ0 hr0
  have hκ4 : β * r ≤ β * 4 := mul_le_mul_of_nonneg_left hr4 hβ0
  have hκ1 : β * r ≤ 33 / 25 := by linarith
  obtain ⟨hlo, hhi⟩ := spinLevel_one_between hκ0 hκ1
  have hc1 : 1318 / 3125 * β ≤ 139 / 1000 := by linarith
  have hc2 : 139 / 1000 ≤ 21089 / 50000 * β := by linarith
  have h1 := mul_le_mul_of_nonneg_right hc1 hr0
  have h2 := mul_le_mul_of_nonneg_right hc2 hr0
  rw [su2Level_re_eq, abs_le]
  constructor <;> linarith

/-- **The level at four couplings.** For `0 ≤ β ≤ 32957/100000` the norm of the level at
`4 β` is at most `5251/10000`. -/
theorem su2Level_four_norm_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    ‖su2Level (4 * β)‖ ≤ 5251 / 10000 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, f14⟩ := factorial_values
  have h0 : 0 ≤ 4 * β := by linarith
  rw [su2Level_norm_eq h0]
  refine spinLevel_one_le (K := 14) (κ' := 32957 / 25000) h0 (by linarith) ?_ ?_ ?_
  · norm_num
  · rw [tiltPoly_fourteen_zero, tiltPoly_fourteen_one, f14]
    norm_num
  · rw [tiltPoly_fourteen_zero, f14]
    norm_num

end Enclosure

/-! ## Section 6. The words of root 1998 on the window -/

section Words

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

open Classical in
/-- **One more link, on the window.** The step of root 1998 at `c = 139/1000` and
`η = 33/1000`, with no hypothesis on numbers. -/
theorem su2_wordBound_step (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)} {e : Link3D M} (he : e ∈ T)
    {K : Plaquette3D M × Fin 4 → ℝ} {K0 : ℝ}
    (hK : ∀ q ∈ incid e, WordBound β (T \ plaqLinkSet q.1) (K q))
    (hK0 : WordBound β (T \ nbhd e) K0) :
    WordBound β T (139 / 1000 * ∑ q ∈ incid e, K q + 33 / 1000 * K0) :=
  wordBound_step hM (by norm_num) (by norm_num) (su2Level_near_line hβ1 hβ2) he hK hK0

open Classical in
/-- **A factor for every link, on the window.** The statement of root 1998 over the subsets of
a set of links `U`, at `c = 139/1000` and `η = 33/1000`, with no hypothesis on numbers. -/
theorem su2_wordBound_peel (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (lam : Link3D M → ℝ) (hlam : ∀ x, 0 < lam x)
    (U : Finset (Link3D M))
    (hpeel : ∀ T : Finset (Link3D M), T ⊆ U → T.Nonempty → ∃ e ∈ T,
      139 / 1000 * ∑ q ∈ incid e, ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹ +
        33 / 1000 * ∏ x ∈ T ∩ nbhd e, (lam x)⁻¹ ≤ 1) :
    ∀ T : Finset (Link3D M), T ⊆ U → WordBound β T (2 * ∏ x ∈ T, lam x) :=
  wordBound_peel hM (by norm_num) (by norm_num) (su2Level_near_line hβ1 hβ2) lam hlam U hpeel

open Classical in
/-- **A factor for every link along an order, on the window.** -/
theorem su2_wordBound_ranked (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (lam : Link3D M → ℝ) (hlam : ∀ x, 0 < lam x)
    (hlam1 : ∀ x, lam x ≤ 1) (rank : Link3D M → ℕ) (U : Finset (Link3D M))
    (hord : ∀ e ∈ U,
      139 / 1000 * ∑ q ∈ incid e,
          ∏ x ∈ (U.filter fun x ↦ rank e ≤ rank x) ∩ plaqLinkSet q.1, (lam x)⁻¹ +
        33 / 1000 * ∏ x ∈ (U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e, (lam x)⁻¹ ≤ 1) :
    ∀ T : Finset (Link3D M), T ⊆ U → WordBound β T (2 * ∏ x ∈ T, lam x) :=
  wordBound_ranked hM (by norm_num) (by norm_num) (su2Level_near_line hβ1 hβ2) lam hlam hlam1
    rank U hord

open Classical in
/-- **The squares of a chain from its links.** On a slice of even sides at least three, let
`e` be a link of `U` such that at most two links of `U` not before `e` lie on the squares at
`e`, the link `e` counted. Then at most one square at `e` holds a link of `U` not before `e`
other than `e`: two such squares hold the same two links, and no other square holds two links
of a square. -/
theorem chain_squares_of_links (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    (rank : Link3D M → ℕ) (U : Finset (Link3D M)) {e : Link3D M} (he : e ∈ U)
    (hnb : ((U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e).card ≤ 2) :
    ((incid e).filter fun q ↦
      ∃ x ∈ U, rank e ≤ rank x ∧ x ≠ e ∧ x ∈ plaqLinkSet q.1).card ≤ 1 := by
  have he' : e ∈ (U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨he, le_refl _⟩, mem_nbhd_self e⟩
  have h1 : (((U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e).erase e).card ≤ 1 := by
    rw [Finset.card_erase_of_mem he']
    omega
  rw [Finset.card_le_one]
  intro q1 hq1 q2 hq2
  obtain ⟨hq1i, x1, hx1U, hx1r, hx1e, hx1q⟩ := Finset.mem_filter.mp hq1
  obtain ⟨hq2i, x2, hx2U, hx2r, hx2e, hx2q⟩ := Finset.mem_filter.mp hq2
  have m1 : x1 ∈ ((U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e).erase e :=
    Finset.mem_erase.mpr ⟨hx1e, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hx1U, hx1r⟩, plaqLinkSet_subset_nbhd hq1i hx1q⟩⟩
  have m2 : x2 ∈ ((U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e).erase e :=
    Finset.mem_erase.mpr ⟨hx2e, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hx2U, hx2r⟩, plaqLinkSet_subset_nbhd hq2i hx2q⟩⟩
  have hx : x1 = x2 := Finset.card_le_one.mp h1 x1 m1 x2 m2
  obtain ⟨k1, hk1⟩ := mem_plaqLinkSet.mp hx1q
  obtain ⟨k2, hk2⟩ := mem_plaqLinkSet.mp hx2q
  have e1 := mem_incid.mp hq1i
  have e2 := mem_incid.mp hq2i
  have hne : q1.2 ≠ k1 := fun h ↦ by
    rw [h] at e1
    exact hx1e (hk1.symm.trans e1)
  have hqq : q2.1 = q1.1 :=
    eq_of_two_common_links hM3 hne (e2.trans e1.symm) ((hk2.trans hx.symm).trans hk1.symm)
  exact fst_injOn_incid hM e (Finset.mem_coe.mpr hq1i) (Finset.mem_coe.mpr hq2i) hqq.symm

open Classical in
/-- **A chain, on the window, from one count.** On a slice of even sides at least three, let
`rank` order the links and `U` be a set of links such that for every link `e` of `U` at most
two links of `U` not before `e` lie on the squares at `e`, the link `e` counted. Then for
`32956/100000 ≤ β ≤ 32957/100000` the words over every subset `T` of `U` are bounded by
`2 (27/40) ^ card T`. -/
theorem su2_wordBound_chain (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (rank : Link3D M → ℕ) (U : Finset (Link3D M))
    (hnb : ∀ e ∈ U, ((U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e).card ≤ 2) :
    ∀ T : Finset (Link3D M), T ⊆ U → WordBound β T (2 * (27 / 40 : ℝ) ^ T.card) :=
  wordBound_chain hM (by norm_num) (by norm_num) (su2Level_near_line hβ1 hβ2) (by norm_num)
    (by norm_num) (by norm_num) rank U hnb
    fun e he ↦ chain_squares_of_links hM hM3 rank U he (hnb e he)

open Classical in
/-- **A trail through a chain, on the window.** For a list of different links with directions
that holds the links of a subset `T` of a chain: the integral of the trace of the product of
the matrices of the links, times a continuous `Φ` that does not see the links of `T`, against
the weight of the slice is at most `2 (27/40) ^ card T` times the integral of `‖Φ‖`. -/
theorem su2_norm_integral_trail_chain_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (rank : Link3D M → ℕ) (U : Finset (Link3D M))
    (hnb : ∀ e ∈ U, ((U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e).card ≤ 2)
    {T : Finset (Link3D M)} (hTU : T ⊆ U) {g : List (Link3D M × Bool)}
    (hnd : (g.map Prod.fst).Nodup) (hT : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    ‖∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      2 * (27 / 40 : ℝ) ^ T.card *
        ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  norm_integral_trail_le (su2_wordBound_chain hM hM3 hβ1 hβ2 rank U hnb T hTU) hnd hT hΦc hΦ

end Words

end

end Aperanton.LevelOfSU2NearALine4D
