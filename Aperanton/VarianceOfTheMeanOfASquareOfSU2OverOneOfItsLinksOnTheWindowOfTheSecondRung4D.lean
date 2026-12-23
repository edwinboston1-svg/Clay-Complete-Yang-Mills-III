/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.VarianceOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D

/-!
# The mean of the character of a square of SU(2) over one of its links, on the window of the
# second rung

Namespace `Aperanton.OneLinkMeanOfASquareAtTheSecondWindow4D`.

## The statement it supplies
* `level_ge_at`: a floor of the level of a spin at a coupling from the Taylor polynomials.
* `tilt_variance_floor`: `0.29 ≤ 1 + 3 ℓ₂(κ) − 4 ℓ₁(κ)²` for `0 ≤ κ ≤ 1.95568`.
* `su2_one_link_spin`, `su2_one_link_condList_spin`, `su2_one_link_moments`: THE MEAN OVER ONE
  LINK IS EXACT. For every square `p`, every link of it and every field there are `r` in
  `[0, 4]` and `c` in `[−2, 2]` with: the mean of `χ_p` over that link, the other links given,
  is `ℓ₁(β r) c`, and the mean of `χ_p²` is `1 + ℓ₂(β r) (c² − 1)`.
* `su2_one_link_variance_ge_second`: on the window `0.48890 ≤ β ≤ 0.48892` the variance of
  `χ_p` over one link, the other links given, is at least `0.29` at every field.
* `su2_one_link_mean_variance_le_second`: the variance under the weight of the slice of the mean
  of `χ_p` over one link is at most `0.66067 q²` (the variance of `χ_p` is at most `0.95067 q²`).
* `su2_abs_cov_squares_one_free_link_second`: two squares `p`, `p'`, a link `j` of `p` and a
  link `i'` of `p'` that is no link of `p` and such that no square at it holds one of the three
  other links of `p`: `|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 0.34145 · 0.8129 q²`. Two squares with a
  common link in two planes at a right angle are of this kind, with `i'` the link of `p'`
  opposite the common link.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the sides of the slice are even and at least three.

## The field it works towards
The hypothesis `h` of `su2_second_rung_from_tenth_of_centred` and `hν` of
`su2_second_rung_from_tenth_of_three_quarters`: the sums over pairs of the squares of the
covariances of the characters of the closed walks of four links under the weight of the slice.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.OneLinkMeanOfASquareAtTheSecondWindow4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.TwoLinksOfASquare4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D
open Aperanton.SomeLinksOfASquare4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D (spinLevel_mono)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.SliceRulesAtTheSecondWindow4D (level_four_second_le)
open Aperanton.SquaresThatShareALinkAtTheSecondWindow4D (wint_abs_centred_le
  su2_abs_cov_square_one_link_le_second)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome condList_some_update_of_far)
open Aperanton.VarianceOfASquareAtTheSecondWindow4D (su2_square_variance_le_sharp_second)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The floor of the variance under a tilt -/

section Levels

/-- **A floor of the level of a spin at a coupling**, from the Taylor polynomials of the
numerator and of the denominator. -/
theorem level_ge_at (m : ℕ) {K : ℕ} {κ ρ : ℝ} (hκ0 : 0 ≤ κ)
    (hK : 2 * κ ≤ ((K : ℝ) + 1) / 2) (hρ : 0 ≤ ρ)
    (hnum : ((m : ℝ) + 1) * ρ * (tiltPoly K 0 κ + 2 * (2 * κ) ^ K / (K.factorial : ℝ)) ≤
      tiltPoly K m κ - 2 * (2 * κ) ^ K / (K.factorial : ℝ)) :
    ρ ≤ spinLevel m κ := by
  have habs : 2 * |κ| ≤ ((K : ℝ) + 1) / 2 := by rwa [abs_of_nonneg hκ0]
  have hB := abs_le.mp (abs_tiltB_sub_le m habs)
  have hZ := abs_le.mp (abs_tiltB_sub_le 0 habs)
  rw [abs_of_nonneg hκ0] at hB hZ
  rw [tiltB_zero] at hZ
  have hZpos : 0 < tiltZ χ κ := tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) κ
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [spinLevel_eq, le_div_iff₀ (mul_pos hm hZpos)]
  have h1 : tiltPoly K m κ - 2 * (2 * κ) ^ K / (K.factorial : ℝ) ≤ tiltB m κ := by
    linarith [hB.1]
  have h2 : tiltZ χ κ ≤ tiltPoly K 0 κ + 2 * (2 * κ) ^ K / (K.factorial : ℝ) := by
    linarith [hZ.2]
  calc ρ * (((m : ℝ) + 1) * tiltZ χ κ) = ((m : ℝ) + 1) * ρ * tiltZ χ κ := by ring
    _ ≤ ((m : ℝ) + 1) * ρ * (tiltPoly K 0 κ + 2 * (2 * κ) ^ K / (K.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hm.le hρ)
    _ ≤ tiltPoly K m κ - 2 * (2 * κ) ^ K / (K.factorial : ℝ) := hnum
    _ ≤ tiltB m κ := h1

theorem seg_1 {κ : ℝ} (ha : 0 ≤ κ) (hb : κ ≤ 241 / 250) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (241 / 250 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 4213 / 10000 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 17749369 / 100000000 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (4213 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 17749369 / 100000000 := by norm_num
  have hL' : (0 : ℝ) ≤ spinLevel 2 κ := spinLevel_nonneg 2 h0
  linarith [hsq, hL']

theorem seg_2 {κ : ℝ} (ha : 241 / 250 ≤ κ) (hb : κ ≤ 163 / 125) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (163 / 125 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 2607 / 5000 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 6796449 / 25000000 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (2607 / 5000 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 6796449 / 25000000 := by norm_num
  have hKa : 2 * (241 / 250 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hL : (63 / 500 : ℝ) ≤ spinLevel 2 (241 / 250) :=
    level_ge_at 2 (K := 14) (by norm_num) hKa (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hL' : (63 / 500 : ℝ) ≤ spinLevel 2 κ := hL.trans (spinLevel_mono 2 (by norm_num) ha)
  linarith [hsq, hL']

theorem seg_3 {κ : ℝ} (ha : 163 / 125 ≤ κ) (hb : κ ≤ 38 / 25) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (38 / 25 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 1431 / 2500 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 2047761 / 6250000 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (1431 / 2500 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 2047761 / 6250000 := by norm_num
  have hKa : 2 * (163 / 125 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hL : (2003 / 10000 : ℝ) ≤ spinLevel 2 (163 / 125) :=
    level_ge_at 2 (K := 14) (by norm_num) hKa (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hL' : (2003 / 10000 : ℝ) ≤ spinLevel 2 κ := hL.trans (spinLevel_mono 2 (by norm_num) ha)
  linarith [hsq, hL']

theorem seg_4 {κ : ℝ} (ha : 38 / 25 ≤ κ) (hb : κ ≤ 833 / 500) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (833 / 500 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 3011 / 5000 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 9066121 / 25000000 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (3011 / 5000 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 9066121 / 25000000 := by norm_num
  have hKa : 2 * (38 / 25 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hL : (2469 / 10000 : ℝ) ≤ spinLevel 2 (38 / 25) :=
    level_ge_at 2 (K := 14) (by norm_num) hKa (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hL' : (2469 / 10000 : ℝ) ≤ spinLevel 2 κ := hL.trans (spinLevel_mono 2 (by norm_num) ha)
  linarith [hsq, hL']

theorem seg_5 {κ : ℝ} (ha : 833 / 500 ≤ κ) (hb : κ ≤ 883 / 500) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (883 / 500 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 6207 / 10000 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 38526849 / 100000000 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (6207 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 38526849 / 100000000 := by norm_num
  have hKa : 2 * (833 / 500 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hL : (693 / 2500 : ℝ) ≤ spinLevel 2 (833 / 500) :=
    level_ge_at 2 (K := 14) (by norm_num) hKa (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hL' : (693 / 2500 : ℝ) ≤ spinLevel 2 κ := hL.trans (spinLevel_mono 2 (by norm_num) ha)
  linarith [hsq, hL']

theorem seg_6 {κ : ℝ} (ha : 883 / 500 ≤ κ) (hb : κ ≤ 917 / 500) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (917 / 500 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 3163 / 5000 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 10004569 / 25000000 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (3163 / 5000 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 10004569 / 25000000 := by norm_num
  have hKa : 2 * (883 / 500 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hL : (743 / 2500 : ℝ) ≤ spinLevel 2 (883 / 500) :=
    level_ge_at 2 (K := 14) (by norm_num) hKa (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hL' : (743 / 2500 : ℝ) ≤ spinLevel 2 κ := hL.trans (spinLevel_mono 2 (by norm_num) ha)
  linarith [hsq, hL']

theorem seg_7 {κ : ℝ} (ha : 917 / 500 ≤ κ) (hb : κ ≤ 1881 / 1000) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (1881 / 1000 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 1281 / 2000 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 1640961 / 4000000 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (1281 / 2000 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 1640961 / 4000000 := by norm_num
  have hKa : 2 * (917 / 500 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hL : (194 / 625 : ℝ) ≤ spinLevel 2 (917 / 500) :=
    level_ge_at 2 (K := 14) (by norm_num) hKa (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hL' : (194 / 625 : ℝ) ≤ spinLevel 2 κ := hL.trans (spinLevel_mono 2 (by norm_num) ha)
  linarith [hsq, hL']

theorem seg_8 {κ : ℝ} (ha : 1881 / 1000 ≤ κ) (hb : κ ≤ 239 / 125) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (239 / 125 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 807 / 1250 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 651249 / 1562500 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (807 / 1250 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 651249 / 1562500 := by norm_num
  have hKa : 2 * (1881 / 1000 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hL : (3193 / 10000 : ℝ) ≤ spinLevel 2 (1881 / 1000) :=
    level_ge_at 2 (K := 14) (by norm_num) hKa (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hL' : (3193 / 10000 : ℝ) ≤ spinLevel 2 κ := hL.trans (spinLevel_mono 2 (by norm_num) ha)
  linarith [hsq, hL']

theorem seg_9 {κ : ℝ} (ha : 239 / 125 ≤ κ) (hb : κ ≤ 1933 / 1000) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (1933 / 1000 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 649 / 1000 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 421201 / 1000000 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (649 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 421201 / 1000000 := by norm_num
  have hKa : 2 * (239 / 125 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hL : (3251 / 10000 : ℝ) ≤ spinLevel 2 (239 / 125) :=
    level_ge_at 2 (K := 14) (by norm_num) hKa (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hL' : (3251 / 10000 : ℝ) ≤ spinLevel 2 κ := hL.trans (spinLevel_mono 2 (by norm_num) ha)
  linarith [hsq, hL']

theorem seg_10 {κ : ℝ} (ha : 1933 / 1000 ≤ κ) (hb : κ ≤ 1947 / 1000) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (1947 / 1000 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 407 / 625 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 165649 / 390625 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (407 / 625 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 165649 / 390625 := by norm_num
  have hKa : 2 * (1933 / 1000 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hL : (329 / 1000 : ℝ) ≤ spinLevel 2 (1933 / 1000) :=
    level_ge_at 2 (K := 14) (by norm_num) hKa (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hL' : (329 / 1000 : ℝ) ≤ spinLevel 2 κ := hL.trans (spinLevel_mono 2 (by norm_num) ha)
  linarith [hsq, hL']

theorem seg_11 {κ : ℝ} (ha : 1947 / 1000 ≤ κ) (hb : κ ≤ 12223 / 6250) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  have h0 : (0 : ℝ) ≤ κ := le_trans (by norm_num) ha
  have hK : 2 * (12223 / 6250 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hU : |spinLevel 1 κ| ≤ 3263 / 5000 := level_le_at 1 (K := 14) h0 hb hK (by norm_num) (by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hsq : spinLevel 1 κ ^ 2 ≤ 10647169 / 25000000 :=
    calc spinLevel 1 κ ^ 2 = |spinLevel 1 κ| ^ 2 := (sq_abs _).symm
      _ ≤ (3263 / 5000 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
      _ = 10647169 / 25000000 := by norm_num
  have hKa : 2 * (1947 / 1000 : ℝ) ≤ (((14 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have hL : (663 / 2000 : ℝ) ≤ spinLevel 2 (1947 / 1000) :=
    level_ge_at 2 (K := 14) (by norm_num) hKa (by norm_num) (by
      norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  have hL' : (663 / 2000 : ℝ) ≤ spinLevel 2 κ := hL.trans (spinLevel_mono 2 (by norm_num) ha)
  linarith [hsq, hL']

/-- **The floor of the variance of the character under a tilt at the unit.** For every coupling
`κ` from `0` to `1.95568`: `0.29 ≤ 1 + 3 ℓ₂(κ) − 4 ℓ₁(κ)²`. -/
theorem tilt_variance_floor {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 195568 / 100000) :
    29 / 100 ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  rcases le_total κ (241 / 250) with h1 | h1
  · exact seg_1 h0 h1
  rcases le_total κ (163 / 125) with h2 | h2
  · exact seg_2 h1 h2
  rcases le_total κ (38 / 25) with h3 | h3
  · exact seg_3 h2 h3
  rcases le_total κ (833 / 500) with h4 | h4
  · exact seg_4 h3 h4
  rcases le_total κ (883 / 500) with h5 | h5
  · exact seg_5 h4 h5
  rcases le_total κ (917 / 500) with h6 | h6
  · exact seg_6 h5 h6
  rcases le_total κ (1881 / 1000) with h7 | h7
  · exact seg_7 h6 h7
  rcases le_total κ (239 / 125) with h8 | h8
  · exact seg_8 h7 h8
  rcases le_total κ (1933 / 1000) with h9 | h9
  · exact seg_9 h8 h9
  rcases le_total κ (1947 / 1000) with h10 | h10
  · exact seg_10 h9 h10
  exact seg_11 h10 (le_trans h (by norm_num))

end Levels

/-! ## Section 2. The mean over one link is exact -/

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The integral over one link of the character of a spin of a square against the weight of
the slice.** There are `r` in `[0, 4]` and a group element `g`, the same for every spin. -/
theorem su2_one_link_spin (hM : ∀ a, 2 ∣ M a) (β : ℝ) (p : Plaquette3D M) (i : Fin 4)
    (V : Link3D M → SU2Group) :
    ∃ (r : ℝ) (g : SU2Group), 0 ≤ r ∧ r ≤ 4 ∧ ∀ m : ℕ,
      listInt SU2Group [plaqLinks3D p i]
          (fun V ↦ spinChar m (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V) V =
        restW (wilsonP χ β) {plaqLinks3D p i} V *
          (spinLevel m (β * r) * tiltZ χ (β * r) * spinChar m g) := by
  obtain ⟨r, u, hr0, hr, htilt⟩ := su2_exists_tilt_of_squares hM β (plaqLinks3D p i)
    (starSet (plaqLinks3D p i)) (fun q hq ↦ mem_starSet.mp hq) V
  have hcard : ((starSet (plaqLinks3D p i)).card : ℝ) ≤ 4 := by
    exact_mod_cast card_starSet_le (plaqLinks3D p i)
  refine ⟨r, word4 (Function.update (tupOf p V) i u⁻¹), hr0, hr.trans hcard, fun m ↦ ?_⟩
  have hhol : ∀ y : SU2Group, plaquetteHolonomy3D (Function.update V (plaqLinks3D p i) y) p =
      word4 (Function.update (tupOf p V) i y) := fun y ↦ by
    have h1 := update_tupField hM p V (tupOf p V) i y
    rw [tupField_tupOf hM p V] at h1
    rw [h1, hol_tupField hM]
  have hpt : ∀ y : SU2Group,
      spinChar m (plaquetteHolonomy3D (Function.update V (plaqLinks3D p i) y) p) *
          spatW SU2Group (wilsonP χ β) (Function.update V (plaqLinks3D p i) y) =
        restW (wilsonP χ β) {plaqLinks3D p i} V *
          (Real.exp (β * r * χ (y * u)) *
            spinChar m (word4 (Function.update (tupOf p V) i y))) := fun y ↦ by
    rw [hhol y, spatW_update_eq SU2Group hM, starW, htilt y]
    ring
  change ∫ y, spinChar m (plaquetteHolonomy3D (Function.update V (plaqLinks3D p i) y) p) *
      spatW SU2Group (wilsonP χ β) (Function.update V (plaqLinks3D p i) y)
      ∂(probHaar SU2Group) = _
  simp only [hpt]
  rw [integral_const_mul, word4_tilted]

/-- **The mean over one link of the character of a spin of a square, the other links given.** -/
theorem su2_one_link_condList_spin (hM : ∀ a, 2 ∣ M a) (β : ℝ) (p : Plaquette3D M)
    (i : Fin 4) (V : Link3D M → SU2Group) :
    ∃ (r : ℝ) (g : SU2Group), 0 ≤ r ∧ r ≤ 4 ∧ ∀ m : ℕ,
      condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
          (fun V ↦ spinChar m (plaquetteHolonomy3D V p)) V =
        spinLevel m (β * r) * spinChar m g := by
  obtain ⟨r, g, hr0, hr4, h⟩ := su2_one_link_spin hM β p i V
  refine ⟨r, g, hr0, hr4, fun m ↦ ?_⟩
  have h0 := h 0
  simp only [spinChar_zero, one_mul, mul_one, spinLevel_zero] at h0
  have hR : 0 < restW (wilsonP χ β) {plaqLinks3D p i} V := by
    unfold restW
    exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hZ : 0 < tiltZ χ (β * r) := tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) _
  unfold condList
  rw [h m, h0]
  field_simp

/-- **The first two moments of the character of a square over one of its links, the other
links given.** With `r` in `[0, 4]` and `c` in `[−2, 2]`: the mean is `ℓ₁(β r) c` and the second
moment is `1 + ℓ₂(β r) (c² − 1)`. -/
theorem su2_one_link_moments (hM : ∀ a, 2 ∣ M a) (β : ℝ) (p : Plaquette3D M) (i : Fin 4)
    (V : Link3D M → SU2Group) :
    ∃ (r c : ℝ), 0 ≤ r ∧ r ≤ 4 ∧ |c| ≤ 2 ∧
      condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V =
        spinLevel 1 (β * r) * c ∧
      condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V =
        1 + spinLevel 2 (β * r) * (c ^ 2 - 1) := by
  obtain ⟨r, g, hr0, hr4, h⟩ := su2_one_link_condList_spin hM β p i V
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hWp : ∀ V : Link3D M → SU2Group, 0 < spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hsq : ∀ g : SU2Group, χ g ^ 2 = spinChar 2 g + 1 := fun g ↦ by
    have h := charPlaq_mul_spinChar 0 g
    simp only [zero_add, spinChar_one, spinChar_zero] at h
    rw [sq, h]
  refine ⟨r, χ g, hr0, hr4, su2_abs_charPlaq_le_two g, ?_, ?_⟩
  · have e1 : (fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p)) =
        fun V ↦ spinChar 1 (plaquetteHolonomy3D V p) :=
      funext fun V ↦ (spinChar_one _).symm
    rw [e1, h 1, spinChar_one]
  · have hc2 : Continuous fun V : Link3D M → SU2Group ↦
        spinChar 2 (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V :=
      ((continuous_spinChar 2).comp (continuous_plaquetteHolonomy3D SU2Group p)).mul hW
    have hD : 0 < listInt SU2Group [plaqLinks3D p i]
        (fun V ↦ spatW SU2Group (wilsonP χ β) V) V :=
      listInt_pos SU2Group _ hW hWp V
    have hfun : (fun V : Link3D M → SU2Group ↦
        χ (plaquetteHolonomy3D V p) ^ 2 * spatW SU2Group (wilsonP χ β) V) =
        fun V ↦ spinChar 2 (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V +
          spatW SU2Group (wilsonP χ β) V :=
      funext fun V ↦ by rw [hsq]; ring
    have h2 : listInt SU2Group [plaqLinks3D p i]
          (fun V ↦ spinChar 2 (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V) V /
        listInt SU2Group [plaqLinks3D p i]
          (fun V ↦ spatW SU2Group (wilsonP χ β) V) V =
        spinLevel 2 (β * r) * spinChar 2 g := h 2
    have hg : spinChar 2 g = χ g ^ 2 - 1 := by rw [hsq g]; ring
    unfold condList
    rw [hfun, listInt_add SU2Group _ hc2 hW V, add_div, div_self hD.ne', h2, hg]
    ring

/-! ## Section 3. The variance over one link, and the variance of the mean over one link -/

/-- **The variance of the character of a square over one of its links, the other links given,
on the window of the second rung**: at least `0.29` at every field. -/
theorem su2_one_link_variance_ge_second (hM : ∀ a, 2 ∣ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    (i : Fin 4) (V : Link3D M → SU2Group) :
    29 / 100 ≤
      condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V -
      (condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V) ^ 2 := by
  obtain ⟨r, c, hr0, hr4, hc, h1, h2⟩ := su2_one_link_moments hM β p i V
  have hβ : (0 : ℝ) ≤ β := by linarith
  have hκ0 : 0 ≤ β * r := mul_nonneg hβ hr0
  have hκ : β * r ≤ 195568 / 100000 := by nlinarith
  have hfloor := tilt_variance_floor hκ0 hκ
  have hl2 : spinLevel 2 (β * r) ≤ 3345 / 10000 :=
    (le_abs_self _).trans (level_four_second_le hκ0 hκ).2
  have hc2 : c ^ 2 ≤ 4 :=
    calc c ^ 2 = |c| ^ 2 := (sq_abs _).symm
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
      _ = 4 := by norm_num
  have hA : 0 ≤ (1 - c ^ 2 / 4) * (1 - spinLevel 2 (β * r) - 29 / 100) :=
    mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ c ^ 2 / 4 *
      (1 + 3 * spinLevel 2 (β * r) - 4 * spinLevel 1 (β * r) ^ 2 - 29 / 100) :=
    mul_nonneg (by positivity) (by linarith)
  rw [h1, h2]
  calc (29 : ℝ) / 100 ≤ 29 / 100 + ((1 - c ^ 2 / 4) * (1 - spinLevel 2 (β * r) - 29 / 100) +
        c ^ 2 / 4 *
          (1 + 3 * spinLevel 2 (β * r) - 4 * spinLevel 1 (β * r) ^ 2 - 29 / 100)) := by
        linarith
    _ = 1 + spinLevel 2 (β * r) * (c ^ 2 - 1) - (spinLevel 1 (β * r) * c) ^ 2 := by ring

/-- **The variance under the weight of the slice of the mean of the character of a square over
one of its links, on the window of the second rung**: at most `0.66067 q²`. -/
theorem su2_one_link_mean_variance_le_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) (i : Fin 4) :
    (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ^ 2 *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      66067 / 100000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hW0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun q _ ↦ (hpos _ _).le
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := integral_nonneg hW0
  have hX1 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hX2 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) ^ 2 :=
    hX1.pow 2
  have hC1 := continuous_condList SU2Group hw hpos [plaqLinks3D p i] hX1
  have hC2 := continuous_condList SU2Group hw hpos [plaqLinks3D p i] hX2
  have t1 := integral_condList SU2Group hw hpos [plaqLinks3D p i] hX1
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  have t2 := integral_condList SU2Group hw hpos [plaqLinks3D p i] hX2
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at t1 t2
  have iA : Integrable (fun V : Link3D M → SU2Group ↦
      condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ^ 2 *
        spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    ((hC1.pow 2).mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ia : Integrable (fun V : Link3D M → SU2Group ↦
      condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V *
        spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    (hC2.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ib : Integrable (fun V : Link3D M → SU2Group ↦
      29 / 100 * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    (continuous_const.mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ V : Link3D M → SU2Group,
      condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ^ 2 *
          spatW SU2Group (wilsonP χ β) V ≤
        condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V *
          spatW SU2Group (wilsonP χ β) V -
        29 / 100 * spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    have h := su2_one_link_variance_ge_second hM hβ1 hβ2 p i V
    nlinarith [mul_le_mul_of_nonneg_right h (hW0 V)]
  have hA : ∫ V, condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ^ 2 *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) -
        29 / 100 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    calc ∫ V, condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
              (fun V ↦ χ (plaquetteHolonomy3D V p)) V ^ 2 *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)
        ≤ ∫ V, (condList SU2Group (wilsonP χ β) [plaqLinks3D p i]
              (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V *
            spatW SU2Group (wilsonP χ β) V -
          29 / 100 * spatW SU2Group (wilsonP χ β) V) ∂(sliceHaar3D SU2Group M) :=
          integral_mono iA (ia.sub ib) hpt
      _ = ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
          29 / 100 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
          rw [integral_sub ia ib, integral_const_mul, ← t2]
  have hvar := su2_square_variance_le_sharp_second hM hM3 hβ1 hβ2 p
  rw [← t1]
  nlinarith [mul_le_mul_of_nonneg_left hA hq, hvar]

/-! ## Section 4. Two squares, the second with one free link -/

/-- **Two squares, the second with a link the mean of the first over three links does not read,
on the window of the second rung.** For a link `j` of `p` and a link `i'` of `p'` that is no
link of `p` and such that no square at it holds one of the three other links of `p`:
`|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 0.34145 · 0.8129 q²`. -/
theorem su2_abs_cov_squares_one_free_link_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M)
    (j i' : Fin 4) (h1 : ∀ k, plaqLinks3D p k ≠ plaqLinks3D p' i')
    (h2 : ∀ i : Fin 4, i ≠ j → ∀ q ∈ starSet (plaqLinks3D p' i'), ∀ k,
      plaqLinks3D q k ≠ plaqLinks3D p i) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      34145 / 100000 * (8129 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hWp : ∀ V : Link3D M → SU2Group, 0 < spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hXp : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hX' : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p') :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p')
  have hHc := continuous_condList SU2Group hw hpos [plaqLinks3D p' i'] hX'
  have hHfree : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      condList SU2Group (wilsonP χ β) [plaqLinks3D p' i']
          (fun V ↦ χ (plaquetteHolonomy3D V p')) (Function.update V (plaqLinks3D p i) x) =
        condList SU2Group (wilsonP χ β) [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V := by
    intro i hi V x
    have hfar : FarFromSome p' [i'] (plaqLinks3D p i) :=
      ⟨fun k ↦ h2 i hi p' (mem_starSet_self p' i') k, fun i'' hi'' q hq k ↦ by
        rw [List.mem_singleton.mp hi''] at hq
        exact h2 i hi q (mem_outerSet.mp hq).2 k⟩
    exact condList_some_update_of_far hM3 hpos p' [i'] (χ) hfar V x
  have hpfree : ∀ e ∈ [plaqLinks3D p' i'], ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      χ (plaquetteHolonomy3D (Function.update V e x) p) = χ (plaquetteHolonomy3D V p) := by
    intro e he V x
    rw [List.mem_singleton.mp he, plaquetteHolonomy3D_eq_plaqLinks3D,
      plaquetteHolonomy3D_eq_plaqLinks3D, Function.update_of_ne (h1 0),
      Function.update_of_ne (h1 1), Function.update_of_ne (h1 2),
      Function.update_of_ne (h1 3)]
  have ta := integral_condList SU2Group hw hpos [plaqLinks3D p' i'] hX'
    (Φ := fun V ↦ χ (plaquetteHolonomy3D V p)) hXp hpfree
  have tb := integral_condList SU2Group hw hpos [plaqLinks3D p' i'] hX'
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at tb
  have e1 : ∀ V : Link3D M → SU2Group,
      χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V =
        χ (plaquetteHolonomy3D V p') * χ (plaquetteHolonomy3D V p) *
          spatW SU2Group (wilsonP χ β) V :=
    fun V ↦ by ring
  have e2 : ∀ V : Link3D M → SU2Group,
      χ (plaquetteHolonomy3D V p) *
          condList SU2Group (wilsonP χ β) [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V *
          spatW SU2Group (wilsonP χ β) V =
        condList SU2Group (wilsonP χ β) [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V *
          χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V := fun V ↦ by ring
  have hpeel := su2_abs_cov_square_one_link_le_second hM hM3 hβ1 hβ2 p j
    (F := fun _ ↦ 1)
    (H := fun V ↦ condList SU2Group (wilsonP χ β) [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V)
    continuous_const hHc (fun _ _ _ _ ↦ rfl) hHfree
  simp only [mul_one, one_mul, sub_self, abs_zero, mul_zero, add_zero, e2] at hpeel
  have hG := wint_abs_centred_le hW hWp hHc (σ := 8129 / 10000) (v := 66067 / 100000)
    (by norm_num) (by norm_num) (su2_one_link_mean_variance_le_second hM hM3 hβ1 hβ2 p' i')
  simp only [e1]
  rw [ta, tb]
  calc _ ≤ 34145 / 100000 * ∫ V, |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          condList SU2Group (wilsonP χ β) [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V -
        ∫ V, condList SU2Group (wilsonP χ β) [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := hpeel
    _ ≤ 34145 / 100000 * (8129 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) :=
      mul_le_mul_of_nonneg_left hG (by norm_num)
    _ = 34145 / 100000 * (8129 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by ring

end

end Aperanton.OneLinkMeanOfASquareAtTheSecondWindow4D
