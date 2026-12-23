/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SliceRulesOfTheWalksAndOfTheSquaresOfSU2OnTheWindowOfTheSecondRung4D
import Aperanton.CovarianceOfTwoFarSquaresOfTheSliceFromTheRangesOfTheirConditionalMeans4D

/-!
# The covariance of two squares of SU(2) that share a link, on the window of the second rung

Namespace `Aperanton.SquaresThatShareALinkAtTheSecondWindow4D`.

## The statement it supplies
For SU(2) at Wilson's weight with `0.48890 ≤ β ≤ 0.48892` on a slice of even sides at least
three, with `q` the integral of the weight of the slice and `⟨f⟩` the integral of `f` against
it:

* `three_core_second`, `su2_three_links_mean_bounds_second`: the mean of the character of a
  square over three of its links, all other links given, lies in `[0.071, 0.7539]`, and the
  mean of its square in `[0.8741, 1.2821]` (root 2012 holds these on the window of the first
  rung with `[0.1631, 0.4687]` and `[0.9929, 1.1070]`).
* `su2_integral_three_links_sub_le_second`, `su2_integral_square_sub_le_of_free_off_one_second`:
  for a continuous `Φ` that depends on at most one link of `p`, the integral of
  `(χ_p − 0.41245) Φ` against the weight is at most `0.34145` times the integral of `|Φ|`.
* `su2_abs_cov_square_one_link_le_second`: the covariance of a product with a square, for
  factors that may hold one link of the square.
* `wint_pos`, `wint_abs_centred_le`: the integral of a positive weight is positive; the mean
  of the absolute value of a centred function from its variance.
* `su2_abs_cov_squares_sharing_a_link_second`: THE PAIRS THAT SHARE A LINK. For two different
  squares `p`, `p'` with a common link:
  `|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 0.34145 · 1.0618 q²`.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the sides of the slice are even and at least three.

## The field it works towards
The hypothesis `h` of `su2_second_rung_from_tenth_of_centred` and `hν` of
`su2_second_rung_from_tenth_of_three_quarters`: the sums over pairs of the squares of the
covariances of the characters of the closed walks of four links under the weight of the slice;
this is the bound of the entries of two squares with a common link.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SquaresThatShareALinkAtTheSecondWindow4D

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
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.SomeLinksOfASquare4D
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf othersOf_spec mem_othersOf)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D
open Aperanton.SliceRulesAtTheSecondWindow4D (su2_square_variance_le_second)
open Aperanton.CovarianceWithASquarePeeled4D (abs_cov_peel)
open Aperanton.CovarianceOfTwoFarSquares4D (wint_sub_const)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The two ratios for three links -/

section Core

set_option maxHeartbeats 1600000 in
-- five linear inequalities, each over some sixty hypotheses
/-- **The two ratios for three links on the window of the second rung.** With `t 0 = 1`, the
sizes of `t 1`, …, `t 9` under the third powers of the levels and the remainders under the
Taylor remainder: the denominator is positive, the ratio of the first moment lies in
`[0.071, 0.7539]` and the ratio of the second in `[0.8741, 1.2821]`. -/
theorem three_core_second {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht1 : |t 1| ≤ 352324458695 / 1000000000000)
    (ht2 : |t 2| ≤ 39282579879 / 1000000000000)
    (ht3 : |t 3| ≤ 1936721771 / 1000000000000)
    (ht4 : |t 4| ≤ 50150909 / 1000000000000)
    (ht5 : |t 5| ≤ 762671 / 1000000000000)
    (ht6 : |t 6| ≤ 7407 / 1000000000000)
    (ht7 : |t 7| ≤ 51 / 1000000000000)
    (ht8 : |t 8| ≤ 1 / 1000000000000)
    (ht9 : |t 9| ≤ 1 / 1000000000000)
    {e0 e1 e2 : ℝ} (he0 : |e0| ≤ 414622 / 10000000000) (he1 : |e1| ≤ 2 * (414622 / 10000000000))
    (he2 : |e2| ≤ 4 * (414622 / 10000000000)) :
    0 < ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0 ∧
    710 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ≤
      7539 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ∧
    8741 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ∧
    ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ≤
      12821 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) := by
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
  have a_mu_1 : (shiftPoly 8 1 1 β - 7539 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      8523732011 / 10000000000 * (352324458695 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u11, l11, u01, l01],
        by linarith only [u11, l11, u01, l01]⟩) ht1
  have a_ml_1 : (710 / 10000 * shiftPoly 8 0 1 β - shiftPoly 8 1 1 β) * t 1 ≤
      12136513321 / 10000000000 * (352324458695 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u11, l11, u01, l01],
        by linarith only [u11, l11, u01, l01]⟩) ht1
  have a_su_1 : (shiftPoly 8 2 1 β - 12821 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      4002730131 / 10000000000 * (352324458695 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u01, l01],
        by linarith only [u21, l21, u01, l01]⟩) ht1
  have a_sl_1 : (8741 / 10000 * shiftPoly 8 0 1 β - shiftPoly 8 2 1 β) * t 1 ≤
      6161193704 / 10000000000 * (352324458695 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u01, l01],
        by linarith only [u21, l21, u01, l01]⟩) ht1
  have a_mu_2 : (shiftPoly 8 1 2 β - 7539 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      4538763414 / 10000000000 * (39282579879 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u12, l12, u02, l02],
        by linarith only [u12, l12, u02, l02]⟩) ht2
  have a_ml_2 : (710 / 10000 * shiftPoly 8 0 2 β - shiftPoly 8 1 2 β) * t 2 ≤
      5404843250 / 10000000000 * (39282579879 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u12, l12, u02, l02],
        by linarith only [u12, l12, u02, l02]⟩) ht2
  have a_su_2 : (shiftPoly 8 2 2 β - 12821 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      12179225704 / 10000000000 * (39282579879 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u22, l22, u02, l02],
        by linarith only [u22, l22, u02, l02]⟩) ht2
  have a_sl_2 : (8741 / 10000 * shiftPoly 8 0 2 β - shiftPoly 8 2 2 β) * t 2 ≤
      12696666871 / 10000000000 * (39282579879 / 1000000000000) :=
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

/-! ## Section 2. The mean of a square over three of its links -/

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The mean of the character of a square over three of its links.** For SU(2) at Wilson's weight
with `0.48890 ≤ β ≤ 0.48892` on a slice of even sides at least three: for every square `p`, every
list `is` of three different places and every field, the mean of the character of the holonomy of
`p` over the links at those places, all other links given, lies in `[0.071, 0.7539]`, and
the mean of its square lies in `[0.8741, 1.2821]`. -/
theorem su2_three_links_mean_bounds_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    (V : Link3D M → SU2Group) {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3) :
    710 / 10000 ≤ condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ∧
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V ≤ 7539 / 10000 ∧
      8741 / 10000 ≤ condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ∧
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ≤ 12821 / 10000 := by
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
      (∀ κ : ℝ, 0 ≤ κ → κ ≤ 146676 / 100000 → |spinLevel m κ| ≤ ρ) →
      |t m| ≤ ((m : ℝ) + 1) * ρ ^ 3 := by
    intro m ρ h
    have h' := htb m ρ fun κ hκ0 hκ3 ↦ h κ hκ0 (by linarith)
    rw [hlen] at h'
    exact h'
  have ht1 : |t 1| ≤ 352324458695 / 1000000000000 :=
    (hprod 1 (56058 / 100000) fun κ hκ0 hκ1 ↦
      (level_second_le hκ0 hκ1).1).trans (by norm_num)
  have ht2 : |t 2| ≤ 39282579879 / 1000000000000 :=
    (hprod 2 (23570 / 100000) fun κ hκ0 hκ1 ↦
      (level_second_le hκ0 hκ1).2.1).trans (by norm_num)
  have ht3 : |t 3| ≤ 1936721771 / 1000000000000 :=
    (hprod 3 (78524 / 1000000) fun κ hκ0 hκ1 ↦
      (level_second_le hκ0 hκ1).2.2.1).trans (by norm_num)
  have ht4 : |t 4| ≤ 50150909 / 1000000000000 :=
    (hprod 4 (21566 / 1000000) fun κ hκ0 hκ1 ↦
      (level_second_le hκ0 hκ1).2.2.2.1).trans (by norm_num)
  have ht5 : |t 5| ≤ 762671 / 1000000000000 :=
    (hprod 5 (5028 / 1000000) fun κ hκ0 hκ1 ↦
      (level_second_le hκ0 hκ1).2.2.2.2.1).trans (by norm_num)
  have ht6 : |t 6| ≤ 7407 / 1000000000000 :=
    (hprod 6 (1019 / 1000000) fun κ hκ0 hκ1 ↦
      (level_second_le hκ0 hκ1).2.2.2.2.2.1).trans (by norm_num)
  have ht7 : |t 7| ≤ 51 / 1000000000000 :=
    (hprod 7 (185 / 1000000) fun κ hκ0 hκ1 ↦
      (level_second_le hκ0 hκ1).2.2.2.2.2.2.1).trans (by norm_num)
  have ht8 : |t 8| ≤ 1 / 1000000000000 :=
    (hprod 8 (33 / 1000000) fun κ hκ0 hκ1 ↦
      (level_second_le hκ0 hκ1).2.2.2.2.2.2.2.1).trans (by norm_num)
  have ht9 : |t 9| ≤ 1 / 1000000000000 :=
    (hprod 9 (8 / 1000000) fun κ hκ0 hκ1 ↦
      (level_second_le hκ0 hκ1).2.2.2.2.2.2.2.2).trans (by norm_num)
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
    three_core_second hβ1 hβ2 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 he0' he1' he2'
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
depend on the links of `p` at three different places, the integral of `(χ_p − 0.41245) Φ` against
the weight of the slice is at most `0.34145` times the integral of `|Φ|`. -/
theorem su2_integral_three_links_sub_le_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ someLinks p is, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    |∫ V, (χ (plaquetteHolonomy3D V p) - 41245 / 100000) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M)| ≤
      34145 / 100000 *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hX1 : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  refine abs_integral_sub_mul_free_le SU2Group hw hpos (someLinks p is) hX1 hΦc hΦ fun V ↦ ?_
  obtain ⟨b1, b2, _, _⟩ := su2_three_links_mean_bounds_second hM hM3 hβ1 hβ2 p V hnd hlen
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The first two moments of a square against a non-negative function free of three of its
links**, with `I` the integral of `Φ` against the weight of the slice: the integral of `χ_p Φ`
lies in `[0.071 I, 0.7539 I]` and the integral of `χ_p² Φ` in `[0.8741 I, 1.2821 I]`. -/
theorem su2_integral_three_links_moments_le_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ someLinks p is, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    710 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        ∫ V, χ (plaquetteHolonomy3D V p) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      ∫ V, χ (plaquetteHolonomy3D V p) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        7539 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      8741 / 10000 * ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ∧
      ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        12821 / 10000 *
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
    (lo := 710 / 10000) (hi := 7539 / 10000) fun V ↦
    ⟨(su2_three_links_mean_bounds_second hM hM3 hβ1 hβ2 p V hnd hlen).1,
      (su2_three_links_mean_bounds_second hM hM3 hβ1 hβ2 p V hnd hlen).2.1⟩
  have k2 := integral_mul_free_mem_Icc SU2Group hw hpos (someLinks p is) hX2 hΦc hΦ hΦ0
    (lo := 8741 / 10000) (hi := 12821 / 10000) fun V ↦
    ⟨(su2_three_links_mean_bounds_second hM hM3 hβ1 hβ2 p V hnd hlen).2.2.1,
      (su2_three_links_mean_bounds_second hM hM3 hβ1 hβ2 p V hnd hlen).2.2.2⟩
  exact ⟨k1.1, k1.2, k2.1, k2.2⟩

/-- **A square against a function that depends on at most one of its links.** For a continuous
`Φ` that does not depend on the links of `p` at the places other than `j`, the integral of
`(χ_p − 0.41245) Φ` against the weight of the slice is at most `0.34145` times the integral of
`|Φ|`. -/
theorem su2_integral_square_sub_le_of_free_off_one_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    (j : Fin 4) {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V (plaqLinks3D p i) x) = Φ V) :
    |∫ V, (χ (plaquetteHolonomy3D V p) - 41245 / 100000) * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      34145 / 100000 *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  obtain ⟨hnd, hlen⟩ := othersOf_spec j
  refine su2_integral_three_links_sub_le_second hM hM3 hβ1 hβ2 p hnd hlen hΦc fun e he V x ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_someLinks.mp he
  exact hΦ i ((mem_othersOf i j).mp hi) V x

/-! ## Section 3. The covariance of a product with a square that may share one link -/

/-- **The covariance of a product with a square, for factors that may hold one link of the
square, on the window of the second rung**: for `F`, `H` free of the links of `p` at the places
other than `j`,
`|q ⟨χ_p F H⟩ − ⟨χ_p F⟩ ⟨H⟩| ≤ 0.34145 ⟨|F (q H − ⟨H⟩)|⟩ + 0.41245 |q ⟨F H⟩ − ⟨F⟩ ⟨H⟩|`. -/
theorem su2_abs_cov_square_one_link_le_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    (j : Fin 4) {F H : (Link3D M → SU2Group) → ℝ} (hFc : Continuous F) (hHc : Continuous H)
    (hF : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      F (Function.update V (plaqLinks3D p i) x) = F V)
    (hH : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V (plaqLinks3D p i) x) = H V) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * F V * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * F V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      34145 / 100000 *
          ∫ V, |F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
              ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))| *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        41245 / 100000 *
          |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
              ∫ V, F V * H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
            (∫ V, F V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
              ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hΨc : Continuous fun V : Link3D M → SU2Group ↦
      F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
        ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
    hFc.mul ((continuous_const.mul hHc).sub continuous_const)
  have h := abs_cov_peel SU2Group hw hX hFc hHc (c := 41245 / 100000) (ω := 34145 / 100000)
    (su2_integral_square_sub_le_of_free_off_one_second hM hM3 hβ1 hβ2 p j hΨc
      fun i hi V x ↦ by simp only [hF i hi V x, hH i hi V x])
  have hc : |(41245 / 100000 : ℝ)| = 41245 / 100000 := abs_of_pos (by norm_num)
  rw [hc] at h
  exact h

/-! ## Section 4. The mean of the absolute value of a centred function -/

/-- The integral of a continuous positive function against the law of the slice is positive. -/
theorem wint_pos {W : (Link3D M → SU2Group) → ℝ} (hW : Continuous W) (hWp : ∀ V, 0 < W V) :
    0 < ∫ V, W V ∂(sliceHaar3D SU2Group M) := by
  have hi : Integrable W (sliceHaar3D SU2Group M) :=
    hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Function.support W = Set.univ := Set.eq_univ_of_forall fun V ↦ (hWp V).ne'
  rw [integral_pos_iff_support_of_nonneg (fun V ↦ (hWp V).le) hi, hs, measure_univ]
  exact zero_lt_one

/-- **The mean of the absolute value of a centred function from its variance.** With `q` the
integral of a positive weight `W` and `⟨f⟩` the integral of `f` against it: if
`q ⟨X²⟩ − ⟨X⟩² ≤ v q²` and `v ≤ σ²`, then `⟨|q X − ⟨X⟩|⟩ ≤ σ q²`. -/
theorem wint_abs_centred_le {W X : (Link3D M → SU2Group) → ℝ} (hW : Continuous W)
    (hWp : ∀ V, 0 < W V) (hX : Continuous X) {σ v : ℝ} (hσ : 0 < σ) (hv : v ≤ σ ^ 2)
    (hvar : (∫ V, W V ∂(sliceHaar3D SU2Group M)) *
        ∫ V, X V ^ 2 * W V ∂(sliceHaar3D SU2Group M) -
        (∫ V, X V * W V ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      v * (∫ V, W V ∂(sliceHaar3D SU2Group M)) ^ 2) :
    ∫ V, |(∫ V, W V ∂(sliceHaar3D SU2Group M)) * X V -
          ∫ V, X V * W V ∂(sliceHaar3D SU2Group M)| * W V ∂(sliceHaar3D SU2Group M) ≤
      σ * (∫ V, W V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hq := wint_pos hW hWp
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ∫ V, W V ∂(sliceHaar3D SU2Group M) := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = ∫ V, X V * W V ∂(sliceHaar3D SU2Group M) := ⟨_, rfl⟩
  rw [← hqdef, ← hmdef] at hvar ⊢
  rw [← hqdef] at hq
  have hgc : Continuous fun V : Link3D M → SU2Group ↦ q * X V - m :=
    (continuous_const.mul hX).sub continuous_const
  -- the second moment of the centred function
  have h2 : ∫ V, (q * X V - m) ^ 2 * W V ∂(sliceHaar3D SU2Group M) =
      q * (q * ∫ V, X V ^ 2 * W V ∂(sliceHaar3D SU2Group M) - m ^ 2) := by
    have i1 : Integrable (fun V : Link3D M → SU2Group ↦ q ^ 2 * (X V ^ 2 * W V))
        (sliceHaar3D SU2Group M) :=
      (continuous_const.mul ((hX.pow 2).mul hW)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun V : Link3D M → SU2Group ↦ 2 * q * m * (X V * W V))
        (sliceHaar3D SU2Group M) :=
      (continuous_const.mul (hX.mul hW)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have i3 : Integrable (fun V : Link3D M → SU2Group ↦ m ^ 2 * W V)
        (sliceHaar3D SU2Group M) :=
      (continuous_const.mul hW).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have e : ∫ V, (q * X V - m) ^ 2 * W V ∂(sliceHaar3D SU2Group M) =
        ∫ V, (q ^ 2 * (X V ^ 2 * W V) - 2 * q * m * (X V * W V)) + m ^ 2 * W V
          ∂(sliceHaar3D SU2Group M) :=
      integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
        change (q * X V - m) ^ 2 * W V =
          (q ^ 2 * (X V ^ 2 * W V) - 2 * q * m * (X V * W V)) + m ^ 2 * W V
        ring)
    have i12 : Integrable (fun V : Link3D M → SU2Group ↦
        q ^ 2 * (X V ^ 2 * W V) - 2 * q * m * (X V * W V)) (sliceHaar3D SU2Group M) :=
      ((continuous_const.mul ((hX.pow 2).mul hW)).sub
        (continuous_const.mul (hX.mul hW))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [e, integral_add i12 i3, integral_sub i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul, ← hqdef, ← hmdef]
    ring
  -- the pointwise inequality, integrated
  have i4 : Integrable (fun V : Link3D M → SU2Group ↦ 2 * σ * q * (|q * X V - m| * W V))
      (sliceHaar3D SU2Group M) :=
    (continuous_const.mul (hgc.abs.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i5 : Integrable (fun V : Link3D M → SU2Group ↦
      (σ * q) ^ 2 * W V + (q * X V - m) ^ 2 * W V) (sliceHaar3D SU2Group M) :=
    ((continuous_const.mul hW).add ((hgc.pow 2).mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i6 : Integrable (fun V : Link3D M → SU2Group ↦ (σ * q) ^ 2 * W V)
      (sliceHaar3D SU2Group M) :=
    (continuous_const.mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i7 : Integrable (fun V : Link3D M → SU2Group ↦ (q * X V - m) ^ 2 * W V)
      (sliceHaar3D SU2Group M) :=
    ((hgc.pow 2).mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ V : Link3D M → SU2Group, 2 * σ * q * (|q * X V - m| * W V) ≤
      (σ * q) ^ 2 * W V + (q * X V - m) ^ 2 * W V := fun V ↦ by
    have hsq : 2 * (σ * q) * |q * X V - m| ≤ (σ * q) ^ 2 + (q * X V - m) ^ 2 := by
      nlinarith [sq_nonneg (σ * q - |q * X V - m|), sq_abs (q * X V - m)]
    nlinarith [mul_le_mul_of_nonneg_right hsq (hWp V).le]
  have hint := integral_mono i4 i5 hpt
  rw [integral_const_mul, integral_add i6 i7, integral_const_mul, ← hqdef, h2] at hint
  -- hint : 2 σ q G ≤ (σ q)² q + q (q ⟨X²⟩ − m²)
  have hG : 2 * σ * q * ∫ V, |q * X V - m| * W V ∂(sliceHaar3D SU2Group M) ≤
      2 * σ * q * (σ * q ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hvar hq.le, mul_le_mul_of_nonneg_right hv
      (mul_nonneg hq.le (mul_nonneg hq.le hq.le)), mul_pos hq (mul_pos hq hq)]
  exact le_of_mul_le_mul_left hG (mul_pos (mul_pos two_pos hσ) hq)

/-! ## Section 5. Two squares that share a link -/

/-- **The covariance of the characters of two squares that share a link, on the window of the
second rung.** For two different squares `p`, `p'` of which `p'` holds the link of `p` at the
place `j`: `|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 0.34145 · 1.0618 q²`. -/
theorem su2_abs_cov_squares_sharing_a_link_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) {p p' : Plaquette3D M}
    (hpp : p' ≠ p) {j : Fin 4} (hj : p' ∈ starSet (plaqLinks3D p j)) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      34145 / 100000 * (10618 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hWp : ∀ V : Link3D M → SU2Group, 0 < spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hX' : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p') :=
    (continuous_charPlaq SU2Group su2FundRep).comp
      (continuous_plaquetteHolonomy3D SU2Group p')
  have hfree : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      χ (plaquetteHolonomy3D (Function.update V (plaqLinks3D p i) x) p') =
        χ (plaquetteHolonomy3D V p') := by
    intro i hi V x
    have hno : p' ∉ starSet (plaqLinks3D p i) := not_mem_starSet_of_ne hM3 hpp (Ne.symm hi) hj
    have hne : ∀ k, plaqLinks3D p' k ≠ plaqLinks3D p i := fun k hk ↦
      hno (mem_starSet.mpr ⟨k, hk⟩)
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (hne 0), Function.update_of_ne (hne 1),
      Function.update_of_ne (hne 2), Function.update_of_ne (hne 3)]
  have hpeel := su2_abs_cov_square_one_link_le_second hM hM3 hβ1 hβ2 p j
    (F := fun _ ↦ 1) (H := fun V ↦ χ (plaquetteHolonomy3D V p')) continuous_const hX'
    (fun _ _ _ _ ↦ rfl) hfree
  simp only [mul_one, one_mul, sub_self, abs_zero, mul_zero, add_zero] at hpeel
  have hG := wint_abs_centred_le hW hWp hX' (σ := 10618 / 10000) (v := 11274 / 10000)
    (by norm_num) (by norm_num) (su2_square_variance_le_second hM hM3 hβ1 hβ2 p')
  calc _ ≤ 34145 / 100000 * ∫ V, |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          χ (plaquetteHolonomy3D V p') -
        ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M)| * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := hpeel
    _ ≤ 34145 / 100000 * (10618 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) :=
      mul_le_mul_of_nonneg_left hG (by norm_num)
    _ = 34145 / 100000 * (10618 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by ring

end

end Aperanton.SquaresThatShareALinkAtTheSecondWindow4D
