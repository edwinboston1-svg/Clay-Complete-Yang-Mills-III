/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfTheWordOfThreeSidesOfASquareOfSU2IsALevelTimesAMemberAtTheSecondWindow4D

/-!
# The mean of the word of two sides of a square of SU(2) is a level times a member

Namespace `Aperanton.LevelOfTwoSidesOfASquare4D`.

## What it binds
`circle_bounds`, `mul_le_of_abs_two`, `abs_mul_le_of_nonneg_le`, `exists_split`, `exists_rot`,
`sidesWeight`, `sidesPair`, `sidesPair_linear`, `sidesPair_self`, `sidesPair_chord`,
`condList_updPairing_eq`, `su2_someE_pow_exp_of_levels` of root 2470; `sidesPair_eq_level_mul`,
`someE_weight_pos`, `chi_mul_coords` of root 2478; `someLinks`, `someE`, `someOuter`,
`su2_some_chain`, `listInt_some_weight` of root 2011; `condList` of root 1997; `shiftPoly` of
root 2005; `level_second_le`, `shiftPoly_upper_second`, `shiftPoly_lower_second` of root 2280;
`spinChar`, `spinLevel` of root 1989; `wilsonP` of `Aperanton.LayerBlockSplit4D`.

## The statement it supplies
On the window of the second rung the level of one link is at most `0.6526` (root 2283) and the
level of the word of three sides of a square is at most `0.38` (root 2478). Here is the case of
two sides.
`su2_two_links_mean_eq_level_mul_member`: for SU(2) at Wilson's weight with
`0.48890 ≤ β ≤ 0.48892` on a slice of even sides at least three, for every square `p`, every
place `i0`, every list `is` of two different places other than `i0` and every field `V`, there
are a number `lev` with `0 ≤ lev ≤ 0.485` and a member `v`, the same for every `y`, with

  the mean over the two sides of `χ (hol (update U (plaqLinks3D p i0) y) p)` `= lev * χ (v * y)`.

The links of `p` at the two other places and all links off `p` keep the values of `V`, which are
any. When the two places are neighbours in the word of `p` this is the mean of the product of
two consecutive links.

## What it proves
* `mul_abs_pair_le`: a pairing with a pair of the disc of the radius two, with a free number in
  the place of a square root.
* `two_sides_core`: the numeric core for two sides, the third side at the angle `(c, r)`.
* `pairing_core_two`: the core in the letters of the window.
* `su2_two_links_pairing_le_second`: the mean over two sides of the character with any member at
  a third side is at most `0.97`.
* `su2_two_links_mean_eq_level_mul_member`: the level and the member.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the sides of the slice are even and at least three; the list
`is` has two different places and the place `i0` is not in it.

## The constants at the values the hypotheses force
The largest pairing of two sides, computed from the exact series at the ends of the window, is
`0.9538`, at the field where all staples are aligned and `y` is the third side
(`hand_20261210b/proofplan_1219/sw/runs_1226/core2_check.cjs`); the theorem has `0.97`. The paper
text `LEAN/aperanton/SecondRungWilsonSpectrumAndFullBoxCredit4D.md`, section 8, has the size of
the mean word of two consecutive sides below `0.4769` at every outside field and above `0.47688`
at the unit field. The levels of two sides enter as the squares of the levels of one link:
`0.31426` and `0.05556`. The numeric core splits the circle at `c = 43/50`, with the free number
`0.36` near the third side and `0.45` elsewhere; its least margin is `0.0005`
(`hand_20261210b/proofplan_1219/sw/runs_1226/split.cjs`).

## The controls
At `y` the inverse of the member `v` the mean is `2 lev`, and the ceiling `0.97` is the bound
`lev ≤ 0.485`. A ceiling of `0.95` is refused by the aligned field, where the pairing is `0.9538`.

## The field it works towards
The hypotheses `hnear` and `hrest` of root 2877: the second rung of SU(2) in the first premise
`ColdSchedule` of the end theorem (root 2769). A closed walk that has two consecutive sides on
one square pays for the pair with `0.485` where the pairing of single links pays `0.6526` for one
of them.

## The domain of the theorems
Real numbers in the section 1; SU(2) at Wilson's weight on the slice, on the window of the second
rung, in the sections 2 and 3.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.LevelOfTwoSidesOfASquare4D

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
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.LinkOfSU2OnTheSlice4D (class_comm')
open Aperanton.Su2OneLinkSharpRow4D (pr pr_rho qn qn_rho qn_pair qShape_rho qShape_one
  qShape_add qShape_smul qShape_sub_re sub_re_re exists_traceless_polar exists_rho_eq det_eq_qn
  c0 c1 c2 c3 coords_sq c0_inv c1_inv c2_inv c3_inv)
open Aperanton.ThreeSidesOfASquareAgainstEveryMember4D
open Aperanton.LevelOfTheThreeSidesOfASquare4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The numeric core for two sides -/

section Core

/-- A pairing with a pair of the disc of the radius two, with a free number `μ` in the place of
a square root. -/
theorem mul_abs_pair_le {a b X Y μ : ℝ} (h : X ^ 2 + Y ^ 2 ≤ 4) :
    μ * |a * X + b * Y| ≤ a ^ 2 + b ^ 2 + μ ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg μ)
  rcases abs_cases (a * X + b * Y) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2]
  · linarith only [h1, sq_nonneg (a - μ / 2 * X), sq_nonneg (b - μ / 2 * Y)]
  · linarith only [h1, sq_nonneg (a + μ / 2 * X), sq_nonneg (b + μ / 2 * Y)]

set_option maxHeartbeats 1600000 in
-- three last sums, each linear in some twelve hypotheses
/-- **The core for two sides.** With `c² + r² = 1`, `0 ≤ r`, the pair `(X, Y)` in the disc of the
radius two, the levels `L1`, `L2` under the squares of the levels of one link and the numbers of
the window: the combination that the chord gives is at most `97/100` of the total. -/
theorem two_sides_core {c r X Y L1 L2 b0 b1 b2 a0 a1 a2 A1 A2 t1 t0 d : ℝ}
    (hcr : c ^ 2 + r ^ 2 = 1) (hr : 0 ≤ r) (hXY : X ^ 2 + Y ^ 2 ≤ 4)
    (hL1 : |L1| ≤ 31426 / 100000) (hL2 : |L2| ≤ 5556 / 100000)
    (hb0 : 258645 / 1000000 ≤ b0) (hb0' : b0 ≤ 258669 / 1000000)
    (hb1 : 611707 / 1000000 ≤ b1) (hb1' : b1 ≤ 611743 / 1000000)
    (hb2 : 268631 / 1000000 ≤ b2) (hb2' : b2 ≤ 268657 / 1000000)
    (ha0 : 549703 / 1000000 ≤ a0)
    (ha1 : 258645 / 1000000 ≤ a1) (ha1' : a1 ≤ 258669 / 1000000)
    (ha2 : 62004 / 1000000 ≤ a2) (ha2' : a2 ≤ 62013 / 1000000)
    (hA1 : 529035 / 1000000 ≤ A1) (hA1' : A1 ≤ 529061 / 1000000)
    (hA2 : 0 ≤ A2) (hA2' : A2 ≤ 126835 / 1000000)
    (ht1 : |t1| ≤ 1624 / 1000000) (ht0 : |t0| ≤ 270 / 1000000)
    (hd : |d| ≤ 11060 / 1000000) :
    (c + r / 20) * (b0 + b1 * (L1 * X) + b2 * (L2 * (X ^ 2 - 1)) + t1) +
        r * (A1 * (L1 * (Y - X / 20)) +
          A2 * (L2 * ((798 * (X * Y) + 40 * (Y ^ 2 - X ^ 2)) / 401)) + d) ≤
      97 / 100 * (a0 + a1 * (L1 * X) + a2 * (L2 * (X ^ 2 - 1)) + t0) := by
  obtain ⟨hcm, hcp⟩ := circle_bounds hcr
  have hr1 : r ≤ 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith only [hcr, sq_nonneg c, h]
  have hca : |c| ≤ 1 := abs_le.mpr ⟨hcm, hcp⟩
  have hca' : |-c| ≤ 1 := by rwa [abs_neg]
  -- the constant terms
  have g0 : (c + r / 20) * b0 - 97 / 100 * a0 ≤
      258657 / 1000000 * c + 12 / 1000000 + 12934 / 1000000 * r - 533211 / 1000000 := by
    have h1 : c * (b0 - 258657 / 1000000) ≤ 1 * (12 / 1000000) :=
      mul_le_of_abs_two hca (abs_le.mpr ⟨by linarith only [hb0], by linarith only [hb0']⟩)
    have h2 : r * b0 ≤ r * (258669 / 1000000) := mul_le_mul_of_nonneg_left hb0' hr
    linarith only [h1, h2, ha0, hr]
  -- the terms of the spin one half
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (c + r / 20) * b1 - 97 / 100 * a1 - r / 20 * A1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = r * A1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ,
      m = 611725 / 1000000 * c + 4134 / 1000000 * r - 250897 / 1000000 := ⟨_, rfl⟩
  have hda : |a - m| ≤ 35 / 1000000 := by
    have hbw : |b1 - 611725 / 1000000| ≤ 18 / 1000000 :=
      abs_le.mpr ⟨by linarith only [hb1], by linarith only [hb1']⟩
    have h1 := mul_le_of_abs_two hca hbw
    have h1' := mul_le_of_abs_two hca' hbw
    have h2 : r * (b1 - A1) ≤ r * (82708 / 1000000) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb1', hA1]) hr
    have h2' : r * (82646 / 1000000) ≤ r * (b1 - A1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb1, hA1']) hr
    rw [ha, hm, abs_le]
    constructor <;> linarith only [h1, h1', h2, h2', ha1, ha1', hr, hr1]
  have hma : |m| ≤ 867 / 1000 := by
    rw [hm]
    exact abs_le.mpr ⟨by linarith only [hcm, hr], by linarith only [hcp, hr1]⟩
  have ha2s : a ^ 2 ≤ m ^ 2 + 61 / 1000000 := by
    have h1 := mul_le_of_abs_two hma hda
    have h2 : (a - m) ^ 2 ≤ (35 / 1000000) ^ 2 := sq_le_sq' (abs_le.mp hda).1 (abs_le.mp hda).2
    linarith only [h1, h2]
  have hb2s : b ^ 2 ≤ 27991 / 100000 * r ^ 2 := by
    have h1 : A1 ^ 2 ≤ (529061 / 1000000) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hA1]) hA1' 2
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
    rw [hb, mul_pow]
    linarith only [h2, sq_nonneg r]
  have g1 : L1 * (a * X + b * Y) ≤ 31426 / 100000 * |a * X + b * Y| :=
    mul_le_of_abs_two hL1 le_rfl
  -- the terms of the spin one
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (c + r / 20) * b2 - 97 / 100 * a2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (798 * (X * Y) + 40 * (Y ^ 2 - X ^ 2)) / 401 := ⟨_, rfl⟩
  have hDa : |D| ≤ 4 := by
    rw [hD, abs_le]
    constructor <;>
      linarith only [sq_nonneg (21 * X - 19 * Y), sq_nonneg (19 * X + 21 * Y), hXY]
  have hX3 : |X ^ 2 - 1| ≤ 3 :=
    abs_le.mpr ⟨by linarith only [sq_nonneg X], by linarith only [sq_nonneg Y, hXY]⟩
  have g2 : L2 * ((X ^ 2 - 1) * g + r * (A2 * D)) ≤
      5556 / 100000 * (3 * |g| + r * (126835 / 1000000 * 4)) := by
    have h1 : |(X ^ 2 - 1) * g| ≤ 3 * |g| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hX3 (abs_nonneg g)
    have h2 : |r * (A2 * D)| ≤ r * (126835 / 1000000 * 4) :=
      abs_mul_le_of_nonneg_le hr le_rfl (abs_mul_le_of_nonneg_le hA2 hA2' hDa)
    exact mul_le_of_abs_two hL2 ((abs_add_le _ _).trans (add_le_add h1 h2))
  -- the tails
  have hs : |c + r / 20| ≤ 21 / 20 :=
    abs_le.mpr ⟨by linarith only [hcm, hr], by linarith only [hcp, hr1]⟩
  have g3 : (c + r / 20) * t1 - 97 / 100 * t0 + r * d ≤
      21 / 20 * (1624 / 1000000) + 97 / 100 * (270 / 1000000) + r * (11060 / 1000000) := by
    have h1 := mul_le_of_abs_two hs ht1
    have h2 : r * d ≤ r * (11060 / 1000000) :=
      mul_le_mul_of_nonneg_left ((le_abs_self d).trans hd) hr
    linarith only [h1, h2, (abs_le.mp ht0).1]
  -- the four parts together
  have key : (c + r / 20) * (b0 + b1 * (L1 * X) + b2 * (L2 * (X ^ 2 - 1)) + t1) +
        r * (A1 * (L1 * (Y - X / 20)) + A2 * (L2 * D) + d) -
      97 / 100 * (a0 + a1 * (L1 * X) + a2 * (L2 * (X ^ 2 - 1)) + t0) =
      ((c + r / 20) * b0 - 97 / 100 * a0) + L1 * (a * X + b * Y) +
        L2 * ((X ^ 2 - 1) * g + r * (A2 * D)) +
        ((c + r / 20) * t1 - 97 / 100 * t0 + r * d) := by
    rw [ha, hb, hg]
    ring
  rw [← hD, ← sub_nonpos, key]
  have hcrr : c * r ≤ r := mul_le_of_le_one_left hr hcp
  have hm2 : m ^ 2 = (611725 / 1000000) ^ 2 * c ^ 2 + (4134 / 1000000) ^ 2 * r ^ 2 +
      (250897 / 1000000) ^ 2 + 2 * (611725 / 1000000) * (4134 / 1000000) * (c * r) -
      2 * (611725 / 1000000) * (250897 / 1000000) * c -
      2 * (4134 / 1000000) * (250897 / 1000000) * r := by
    rw [hm]
    ring
  rcases le_total (43 / 50) c with hc | hc
  · -- near the third side
    have hT : 24 * c + 7 * r ≤ 25 := by
      linarith only [sq_nonneg (25 * c - 24), sq_nonneg (25 * r - 7), hcr]
    have hC : c ^ 2 ≤ 93 / 50 * c - 43 / 50 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hcp)]
    have hgb : |g| ≤ 268657 / 1000000 * (c + r / 20) - 60143 / 1000000 := by
      have hs0 : 0 ≤ c + r / 20 := by linarith only [hc, hr]
      have h1 := mul_le_mul_of_nonneg_left hb2' hs0
      have h2 := mul_le_mul_of_nonneg_left hb2 hs0
      rw [hg, abs_le]
      constructor <;> linarith only [h1, h2, ha2, ha2', hc, hr]
    have h36 := mul_abs_pair_le (a := a) (b := b) (μ := 36 / 100) hXY
    linarith only [g0, g1, g2, g3, h36, ha2s, hb2s, hm2, hT, hC, hgb, hcrr, hcr, hr, hc]
  · -- the rest of the circle
    have hgb : |g| ≤ 25740 / 100000 - 8489 / 100000 * c := by
      have hbw : |b2 - 268644 / 1000000| ≤ 13 / 1000000 :=
        abs_le.mpr ⟨by linarith only [hb2], by linarith only [hb2']⟩
      have h1 := mul_le_of_abs_two hca hbw
      have h1' := mul_le_of_abs_two hca' hbw
      have h2 : r * b2 ≤ 1 * (268657 / 1000000) :=
        mul_le_mul hr1 hb2' (by linarith only [hb2]) zero_le_one
      have h2' : 0 ≤ r * b2 := mul_nonneg hr (by linarith only [hb2])
      rw [hg, abs_le]
      constructor <;> linarith only [h1, h1', h2, h2', ha2, ha2', hc, hcm]
    have h45 := mul_abs_pair_le (a := a) (b := b) (μ := 45 / 100) hXY
    rcases le_total 0 c with h0 | h0
    · have hT : 21 * c + 20 * r ≤ 29 := by
        linarith only [sq_nonneg (29 * c - 21), sq_nonneg (29 * r - 20), hcr]
      have hC : c ^ 2 ≤ 43 / 50 * c := by
        linarith only [mul_nonneg h0 (sub_nonneg.mpr hc)]
      linarith only [g0, g1, g2, g3, h45, ha2s, hb2s, hm2, hT, hC, hgb, hcrr, hcr, hr, h0, hc]
    · have hC : c ^ 2 ≤ -c := by
        linarith only [mul_nonneg (neg_nonneg.mpr h0) (by linarith only [hcm] : 0 ≤ 1 + c)]
      linarith only [g0, g1, g2, g3, h45, ha2s, hb2s, hm2, hr1, hC, hgb, hcrr, hcr, hr, h0, hcm]

set_option maxHeartbeats 1600000 in
-- three tails and one sum over the letters of the window
/-- **The core in the letters of the window of the second rung.** The combination of the first
moment and of the difference of the two totals that the chord gives, for two sides, is at most
`194/2005 β` times the total. -/
theorem pairing_core_two {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    {c r X0 Y0 L1 L2 : ℝ} (hcr : c ^ 2 + r ^ 2 = 1) (hr : 0 ≤ r) (hXY : X0 ^ 2 + Y0 ^ 2 ≤ 4)
    (hL1 : |L1| ≤ 31426 / 100000) (hL2 : |L2| ≤ 5556 / 100000)
    {t t' : ℕ → ℝ} (ht0 : t 0 = 1) (ht0' : t' 0 = 1)
    (ht1 : t 1 = L1 * X0) (ht1' : t' 1 = L1 * (399 / 401 * X0 + 40 / 401 * Y0))
    (ht2 : t 2 = L2 * (X0 ^ 2 - 1))
    (ht2' : t' 2 = L2 * ((399 / 401 * X0 + 40 / 401 * Y0) ^ 2 - 1))
    (ht3 : |t 3| ≤ 24664075 / 1000000000) (ht4 : |t 4| ≤ 2325462 / 1000000000)
    (ht5 : |t 5| ≤ 151685 / 1000000000) (ht6 : |t 6| ≤ 7269 / 1000000000)
    (ht7 : |t 7| ≤ 274 / 1000000000) (ht8 : |t 8| ≤ 10 / 1000000000)
    (ht9 : |t 9| ≤ 1 / 1000000000)
    (ht3' : |t' 3| ≤ 24664075 / 1000000000) (ht4' : |t' 4| ≤ 2325462 / 1000000000)
    (ht5' : |t' 5| ≤ 151685 / 1000000000) (ht6' : |t' 6| ≤ 7269 / 1000000000)
    (ht7' : |t' 7| ≤ 274 / 1000000000) (ht8' : |t' 8| ≤ 10 / 1000000000)
    (ht9' : |t' 9| ≤ 1 / 1000000000)
    {e0 e0' e1 : ℝ} (he0 : |e0| ≤ 414622 / 10000000000)
    (he0' : |e0'| ≤ 414622 / 10000000000) (he1 : |e1| ≤ 2 * (414622 / 10000000000)) :
    β * (40 / 401 * c + 2 / 401 * r) *
          (∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1) +
        r * ((∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t' m + e0') -
          (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0)) ≤
      194 / 2005 * β * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) := by
  have h0 : (0 : ℝ) ≤ β := by linarith
  obtain ⟨-, u01, u02, u03, u04, u05, u06, u07, u08, u09, u10, u11, u12, u13, u14, u15, u16,
    u17, u18, u19, -, -, -, -, -, -, -, -, -, -⟩ := shiftPoly_upper_second h0 hβ2
  obtain ⟨l00, l01, l02, l10, l11, l12, -, -, -⟩ := shiftPoly_lower_second hβ1
  have hn : ∀ k m, 0 ≤ shiftPoly 8 k m β := fun k m ↦ shiftPoly_nonneg 8 k m h0
  obtain ⟨he0a, he0b⟩ := abs_le.mp he0
  obtain ⟨he0a', he0b'⟩ := abs_le.mp he0'
  obtain ⟨he1a, he1b⟩ := abs_le.mp he1
  -- the tails of the three sums
  have q13 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 3) u13 ht3)
  have q14 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 4) u14 ht4)
  have q15 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 5) u15 ht5)
  have q16 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 6) u16 ht6)
  have q17 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 7) u17 ht7)
  have q18 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 8) u18 ht8)
  have q19 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 9) u19 ht9)
  have q03 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 3) u03 ht3)
  have q04 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 4) u04 ht4)
  have q05 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 5) u05 ht5)
  have q06 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 6) u06 ht6)
  have q07 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 7) u07 ht7)
  have q08 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 8) u08 ht8)
  have q09 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 9) u09 ht9)
  have p03 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 3) u03 ht3')
  have p04 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 4) u04 ht4')
  have p05 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 5) u05 ht5')
  have p06 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 6) u06 ht6')
  have p07 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 7) u07 ht7')
  have p08 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 8) u08 ht8')
  have p09 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 9) u09 ht9')
  obtain ⟨T1, hT1⟩ : ∃ T : ℝ, T = shiftPoly 8 1 3 β * t 3 + shiftPoly 8 1 4 β * t 4 +
      shiftPoly 8 1 5 β * t 5 + shiftPoly 8 1 6 β * t 6 + shiftPoly 8 1 7 β * t 7 +
      shiftPoly 8 1 8 β * t 8 + shiftPoly 8 1 9 β * t 9 + e1 := ⟨_, rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T : ℝ, T = shiftPoly 8 0 3 β * t 3 + shiftPoly 8 0 4 β * t 4 +
      shiftPoly 8 0 5 β * t 5 + shiftPoly 8 0 6 β * t 6 + shiftPoly 8 0 7 β * t 7 +
      shiftPoly 8 0 8 β * t 8 + shiftPoly 8 0 9 β * t 9 + e0 := ⟨_, rfl⟩
  obtain ⟨T0', hT0'⟩ : ∃ T : ℝ, T = shiftPoly 8 0 3 β * t' 3 + shiftPoly 8 0 4 β * t' 4 +
      shiftPoly 8 0 5 β * t' 5 + shiftPoly 8 0 6 β * t' 6 + shiftPoly 8 0 7 β * t' 7 +
      shiftPoly 8 0 8 β * t' 8 + shiftPoly 8 0 9 β * t' 9 + e0' := ⟨_, rfl⟩
  have hT1b : |T1| ≤ 33208 / 10000000 := by
    rw [hT1, abs_le]
    constructor <;> linarith only [q13.1, q13.2, q14.1, q14.2, q15.1, q15.2, q16.1, q16.2,
      q17.1, q17.2, q18.1, q18.2, q19.1, q19.2, he1a, he1b]
  have hT0b : |T0| ≤ 5512 / 10000000 := by
    rw [hT0, abs_le]
    constructor <;> linarith only [q03.1, q03.2, q04.1, q04.2, q05.1, q05.2, q06.1, q06.2,
      q07.1, q07.2, q08.1, q08.2, q09.1, q09.2, he0a, he0b]
  have hT0b' : |T0'| ≤ 5512 / 10000000 := by
    rw [hT0', abs_le]
    constructor <;> linarith only [p03.1, p03.2, p04.1, p04.2, p05.1, p05.2, p06.1, p06.2,
      p07.1, p07.2, p08.1, p08.2, p09.1, p09.2, he0a', he0b']
  have hN1 : ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 =
      shiftPoly 8 1 0 β + shiftPoly 8 1 1 β * t 1 + shiftPoly 8 1 2 β * t 2 + T1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
    rw [hT1]
    ring
  have hD : ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0 =
      shiftPoly 8 0 0 β + shiftPoly 8 0 1 β * t 1 + shiftPoly 8 0 2 β * t 2 + T0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
    rw [hT0]
    ring
  have hD' : ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t' m + e0' =
      shiftPoly 8 0 0 β + shiftPoly 8 0 1 β * t' 1 + shiftPoly 8 0 2 β * t' 2 + T0' := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0', mul_one]
    rw [hT0']
    ring
  rw [hN1, hD, hD', ht1, ht1', ht2, ht2']
  have hU1 : 258645 / 1000000 ≤ β * shiftPoly 8 1 0 β :=
    (by norm_num : (258645 / 1000000 : ℝ) ≤ 48890 / 100000 * (5290351896 / 10000000000)).trans
      (mul_le_mul hβ1 l10 (by norm_num) h0)
  have hU2 : β * shiftPoly 8 1 0 β ≤ 258669 / 1000000 :=
    (mul_le_mul hβ2 u10 (hn 1 0) (by norm_num)).trans (by norm_num)
  have hP1 : 611707 / 1000000 ≤ β * shiftPoly 8 1 1 β :=
    (by norm_num : (611707 / 1000000 : ℝ) ≤ 48890 / 100000 * (12511912610 / 10000000000)).trans
      (mul_le_mul hβ1 l11 (by norm_num) h0)
  have hP2 : β * shiftPoly 8 1 1 β ≤ 611743 / 1000000 :=
    (mul_le_mul hβ2 u11 (hn 1 1) (by norm_num)).trans (by norm_num)
  have hW1 : 268631 / 1000000 ≤ β * shiftPoly 8 1 2 β :=
    (by norm_num : (268631 / 1000000 : ℝ) ≤ 48890 / 100000 * (5494612057 / 10000000000)).trans
      (mul_le_mul hβ1 l12 (by norm_num) h0)
  have hW2 : β * shiftPoly 8 1 2 β ≤ 268657 / 1000000 :=
    (mul_le_mul hβ2 u12 (hn 1 2) (by norm_num)).trans (by norm_num)
  have hV1 : 549703 / 1000000 ≤ β * shiftPoly 8 0 0 β :=
    (by norm_num : (549703 / 1000000 : ℝ) ≤ 48890 / 100000 * (11243674455 / 10000000000)).trans
      (mul_le_mul hβ1 l00 (by norm_num) h0)
  have hE1 : 258645 / 1000000 ≤ β * shiftPoly 8 0 1 β :=
    (by norm_num : (258645 / 1000000 : ℝ) ≤ 48890 / 100000 * (5290351896 / 10000000000)).trans
      (mul_le_mul hβ1 l01 (by norm_num) h0)
  have hE2 : β * shiftPoly 8 0 1 β ≤ 258669 / 1000000 :=
    (mul_le_mul hβ2 u01 (hn 0 1) (by norm_num)).trans (by norm_num)
  have hZ1 : 62004 / 1000000 ≤ β * shiftPoly 8 0 2 β :=
    (by norm_num : (62004 / 1000000 : ℝ) ≤ 48890 / 100000 * (1268238155 / 10000000000)).trans
      (mul_le_mul hβ1 l02 (by norm_num) h0)
  have hZ2 : β * shiftPoly 8 0 2 β ≤ 62013 / 1000000 :=
    (mul_le_mul hβ2 u02 (hn 0 2) (by norm_num)).trans (by norm_num)
  have hS1 : |β * T1| ≤ 1624 / 1000000 :=
    (abs_mul_le_of_nonneg_le h0 hβ2 hT1b).trans (by norm_num)
  have hS0 : |β * T0| ≤ 270 / 1000000 :=
    (abs_mul_le_of_nonneg_le h0 hβ2 hT0b).trans (by norm_num)
  have hSd : |401 / 40 * (T0' - T0)| ≤ 11060 / 1000000 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hT0b).1, (abs_le.mp hT0b).2, (abs_le.mp hT0b').1,
      (abs_le.mp hT0b').2]
  have hcore := two_sides_core hcr hr hXY hL1 hL2 hU1 hU2 hP1 hP2 hW1 hW2 hV1 hE1 hE2 hZ1 hZ2
    ((by norm_num : (529035 / 1000000 : ℝ) ≤ 5290351896 / 10000000000).trans l01)
    (u01.trans (by norm_num)) (hn 0 2) (u02.trans (by norm_num)) hS1 hS0 hSd
  linarith only [hcore]

end Core

/-! ## Section 2. The ceiling for two sides on the window of the second rung -/

section Ceiling

set_option maxHeartbeats 3200000 in
-- the assembly holds some eighty hypotheses and calls the numeric core once
/-- **The mean over two sides of a square of SU(2) of its character with any member at a third
side is at most `0.97`.** For SU(2) at Wilson's weight with `0.48890 ≤ β ≤ 0.48892` on a slice of
even sides at least three: for every square `p`, every place `i0`, every list `is` of two different
places other than `i0`, every field and every member `y`, the mean over the links of `p` at the
places of `is`, all other links given, of the character of the holonomy of `p` with `y` in the place
of the link at `i0`, is at most `97/100`. -/
theorem su2_two_links_pairing_le_second {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) (V : Link3D M → SU2Group)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 2) {i0 : Fin 4} (hi0 : i0 ∉ is)
    (y : SU2Group) :
    condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y) p)) V ≤
      97 / 100 := by
  have hβ : (0 : ℝ) ≤ β := by linarith
  have hβpos : (0 : ℝ) < β := by linarith
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have he0 : plaqLinks3D p i0 ∉ someLinks p is := by
    intro h
    obtain ⟨i, hi, hii⟩ := mem_someLinks.mp h
    by_cases hc : i = i0
    · exact hi0 (hc ▸ hi)
    · exact plaqLinks3D_ne hM p hc hii
  -- the third side, the split of `y` at it and the small rotation toward `y`
  obtain ⟨x0, hx0⟩ : ∃ x0 : SU2Group, x0 = V (plaqLinks3D p i0) := ⟨_, rfl⟩
  obtain ⟨a, c, r, ha, hr, hcr, hb⟩ := exists_split (y * x0⁻¹)
  have hy : su2FundRep.ρ y =
      (c : ℂ) • su2FundRep.ρ x0 + (r : ℂ) • su2FundRep.ρ (a * x0) := by
    have h1 : su2FundRep.ρ (y * x0⁻¹) * su2FundRep.ρ x0 = su2FundRep.ρ y := by
      rw [← su2FundRep.ρ_mul, inv_mul_cancel_right]
    rw [← h1, hb, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      ← su2FundRep.ρ_mul a x0]
  obtain ⟨u, hu⟩ := exists_rot ha (p := 399 / 401) (q := 40 / 401) (by norm_num)
  have hy' : su2FundRep.ρ (u * x0) = ((399 / 401 : ℝ) : ℂ) • su2FundRep.ρ x0 +
      ((40 / 401 : ℝ) : ℂ) • su2FundRep.ρ (a * x0) := by
    rw [su2FundRep.ρ_mul u x0, hu, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, ← su2FundRep.ρ_mul a x0]
  -- the pairings: linear in the member, and the chord at the rotated member
  have f1 := sidesPair_linear hM β p is i0 V hy
  have f2 := sidesPair_linear hM β p is i0 V hy'
  have f3 := sidesPair_chord hM3 β p is hi0 he0 V (u * x0)
  have f4 := sidesPair_self β p is he0 V
  rw [← hx0] at f3 f4
  -- the chain rule at the field and at the field with the rotated third side
  obtain ⟨κ, s, hκ, hch⟩ := su2_some_chain hM hM3 hβ p V is hnd
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ∏ i ∈ is.toFinset, tiltZ χ (κ i) := ⟨_, rfl⟩
  have hZ : 0 < Z := by
    rw [hZdef]
    exact Finset.prod_pos fun i _ ↦ tiltZ_pos hχc (κ i)
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ m, L m = ∏ i ∈ is.toFinset, spinLevel m (κ i) :=
    ⟨fun m ↦ ∏ i ∈ is.toFinset, spinLevel m (κ i), fun _ ↦ rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin 4 → SU2Group, ξ = subst4 is s (tupOf p V) := ⟨_, rfl⟩
  have hξ0 : ξ i0 = x0 := by
    rw [hξ, hx0]
    unfold subst4
    exact ite_eq_right hi0
  obtain ⟨k, hk⟩ := exists_word4_pairing ξ i0
  have hv : χ (word4 ξ) = χ (k * x0) := by
    have h := hk x0
    rwa [← hξ0, Function.update_eq_self, hξ0] at h
  have hv' : χ (word4 (Function.update ξ i0 (u * x0))) =
      399 / 401 * χ (k * x0) + 40 / 401 * χ (k * (a * x0)) := by
    rw [hk, chi_mul_of_rho_eq hy' k]
  have hXY : χ (k * x0) ^ 2 + χ (k * (a * x0)) ^ 2 ≤ 4 := chi_sq_add_chi_sq_le ha k x0
  have hchV : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m) V =
      Z * (L m * spinChar m (word4 ξ)) := by
    intro m
    have h := hch m (tupOf p V)
    rw [tupField_tupOf hM, ← hξ, Finset.prod_mul_distrib, ← hZdef, ← hL m] at h
    rw [show someE SU2Group (wilsonP χ β) p is (spinChar m) V =
      L m * Z * spinChar m (word4 ξ) from h]
    ring
  have hchV' : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m)
      (Function.update V (plaqLinks3D p i0) (u * x0)) =
      Z * (L m * spinChar m (word4 (Function.update ξ i0 (u * x0)))) := by
    intro m
    have h := hch m (Function.update (tupOf p V) i0 (u * x0))
    rw [← update_tupField hM, tupField_tupOf hM, subst4_update_of_not_mem hi0, ← hξ,
      Finset.prod_mul_distrib, ← hZdef, ← hL m] at h
    rw [show someE SU2Group (wilsonP χ β) p is (spinChar m)
        (Function.update V (plaqLinks3D p i0) (u * x0)) =
      L m * Z * spinChar m (word4 (Function.update ξ i0 (u * x0))) from h]
    ring
  -- the levels
  have hL0 : L 0 = 1 := by
    rw [hL]
    exact Finset.prod_eq_one fun i _ ↦ spinLevel_zero (κ i)
  have hLb : ∀ (m : ℕ) (ρ : ℝ),
      (∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ 146676 / 100000 → |spinLevel m κ'| ≤ ρ) → |L m| ≤ ρ ^ 2 := by
    intro m ρ h
    rw [hL, Finset.abs_prod]
    calc ∏ i ∈ is.toFinset, |spinLevel m (κ i)| ≤ ∏ _i ∈ is.toFinset, ρ :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _)
            (fun i _ ↦ h (κ i) (hκ i).1 (by linarith only [(hκ i).2, hβ2]))
      _ = ρ ^ 2 := by
          rw [Finset.prod_const, List.toFinset_card_of_nodup hnd, hlen]
  have htb : ∀ (m : ℕ) (g : SU2Group) (ρ : ℝ),
      (∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ 146676 / 100000 → |spinLevel m κ'| ≤ ρ) →
        |L m * spinChar m g| ≤ ((m : ℝ) + 1) * ρ ^ 2 := by
    intro m g ρ h
    rw [abs_mul, mul_comm ((m : ℝ) + 1)]
    exact mul_le_mul (hLb m ρ h) (abs_spinChar_le m g) (abs_nonneg _)
      ((abs_nonneg _).trans (hLb m ρ h))
  have hL1 : |L 1| ≤ 31426 / 100000 :=
    (hLb 1 (56058 / 100000) fun κ' h0 h1 ↦ (level_second_le h0 h1).1).trans (by norm_num)
  have hL2 : |L 2| ≤ 5556 / 100000 :=
    (hLb 2 (23570 / 100000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.1).trans (by norm_num)
  -- the two families of terms
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ m, t m = L m * spinChar m (word4 ξ) :=
    ⟨fun m ↦ L m * spinChar m (word4 ξ), fun _ ↦ rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℝ,
      ∀ m, t' m = L m * spinChar m (word4 (Function.update ξ i0 (u * x0))) :=
    ⟨fun m ↦ L m * spinChar m (word4 (Function.update ξ i0 (u * x0))), fun _ ↦ rfl⟩
  have hsqV : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m) V = Z * t m :=
    fun m ↦ by rw [hchV m, ht m]
  have hsqV' : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m)
      (Function.update V (plaqLinks3D p i0) (u * x0)) = Z * t' m :=
    fun m ↦ by rw [hchV' m, ht' m]
  have ht0 : t 0 = 1 := by rw [ht 0, hL0, spinChar_zero, mul_one]
  have ht0' : t' 0 = 1 := by rw [ht' 0, hL0, spinChar_zero, mul_one]
  have e0s : spinChar 0 = fun _ : SU2Group ↦ (1 : ℝ) := funext spinChar_zero
  have honeV : someE SU2Group (wilsonP χ β) p is (fun _ ↦ 1) V = Z := by
    have h := hsqV 0
    rw [e0s, ht0, mul_one] at h
    exact h
  have honeV' : someE SU2Group (wilsonP χ β) p is (fun _ ↦ 1)
      (Function.update V (plaqLinks3D p i0) (u * x0)) = Z := by
    have h := hsqV' 0
    rw [e0s, ht0', mul_one] at h
    exact h
  have hs2 : ∀ g : SU2Group, spinChar 2 g = χ g ^ 2 - 1 := by
    intro g
    have h : spinChar 2 g = χ g * spinChar 1 g - spinChar 0 g := spinChar_add_two 0 g
    rw [h, spinChar_one, spinChar_zero]
    ring
  have ht1 : t 1 = L 1 * χ (k * x0) := by rw [ht 1, spinChar_one, hv]
  have ht1' : t' 1 = L 1 * (399 / 401 * χ (k * x0) + 40 / 401 * χ (k * (a * x0))) := by
    rw [ht' 1, spinChar_one, hv']
  have ht2 : t 2 = L 2 * (χ (k * x0) ^ 2 - 1) := by rw [ht 2, hs2, hv]
  have ht2' : t' 2 =
      L 2 * ((399 / 401 * χ (k * x0) + 40 / 401 * χ (k * (a * x0))) ^ 2 - 1) := by
    rw [ht' 2, hs2, hv']
  have hb3 : ∀ g : SU2Group, |L 3 * spinChar 3 g| ≤ 24664075 / 1000000000 := fun g ↦
    (htb 3 g (78524 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.1).trans
      (by norm_num)
  have hb4 : ∀ g : SU2Group, |L 4 * spinChar 4 g| ≤ 2325462 / 1000000000 := fun g ↦
    (htb 4 g (21566 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.1).trans
      (by norm_num)
  have hb5 : ∀ g : SU2Group, |L 5 * spinChar 5 g| ≤ 151685 / 1000000000 := fun g ↦
    (htb 5 g (5028 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.1).trans
      (by norm_num)
  have hb6 : ∀ g : SU2Group, |L 6 * spinChar 6 g| ≤ 7269 / 1000000000 := fun g ↦
    (htb 6 g (1019 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.1).trans
      (by norm_num)
  have hb7 : ∀ g : SU2Group, |L 7 * spinChar 7 g| ≤ 274 / 1000000000 := fun g ↦
    (htb 7 g (185 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.2.1).trans
      (by norm_num)
  have hb8 : ∀ g : SU2Group, |L 8 * spinChar 8 g| ≤ 10 / 1000000000 := fun g ↦
    (htb 8 g (33 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.2.2.1).trans
      (by norm_num)
  have hb9 : ∀ g : SU2Group, |L 9 * spinChar 9 g| ≤ 1 / 1000000000 := fun g ↦
    (htb 9 g (8 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.2.2.2).trans
      (by norm_num)
  -- the three expansions
  have hK : 2 * β ≤ (((8 : ℕ) : ℝ) + 1) / 2 := by
    norm_num
    linarith
  have hε : 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ 414622 / 10000000000 := by
    have hp : (2 * β) ^ 8 ≤ (2 * (48892 / 100000)) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 8
    calc 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ)
        ≤ 2 * (2 * (48892 / 100000)) ^ 8 / ((8 : ℕ).factorial : ℝ) :=
          div_factorial_le (by linarith) 8
      _ ≤ 414622 / 10000000000 := by norm_num [Nat.factorial]
  obtain ⟨e0, he0, hD0⟩ := su2_someE_pow_exp_of_levels hβ p V is hK hZ hsqV honeV 0
  obtain ⟨e1, he1, hD1⟩ := su2_someE_pow_exp_of_levels hβ p V is hK hZ hsqV honeV 1
  obtain ⟨e0', he0', hD0'⟩ := su2_someE_pow_exp_of_levels hβ p
    (Function.update V (plaqLinks3D p i0) (u * x0)) is hK hZ hsqV' honeV' 0
  have hD := hD0 10 (by norm_num)
  have hI := hD1 10 (by norm_num)
  have hD' := hD0' 10 (by norm_num)
  have he0b : |e0| ≤ 414622 / 10000000000 := by
    refine he0.trans ?_
    rw [pow_zero, one_mul]
    exact hε
  have he0b' : |e0'| ≤ 414622 / 10000000000 := by
    refine he0'.trans ?_
    rw [pow_zero, one_mul]
    exact hε
  have he1b : |e1| ≤ 2 * (414622 / 10000000000) := by
    refine he1.trans ?_
    rw [pow_one]
    linarith only [hε]
  -- the numeric core
  have hcore := pairing_core_two hβ1 hβ2 hcr hr hXY hL1 hL2 ht0 ht0' ht1 ht1' ht2 ht2'
    (by rw [ht 3]; exact hb3 _) (by rw [ht 4]; exact hb4 _) (by rw [ht 5]; exact hb5 _)
    (by rw [ht 6]; exact hb6 _) (by rw [ht 7]; exact hb7 _) (by rw [ht 8]; exact hb8 _)
    (by rw [ht 9]; exact hb9 _)
    (by rw [ht' 3]; exact hb3 _) (by rw [ht' 4]; exact hb4 _) (by rw [ht' 5]; exact hb5 _)
    (by rw [ht' 6]; exact hb6 _) (by rw [ht' 7]; exact hb7 _) (by rw [ht' 8]; exact hb8 _)
    (by rw [ht' 9]; exact hb9 _) he0b he0b' he1b
  -- the assembly
  have hφpos : ∀ g : SU2Group, 0 < χ g ^ 0 * Real.exp (β * χ g) := fun g ↦ by
    rw [pow_zero, one_mul]
    exact Real.exp_pos _
  have hDpos : 0 < someE SU2Group (wilsonP χ β) p is
      (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V :=
    listInt_pos SU2Group (someLinks p is)
      (continuous_someIntegrand SU2Group hw p is
        (φ := fun g ↦ χ g ^ 0 * Real.exp (β * χ g))
        ((hχc.pow 0).mul (Real.continuous_exp.comp (continuous_const.mul hχc))))
      (fun U ↦ mul_pos (hφpos _)
        (someOuter_pos SU2Group (fun _ _ ↦ Real.exp_pos _) p is U)) V
  rw [condList_updPairing_eq hM3 β p is i0 V y, div_le_iff₀ hDpos]
  rw [f2] at f3
  rw [hD] at f3 ⊢
  rw [hD'] at f3
  rw [f4, hI] at f3 f1
  rw [f1]
  have h1 : 40 / 401 * β * sidesPair β p is i0 V (a * x0) ≤
      Z * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t' m + e0') -
        Z * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) +
        2 / 401 * β * (Z * (∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1)) := by
    linarith only [f3]
  have h2 := mul_le_mul_of_nonneg_left h1 hr
  have h3 := mul_le_mul_of_nonneg_left hcore hZ.le
  have h4 : 40 / 401 * β *
      (c * (Z * (∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1)) +
        r * sidesPair β p is i0 V (a * x0)) ≤
      40 / 401 * β *
        (97 / 100 * (Z * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0))) := by
    linarith only [h2, h3]
  exact le_of_mul_le_mul_left h4 (mul_pos (by norm_num) hβpos)

end Ceiling

/-! ## Section 3. The mean of the word of two sides is a level times a member -/

section Level

/-- **The mean over two sides of a square of SU(2) of its character with a member at a third side
is a level at most `0.485` times the character at a member.** For SU(2) at Wilson's weight with
`0.48890 ≤ β ≤ 0.48892` on a slice of even sides at least three: for every square `p`, every place
`i0`, every list `is` of two different places other than `i0` and every field there are
`0 ≤ lev ≤ 485/1000` and a member `v` with, for every member `y`, the mean over the links of `p` at
the places of `is`, all other links given, of the character of the holonomy of `p` with `y` in the
place of the link at `i0`, equal to `lev * χ (v * y)`. -/
theorem su2_two_links_mean_eq_level_mul_member {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) (V : Link3D M → SU2Group)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 2) {i0 : Fin 4} (hi0 : i0 ∉ is) :
    ∃ (lev : ℝ) (v : SU2Group), 0 ≤ lev ∧ lev ≤ 485 / 1000 ∧ ∀ y : SU2Group,
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y) p)) V =
        lev * χ (v * y) := by
  obtain ⟨r, u, hr, hP⟩ := sidesPair_eq_level_mul hM β p is i0 V
  have hD := someE_weight_pos β p is V
  have hall : ∀ y : SU2Group,
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y) p)) V =
      r / someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V *
        χ (u * y) := fun y ↦ by
    rw [condList_updPairing_eq hM3 β p is i0 V y, hP y, mul_div_right_comm]
  refine ⟨_, u, div_nonneg hr hD.le, ?_, hall⟩
  have h1 := su2_two_links_pairing_le_second hM hM3 hβ1 hβ2 p V hnd hlen hi0 u⁻¹
  rw [hall u⁻¹] at h1
  have h2 : χ (u * u⁻¹) = 2 := by
    have h := chi_mul_coords u u⁻¹
    rw [c0_inv, c1_inv, c2_inv, c3_inv] at h
    linarith only [h, coords_sq u]
  rw [h2] at h1
  linarith only [h1]

end Level

end

end Aperanton.LevelOfTwoSidesOfASquare4D
