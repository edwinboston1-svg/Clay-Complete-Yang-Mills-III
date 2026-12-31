/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EveryCouplingOfSU2FromZeroToTwentyEightHundredthsIsCold4D
import Aperanton.SumOverThePairsOfTheFourLinkWalksOfTheSliceOfSideFourAtTheSecondWindow4D
import Aperanton.SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D
import Aperanton.CovarianceOfAProductWithAWalkOfSU2ThroughFreeLinksOnTheSlice4D

/-!
# Every coupling of SU(2) from zero to the first rung is cold
(`Aperanton.EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D`)

For every `0 ≤ β ≤ 0.32957` the swap defect of Wilson's weight of SU(2) in four dimensions has a
cold coupling at `β` (`su2_coldCoupling_upto_first_rung`). The first rung, the coupling `0.32956`
that the two-loop step reaches from `1 / 10`, lies in this interval, so the interval has no gap
under it (`su2_coldCoupling_upto_step`).

WHAT IT BINDS. The mean of the character of a square of the slice over three or four of its links;
`covW`, the covariance under the weight of the slice; `WalkIdx`, the 192 squares and the 48 lines of
the slice of side four; `linkPP`, `h2P`, `halfLayer`, `oneLayerAll`, the integrals over the gauge
members; `centred_lt_of_trace_pairs_floor`, the centred inequality of the slice from the trace, the
pairs of closed walks and their second moments; the bar `804 / 10000` of the slice of side four,
which stands for the bar `31 / 200` of a box under the mirrors.

WHAT IT PROVES, each at every coupling `0 ≤ β ≤ 0.32957`.
1. `square_sums_upto`, `square_sq_low_upto`: the sums of the mean of a square, from the levels.
2. `four_links_range_upto`, `three_links_range_upto`: the mean of the character of a square over its
   four links is within `0.25275` of `0.17495` at every field, and over three of them within
   `0.3695` of `0.1807`; `square_sq_mean_ge_upto`: the mean of its square is at least `0.99`.
3. `square_variance_le_upto`, `abs_cov_one_range`, `abs_cov_far_upto`: the covariances of the
   characters of two squares: far apart, with no common link, with a common link, the same.
4. `sum_covW_square_row_upto`, `sum_covW_line_row_upto`, `sum_covW_walkFam_upto`: THE SUM OVER THE
   PAIRS of the 240 closed walks of four links of the squares of their covariances is at most
   `45.88 ^ 2` times the fourth power of the total.
5. `walkG`, `chained_walkG`, `nodup_walkG`, `walkG_differ`: the 240 closed walks as walks.
6. `oneLayer_mean_le_upto`, `sea_mean_le_upto`: the law of the slice at `β` against the sea of the
   first rung cut at the spin one: its mean is at most `1.40798`; the two couplings stand apart.
7. `trace_le_upto`: THE TRACE OF ONE STEP: with `ρ` the ratio of the level of the spin one half to
   its value at the first rung, at most `1.0003 (1 + 0.41305 ρ ^ 4)` times the level of the vacuum
   times the total.
8. `centred_number_lt`, `su2_coldCoupling_upto_first_rung`, `su2_coldCoupling_upto_step`.

THE PROOF. The trace, the pairs and the second moments carry one factor `ρ ^ 4`. What must stay
under the root of the bar is `0.0003 + ρ ^ 4 C` with
`C = 1.0003 · 0.41305 − (237.6 − 45.88) t ^ 4 ≤ 0.2816`, `t` the level at the first rung, so `ρ = 1`
is the worst case and gives `0.2819`, under `0.28354`.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. `0.1618759 ≤ t ≤ 0.1619` at `0.32957`; the
square of `0.2819` is `0.07947`, under `0.0804`. The numbers of the ranges and of the row sums are
exact fractions, checked apart from the kernel in `proofplan_1219/sw/interval2_1226/numbers.cjs`.

THE CONTROLS. At `β = 0` the level vanishes, `ρ = 0`, and what stays is `0.0003`. With no closed
walk taken out the end is `1.0003 · 1.41305 − 1 = 0.4135`, over the root of the bar: the 240 walks
carry the interval from `28 / 100` to the first rung.

THE FIELD IT WORKS TOWARDS. The cold schedule, the first premise of the end statement of SU(2): the
couplings from zero to the first rung as one interval.
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.ColdUpToTheFirstRung4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D (halfTotal layerOf)
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D (vacLevel)
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starSet mem_starSet)
open Aperanton.TwoLinksOfASquare4D (not_mem_starSet_of_ne)
open Aperanton.LinkOfSU2OnTheSlice4D (plaqLinks3D_injective)
open Aperanton.SquareOfTheSlice4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D
open Aperanton.SomeLinksOfASquare4D (someLinks someE mem_someLinks condList_some_eq
  su2_someE_pow_exp abs_integral_sub_mul_free_le)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf othersOf_spec mem_othersOf)
open Aperanton.CovarianceWithASquarePeeled4D (abs_cov_peel)
open Aperanton.CovarianceOfTwoFarSquares4D (FarLink)
open Aperanton.SharpCovarianceOfTwoSquares4D (abs_cov_two_squares_of_some
  farFromSome_of_farLink someLinks_all)
open Aperanton.SquaresThatShareALinkAtTheSecondWindow4D (wint_abs_centred_le)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal level_two_four_le)
open Aperanton.WalksThatRepeatLinks4D (su2_integral_walk_sq_le_rep
  su2_abs_integral_spinChar_walk_le_rep)
open Aperanton.CovarianceWithAWalk4D (abs_level_one_four_le su2_integral_walk_sq_ge_rep)
open Aperanton.SecondMomentOfAFamily4D (walkVal_update_of_not_mem)
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CentreFlipOfTheSlice4D (lineWalk cutCount_side_four integral_line_eq_zero)
open Aperanton.WindingLinesAtTheSecondWindow4D (lineLinks mutuallyFree_lineLinks
  nodup_lineWalk_side_four length_lineWalk fst_mem_lineWalk lineLinks_disjoint_of_ne
  wint_abs_le_of_sq)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (nearSet secondSet mem_nearSet
  self_mem_nearSet card_nearSet_le card_secondSet_le nearSet_subset_secondSet
  farLink_of_not_mem_secondSet no_common_link_of_not_mem_nearSet sum_sq_le_of_classes covW
  covW_comm covW_self_nonneg wint_cov_eq wint_eq_integral sqChar continuous_sqChar lineSite
  lineSite_separate lineChar continuous_lineChar covW_line_square covW_lines_of_ne
  card_same_direction WalkIdx walkFam card_plaquettes_side_four card_lines_side_four)
open Aperanton.ColdIntervalFromZero4D (even_side_four su2_integral_square_sq_le_upto)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulCUF (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The sums of the mean of a square, at every coupling up to the first rung -/

section Sums

set_option maxHeartbeats 1600000 in
-- three linear inequalities, each over some twenty hypotheses
/-- **The two sums of the mean of a square.** With `t 0 = 1` and ceilings of `t 1`, …, `t 9` and of
the remainders: the denominator from below, the numerator from both sides. -/
theorem square_sums_upto {β : ℝ} (h0 : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) {t : ℕ → ℝ}
    {τ₁ τ₂ : ℝ} (ht0 : t 0 = 1) (ht1 : |t 1| ≤ τ₁) (ht2 : |t 2| ≤ τ₂) (ht3 : |t 3| ≤ 1 / 2000)
    (ht4 : |t 4| ≤ 1 / 200000) (ht5 : |t 5| ≤ 8 / 1000) (ht6 : |t 6| ≤ 8 / 1000)
    (ht7 : |t 7| ≤ 8 / 1000) (ht8 : |t 8| ≤ 8 / 1000) (ht9 : |t 9| ≤ 8 / 1000)
    {e0 e1 : ℝ} (he0 : |e0| ≤ 8837 / 5000000000) (he1 : |e1| ≤ 2 * (8837 / 5000000000)) :
    1 - 342 / 1000 * τ₁ - 56 / 1000 * τ₂ - 1 / 100000 ≤
        ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0 ∧
      ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 ≤
        341666 / 1000000 + (11112 / 10000 * τ₁ + 348 / 1000 * τ₂ + 1 / 20000) ∧
      -(11112 / 10000 * τ₁ + 348 / 1000 * τ₂ + 1 / 20000) ≤
        ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 := by
  obtain ⟨-, u01, u02, u03, u04, u05, u06, u07, u08, u09, u10, u11, u12, u13, u14, u15, u16,
    u17, u18, u19, -⟩ := shiftPoly_upper h0 hβ2
  have hn : ∀ k m, 0 ≤ shiftPoly 8 k m β := fun k m ↦ shiftPoly_nonneg 8 k m h0
  have l00 : 1 ≤ shiftPoly 8 0 0 β := by
    refine le_trans ?_ (shiftPoly_mono 8 0 0 le_rfl h0)
    norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
  have hτ₁ : 0 ≤ τ₁ := (abs_nonneg _).trans ht1
  have hτ₂ : 0 ≤ τ₂ := (abs_nonneg _).trans ht2
  have n10 := hn 1 0
  obtain ⟨he0a, -⟩ := abs_le.mp he0
  obtain ⟨he1a, he1b⟩ := abs_le.mp he1
  have q01 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 1) u01 ht1)
  have q02 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 2) u02 ht2)
  have q03 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 3) u03 ht3)
  have q04 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 4) u04 ht4)
  have q05 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 5) u05 ht5)
  have q06 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 6) u06 ht6)
  have q07 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 7) u07 ht7)
  have q08 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 8) u08 ht8)
  have q09 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 9) u09 ht9)
  have q11 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 1) u11 ht1)
  have q12 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 2) u12 ht2)
  have q13 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 3) u13 ht3)
  have q14 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 4) u14 ht4)
  have q15 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 5) u15 ht5)
  have q16 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 6) u16 ht6)
  have q17 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 7) u17 ht7)
  have q18 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 8) u18 ht8)
  have q19 := abs_le.mp (abs_mul_le_of_nonneg (hn 1 9) u19 ht9)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [
      l00, he0a, hτ₁, hτ₂, q01.1, q02.1, q03.1, q04.1, q05.1, q06.1, q07.1, q08.1, q09.1]
  · linarith only [
      u10, he1b, hτ₁, hτ₂, q11.2, q12.2, q13.2, q14.2, q15.2, q16.2, q17.2, q18.2, q19.2]
  · linarith only [
      n10, he1a, hτ₁, hτ₂, q11.1, q12.1, q13.1, q14.1, q15.1, q16.1, q17.1, q18.1, q19.1]

/-- The difference of the coefficients of `χ² exp (β χ)` and of `0.99 exp (β χ)` at the spin
zero, from below. -/
theorem low_zero_upto {β : ℝ} (h0 : 0 ≤ β) :
    1 / 100 + 505 / 1000 * β ^ 2 ≤ shiftPoly 8 2 0 β - 99 / 100 * shiftPoly 8 0 0 β := by
  have p4 : 0 ≤ β ^ 4 := pow_nonneg h0 4
  have p6 : 0 ≤ β ^ 6 := pow_nonneg h0 6
  norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
  linarith

/-- The same difference at the spin one half: not negative, and at most `1.067 β`. -/
theorem low_one_upto {β : ℝ} (h0 : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    0 ≤ shiftPoly 8 2 1 β - 99 / 100 * shiftPoly 8 0 1 β ∧
      shiftPoly 8 2 1 β - 99 / 100 * shiftPoly 8 0 1 β ≤ 1067 / 1000 * β := by
  have b2 : β ^ 2 ≤ 1087 / 10000 := (pow_le_pow_left₀ h0 hβ2 2).trans (by norm_num)
  have p3 : 0 ≤ β ^ 3 := pow_nonneg h0 3
  have p5 : 0 ≤ β ^ 5 := pow_nonneg h0 5
  have p7 : 0 ≤ β ^ 7 := pow_nonneg h0 7
  have s3 : β ^ 3 ≤ 1087 / 10000 * β := by
    have h := mul_le_mul_of_nonneg_right b2 h0
    have e : β ^ 2 * β = β ^ 3 := by ring
    rwa [e] at h
  have s5 : β ^ 5 ≤ 1087 / 10000 * β ^ 3 := by
    have h := mul_le_mul_of_nonneg_right b2 p3
    have e : β ^ 2 * β ^ 3 = β ^ 5 := by ring
    rwa [e] at h
  have s7 : β ^ 7 ≤ 1087 / 10000 * β ^ 5 := by
    have h := mul_le_mul_of_nonneg_right b2 p5
    have e : β ^ 2 * β ^ 5 = β ^ 7 := by ring
    rwa [e] at h
  constructor
  · norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
    linarith
  · norm_num [shiftPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]
    linarith

set_option maxHeartbeats 1600000 in
-- one linear inequality over some thirty hypotheses
/-- **The sum of the second moment of a square, from below**: at least `0.99` times the
denominator. -/
theorem square_sq_low_upto {β : ℝ} (h0 : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) {t : ℕ → ℝ}
    (ht0 : t 0 = 1) (ht1 : |t 1| ≤ 6803 / 100000) (ht2 : |t 2| ≤ 9 / 10000)
    (ht3 : |t 3| ≤ 1 / 2000) (ht4 : |t 4| ≤ 1 / 200000) (ht5 : |t 5| ≤ 8 / 1000)
    (ht6 : |t 6| ≤ 8 / 1000) (ht7 : |t 7| ≤ 8 / 1000) (ht8 : |t 8| ≤ 8 / 1000)
    (ht9 : |t 9| ≤ 8 / 1000) {e0 e2 : ℝ} (he0 : |e0| ≤ 8837 / 5000000000)
    (he2 : |e2| ≤ 4 * (8837 / 5000000000)) :
    99 / 100 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) ≤
      ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 := by
  obtain ⟨-, -, u02, u03, u04, u05, u06, u07, u08, u09, -, -, -, -, -, -, -, -, -, -, -, -, u22,
    u23, u24, u25, u26, u27, u28, u29⟩ := shiftPoly_upper h0 hβ2
  have hn : ∀ k m, 0 ≤ shiftPoly 8 k m β := fun k m ↦ shiftPoly_nonneg 8 k m h0
  obtain ⟨-, he0b⟩ := abs_le.mp he0
  obtain ⟨he2a, -⟩ := abs_le.mp he2
  have q02 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 2) u02 ht2)
  have q03 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 3) u03 ht3)
  have q04 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 4) u04 ht4)
  have q05 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 5) u05 ht5)
  have q06 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 6) u06 ht6)
  have q07 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 7) u07 ht7)
  have q08 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 8) u08 ht8)
  have q09 := abs_le.mp (abs_mul_le_of_nonneg (hn 0 9) u09 ht9)
  have q22 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 2) u22 ht2)
  have q23 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 3) u23 ht3)
  have q24 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 4) u24 ht4)
  have q25 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 5) u25 ht5)
  have q26 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 6) u26 ht6)
  have q27 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 7) u27 ht7)
  have q28 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 8) u28 ht8)
  have q29 := abs_le.mp (abs_mul_le_of_nonneg (hn 2 9) u29 ht9)
  have d0 := low_zero_upto h0
  obtain ⟨d1', d1⟩ := low_one_upto h0 hβ2
  have a1 := (abs_le.mp (abs_mul_le_of_nonneg d1' d1 ht1)).1
  have hq : 14 / 100 * β - 49 / 10000 ≤ β ^ 2 := by
    have h := sq_nonneg (β - 7 / 100)
    have e : (β - 7 / 100) ^ 2 = β ^ 2 - 14 / 100 * β + 49 / 10000 := by ring
    linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
  linarith only [hβ2, d0, a1, hq, he0b, he2a, q02.2, q03.2, q04.2, q05.2, q06.2, q07.2, q08.2,
    q09.2, q22.1, q23.1, q24.1, q25.1, q26.1, q27.1, q28.1, q29.1]

/-- A quotient near a number, from the denominator from below and the numerator from both
sides. -/
theorem abs_div_sub_le {A B s P Q c ω : ℝ} (hs : 0 < s) (ha : s ≤ B) (hb : A ≤ P) (hb' : -Q ≤ A)
    (h1 : 0 ≤ ω + c) (h2 : 0 ≤ ω - c) (hhi : P ≤ (ω + c) * s) (hlo : Q ≤ (ω - c) * s) :
    |A / B - c| ≤ ω := by
  have hB : 0 < B := hs.trans_le ha
  have u1 : A / B ≤ ω + c :=
    (div_le_iff₀ hB).mpr (hb.trans (hhi.trans (mul_le_mul_of_nonneg_left ha h1)))
  have u2 : -(ω - c) ≤ A / B := by
    refine (le_div_iff₀ hB).mpr ?_
    have h3 := mul_le_mul_of_nonneg_left ha h2
    have e : -(ω - c) * B = -((ω - c) * B) := neg_mul _ _
    rw [e]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Sums

/-! ## Section 2. The mean of a square over three or four of its links, at every field -/

section Ranges

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The sums of the means of a square over three or more of its links**, at every coupling up to
the first rung: the numbers `t 1`, …, `t 9` of the levels and the remainders have ceilings, and the
mean over the links of `χ ^ k exp (β χ)` is a sum over them, for `k ≤ 2`. -/
theorem some_links_sums (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) (V : Link3D M → SU2Group)
    {is : List (Fin 4)} (hnd : is.Nodup) (h3 : 3 ≤ is.length) :
    ∃ (t : ℕ → ℝ) (Z : ℝ) (e : ℕ → ℝ), 0 < Z ∧ t 0 = 1 ∧
      |t 1| ≤ 2 * (42944 / 100000) ^ is.length ∧ |t 2| ≤ 3 * (13132 / 100000) ^ is.length ∧
      |t 3| ≤ 1 / 2000 ∧ |t 4| ≤ 1 / 200000 ∧ |t 5| ≤ 8 / 1000 ∧ |t 6| ≤ 8 / 1000 ∧
      |t 7| ≤ 8 / 1000 ∧ |t 8| ≤ 8 / 1000 ∧ |t 9| ≤ 8 / 1000 ∧
      ∀ k : ℕ, |e k| ≤ 2 ^ k * (8837 / 5000000000) ∧ (k ≤ 2 →
        someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ k * Real.exp (β * χ g)) V =
          Z * (∑ m ∈ Finset.range 10, shiftPoly 8 k m β * t m + e k)) := by
  have hK : 2 * β ≤ (((8 : ℕ) : ℝ) + 1) / 2 := by
    norm_num
    linarith
  obtain ⟨t, Z, hZ, ht0, htb, hrep⟩ := su2_someE_pow_exp hM hM3 hβ p V hnd (K := 8) hK
  choose e he hE using hrep
  have hprod : ∀ (m : ℕ) (ρ : ℝ),
      (∀ κ : ℝ, 0 ≤ κ → κ ≤ 98871 / 100000 → |spinLevel m κ| ≤ ρ) →
      |t m| ≤ ((m : ℝ) + 1) * ρ ^ is.length := fun m ρ h ↦
    htb m ρ fun κ hκ0 hκ3 ↦ h κ hκ0 (by linarith)
  have hcube : ∀ (m : ℕ) (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 →
      (∀ κ : ℝ, 0 ≤ κ → κ ≤ 98871 / 100000 → |spinLevel m κ| ≤ ρ) →
      |t m| ≤ ((m : ℝ) + 1) * ρ ^ 3 := fun m ρ hρ0 hρ1 h ↦
    (hprod m ρ h).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 h3) (by positivity))
  have ht1 : |t 1| ≤ 2 * (42944 / 100000) ^ is.length :=
    (hprod 1 (42944 / 100000) fun κ hκ0 hκ1 ↦ by
      rw [abs_of_nonneg (spinLevel_one_nonneg hκ0)]
      exact level_one_le hκ0 hκ1).trans (le_of_eq (by norm_num))
  have ht2 : |t 2| ≤ 3 * (13132 / 100000) ^ is.length :=
    (hprod 2 (13132 / 100000) fun κ hκ0 hκ1 ↦ level_two_le hκ0 hκ1).trans
      (le_of_eq (by norm_num))
  have ht3 : |t 3| ≤ 1 / 2000 :=
    (hcube 3 (1 / 20) (by norm_num) (by norm_num)
      fun κ hκ0 hκ1 ↦ level_three_le hκ0 hκ1).trans (by norm_num)
  have ht4 : |t 4| ≤ 1 / 200000 :=
    (hcube 4 (1 / 100) (by norm_num) (by norm_num)
      fun κ hκ0 hκ1 ↦ level_four_le hκ0 hκ1).trans (by norm_num)
  have ht5 : |t 5| ≤ 8 / 1000 :=
    (hcube 5 (9 / 100) (by norm_num) (by norm_num) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht6 : |t 6| ≤ 8 / 1000 :=
    (hcube 6 (9 / 100) (by norm_num) (by norm_num) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht7 : |t 7| ≤ 8 / 1000 :=
    (hcube 7 (9 / 100) (by norm_num) (by norm_num) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht8 : |t 8| ≤ 8 / 1000 :=
    (hcube 8 (9 / 100) (by norm_num) (by norm_num) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have ht9 : |t 9| ≤ 8 / 1000 :=
    (hcube 9 (9 / 100) (by norm_num) (by norm_num) fun κ hκ0 hκ1 ↦
      level_high_le hκ0 hκ1 (by norm_num) (by norm_num)).trans (by norm_num)
  have hε : 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ 8837 / 5000000000 := by
    have hp : (2 * β) ^ 8 ≤ (2 * (32957 / 100000)) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 8
    calc 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ)
        ≤ 2 * (2 * (32957 / 100000)) ^ 8 / ((8 : ℕ).factorial : ℝ) :=
          div_factorial_le (by linarith) 8
      _ ≤ 8837 / 5000000000 := by norm_num [Nat.factorial]
  exact ⟨t, Z, e, hZ, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, fun k ↦
    ⟨(he k).trans (mul_le_mul_of_nonneg_left hε (by positivity)),
      fun hk ↦ hE k 10 (by omega)⟩⟩

/-- The mean of a power of the character of a square over some of its links, as a quotient. -/
theorem condList_some_pow (hM3 : ∀ a, 3 ≤ M a) (β : ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) (k : ℕ) (V : Link3D M → SU2Group) :
    condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ k) V =
      someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ k * Real.exp (β * χ g)) V /
        someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have h := condList_some_eq SU2Group hM3 hpos p is (fun g ↦ χ g ^ k) V
  have eb : (fun g : SU2Group ↦ χ g ^ 0 * Real.exp (β * χ g)) =
      fun g ↦ wilsonP χ β (spatPlane p.2) g := by
    funext g
    rw [pow_zero, one_mul]
  rw [eb]
  exact h

/-- **The range of the mean of a square over three or more of its links, at every field**, from
two inequalities between numbers. -/
theorem some_links_range (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) (V : Link3D M → SU2Group)
    {is : List (Fin 4)} (hnd : is.Nodup) (h3 : 3 ≤ is.length) {τ₁ τ₂ c ω : ℝ}
    (h1 : 2 * (42944 / 100000) ^ is.length ≤ τ₁) (h2 : 3 * (13132 / 100000) ^ is.length ≤ τ₂)
    (hs : 0 < 1 - 342 / 1000 * τ₁ - 56 / 1000 * τ₂ - 1 / 100000)
    (hc1 : 0 ≤ ω + c) (hc2 : 0 ≤ ω - c)
    (hhi : 341666 / 1000000 + (11112 / 10000 * τ₁ + 348 / 1000 * τ₂ + 1 / 20000) ≤
      (ω + c) * (1 - 342 / 1000 * τ₁ - 56 / 1000 * τ₂ - 1 / 100000))
    (hlo : 11112 / 10000 * τ₁ + 348 / 1000 * τ₂ + 1 / 20000 ≤
      (ω - c) * (1 - 342 / 1000 * τ₁ - 56 / 1000 * τ₂ - 1 / 100000)) :
    |condList SU2Group (wilsonP χ β) (someLinks p is)
      (fun V ↦ χ (plaquetteHolonomy3D V p)) V - c| ≤ ω := by
  obtain ⟨t, Z, e, hZ, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, he⟩ :=
    some_links_sums hM hM3 hβ hβ2 p V hnd h3
  have he0 := (he 0).1
  rw [pow_zero, one_mul] at he0
  have he1 := (he 1).1
  rw [pow_one] at he1
  obtain ⟨a, b, b'⟩ := square_sums_upto hβ hβ2 ht0 (ht1.trans h1) (ht2.trans h2) ht3 ht4 ht5
    ht6 ht7 ht8 ht9 he0 he1
  have e1 : (fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p)) =
      fun V ↦ χ (plaquetteHolonomy3D V p) ^ 1 := by
    funext V
    rw [pow_one]
  rw [e1, condList_some_pow hM3 β p is 1 V, (he 1).2 (by norm_num), (he 0).2 (by norm_num),
    mul_div_mul_left _ _ hZ.ne']
  exact abs_div_sub_le hs a b b' hc1 hc2 hhi hlo

/-- **The mean of a square over its four links, at every field**: within `0.25275` of
`0.17495`. -/
theorem four_links_range_upto (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) (V : Link3D M → SU2Group) :
    |condList SU2Group (wilsonP χ β) (someLinks p [0, 1, 2, 3])
      (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 17495 / 100000| ≤ 25275 / 100000 :=
  some_links_range hM hM3 hβ hβ2 p V (by decide) (by decide) (τ₁ := 6803 / 100000)
    (τ₂ := 9 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **The mean of a square over three of its links, at every field**: within `0.3695` of
`0.1807`. -/
theorem three_links_range_upto (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) (j : Fin 4) (V : Link3D M → SU2Group) :
    |condList SU2Group (wilsonP χ β) (someLinks p (othersOf j))
      (fun V ↦ χ (plaquetteHolonomy3D V p)) V - 1807 / 10000| ≤ 3695 / 10000 := by
  have hl := (othersOf_spec j).2
  exact some_links_range hM hM3 hβ hβ2 p V (othersOf_spec j).1 hl.ge (τ₁ := 1584 / 10000)
    (τ₂ := 68 / 10000) (by rw [hl]; norm_num) (by rw [hl]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The mean of the square of the character of a square over its four links, at every field**:
at least `0.99`. -/
theorem square_sq_mean_ge_upto (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) (V : Link3D M → SU2Group) :
    99 / 100 ≤ condList SU2Group (wilsonP χ β) (sqLinks p)
      (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V := by
  obtain ⟨t, Z, e, hZ, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, he⟩ :=
    some_links_sums hM hM3 hβ hβ2 p V (is := [0, 1, 2, 3]) (by decide) (by decide)
  have he0 := (he 0).1
  rw [pow_zero, one_mul] at he0
  have he1 := (he 1).1
  rw [pow_one] at he1
  have he2 : |e 2| ≤ 4 * (8837 / 5000000000) := (he 2).1.trans (le_of_eq (by norm_num))
  have t1 : |t 1| ≤ 6803 / 100000 := ht1.trans (by norm_num)
  have t2 : |t 2| ≤ 9 / 10000 := ht2.trans (by norm_num)
  obtain ⟨a, -, -⟩ := square_sums_upto hβ hβ2 ht0 t1 t2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 he0 he1
  have h := square_sq_low_upto hβ hβ2 ht0 t1 t2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 he0 he2
  rw [← someLinks_all p, condList_some_pow hM3 β p [0, 1, 2, 3] 2 V, (he 2).2 le_rfl,
    (he 0).2 (by norm_num), mul_div_mul_left _ _ hZ.ne']
  exact (le_div_iff₀ (lt_of_lt_of_le (by norm_num) a)).mpr h

/-- **The second moment of a square under the law of the slice, from below.** -/
theorem integral_square_sq_ge_upto (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) :
    99 / 100 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hW0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V :=
    spatW_nonneg SU2Group fun q g ↦ (hpos q g).le
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) ^ 2 :=
    ((continuous_charPlaq SU2Group su2FundRep).comp
      (continuous_plaquetteHolonomy3D SU2Group p)).pow 2
  have hC := continuous_condList SU2Group hw hpos (sqLinks p) hX
  have h := integral_condList SU2Group hw hpos (sqLinks p) hX (Φ := fun _ ↦ 1) continuous_const
    (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at h
  rw [h, ← integral_const_mul]
  refine integral_mono
    ((continuous_const.mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hC.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun V ↦ ?_
  exact mul_le_mul_of_nonneg_right (square_sq_mean_ge_upto hM hM3 hβ hβ2 p V) (hW0 V)

end Ranges

/-! ## Section 3. The covariances of the characters of two squares -/

section Covariances

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The total of the weight of the slice is not negative. -/
theorem total_nonneg (β : ℝ) :
    0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  integral_nonneg fun V ↦ spatW_nonneg SU2Group (fun q g ↦ (wilsonP_pos β q g).le) V

/-- **The variance of the character of a square, at every coupling up to the first rung**: at most
`1.0747 q²`. -/
theorem square_variance_le_upto (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) :
    (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      10747 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have h := su2_integral_square_sq_le_upto hM hM3 hβ hβ2 p (Φ := fun _ ↦ 1) continuous_const
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
  simp only [mul_one, one_mul] at h
  have h1 := mul_le_mul_of_nonneg_left h (total_nonneg (M := M) β)
  have h2 := sq_nonneg (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
    ∂(sliceHaar3D SU2Group M))
  refine (sub_le_self _ h2).trans (h1.trans (le_of_eq ?_))
  ring

/-- **Two squares, from the range of one mean and the variance of the other.** When no link of `p'`
is one of the links of `p` at the places `is`, and the mean of `χ_p` over those links is within `ω`
of `c` at every field, the covariance is at most `1.0367 ω q²`. -/
theorem abs_cov_one_range (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (p p' : Plaquette3D M) (is : List (Fin 4)) {c ω : ℝ} (hω : 0 ≤ ω)
    (h1 : ∀ i ∈ is, ∀ k, plaqLinks3D p' k ≠ plaqLinks3D p i)
    (hm : ∀ V, |condList SU2Group (wilsonP χ β) (someLinks p is)
      (fun V ↦ χ (plaquetteHolonomy3D V p)) V - c| ≤ ω) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      ω * (10367 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hWp : ∀ V : Link3D M → SU2Group, 0 < spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    unfold spatW
    exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hX' : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p') :=
    (continuous_charPlaq SU2Group su2FundRep).comp
      (continuous_plaquetteHolonomy3D SU2Group p')
  have hfree : ∀ e ∈ someLinks p is, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      χ (plaquetteHolonomy3D (Function.update V e x) p') =
        χ (plaquetteHolonomy3D V p') := by
    intro e he V x
    obtain ⟨i, hi, rfl⟩ := mem_someLinks.mp he
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (h1 i hi 0), Function.update_of_ne (h1 i hi 1),
      Function.update_of_ne (h1 i hi 2), Function.update_of_ne (h1 i hi 3)]
  have hΨc : Continuous fun V : Link3D M → SU2Group ↦
      (1 : ℝ) * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          χ (plaquetteHolonomy3D V p') -
        ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M)) :=
    continuous_const.mul ((continuous_const.mul hX').sub continuous_const)
  have hpeel := abs_cov_peel SU2Group hw hX (F := fun _ ↦ 1) continuous_const hX' (c := c)
    (ω := ω) (abs_integral_sub_mul_free_le SU2Group hw hpos (someLinks p is) hX hΨc
      (fun e he V x ↦ by simp only [hfree e he V x]) hm)
  simp only [mul_one, one_mul, sub_self, abs_zero, mul_zero, add_zero] at hpeel
  have hG := wint_abs_centred_le hW hWp hX' (σ := 10367 / 10000) (v := 10747 / 10000)
    (by norm_num) (by norm_num) (square_variance_le_upto hM hM3 hβ hβ2 p')
  calc _ ≤ ω * ∫ V, |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          χ (plaquetteHolonomy3D V p') -
        ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M)| * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := hpeel
    _ ≤ ω * (10367 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) :=
      mul_le_mul_of_nonneg_left hG hω
    _ = ω * (10367 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by ring

/-- **Two far squares, at every coupling up to the first rung**: the covariance is at most
`0.25275² q²`. -/
theorem abs_cov_far_upto (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (p p' : Plaquette3D M)
    (hfar : ∀ i, FarLink p (plaqLinks3D p' i)) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      25275 / 100000 * (25275 / 100000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 :=
  abs_cov_two_squares_of_some hM3 (fun q ↦ continuous_wilsonP β q)
    (fun _ _ ↦ Real.exp_pos _) p p' [0, 1, 2, 3] [0, 1, 2, 3]
    (continuous_charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    (fun i _ k ↦ ((hfar k).ne_link i).symm)
    (fun i' _ ↦ farFromSome_of_farLink (hfar i') _) (by norm_num)
    (four_links_range_upto hM hM3 hβ hβ2 p) (four_links_range_upto hM hM3 hβ hβ2 p')

end Covariances

/-! ## Section 4. The sum over the pairs of the closed walks of four links -/

section Rows

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The row of a square, at every coupling up to the first rung**: the sum over the squares of the
squares of the covariances with one square. -/
theorem sum_covW_square_row_upto (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) :
    ∑ p' : Plaquette3D M, covW β (sqChar p) (sqChar p') ^ 2 ≤
      ((Fintype.card (Plaquette3D M) : ℝ) * (25275 / 100000 * (25275 / 100000)) ^ 2 +
        121 * ((25275 / 100000 * (10367 / 10000)) ^ 2 -
          (25275 / 100000 * (25275 / 100000)) ^ 2) +
        13 * ((3695 / 10000 * (10367 / 10000)) ^ 2 -
          (25275 / 100000 * (10367 / 10000)) ^ 2) +
        ((10747 / 10000) ^ 2 - (3695 / 10000 * (10367 / 10000)) ^ 2)) *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4 := by
  have hI2 : (0 : ℝ) ≤
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := sq_nonneg _
  have hI4 : (0 : ℝ) ≤
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 4 := by positivity
  have hF : ∀ p' : Plaquette3D M, p' ∉ secondSet p → |covW β (sqChar p) (sqChar p')| ≤
      25275 / 100000 * (25275 / 100000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := fun p' hp' ↦
    abs_cov_far_upto hM hM3 hβ hβ2 p p' (farLink_of_not_mem_secondSet hp')
  have hN : ∀ p' : Plaquette3D M, p' ∉ nearSet p → |covW β (sqChar p) (sqChar p')| ≤
      25275 / 100000 * (10367 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := fun p' hp' ↦
    abs_cov_one_range hM hM3 hβ hβ2 p p' [0, 1, 2, 3] (by norm_num)
      (fun i _ k ↦ no_common_link_of_not_mem_nearSet hp' i k)
      (four_links_range_upto hM hM3 hβ hβ2 p)
  have hC : ∀ p' ∈ nearSet p, p' ≠ p → |covW β (sqChar p) (sqChar p')| ≤
      3695 / 10000 * (10367 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
    intro p' hp' hne
    obtain ⟨j, hj⟩ := mem_nearSet.mp hp'
    refine abs_cov_one_range hM hM3 hβ hβ2 p p' (othersOf j) (by norm_num) (fun i hi k hk ↦ ?_)
      (three_links_range_upto hM hM3 hβ hβ2 p j)
    exact not_mem_starSet_of_ne hM3 hne (Ne.symm ((mem_othersOf i j).mp hi)) hj
      (mem_starSet.mpr ⟨k, hk⟩)
  have hD : |covW β (sqChar p) (sqChar p)| ≤
      10747 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
    rw [abs_of_nonneg (covW_self_nonneg β (continuous_sqChar p))]
    have h := square_variance_le_upto hM hM3 hβ hβ2 p
    simp only [pow_two] at h ⊢
    exact h
  have h := sum_sq_le_of_classes (fun p' : Plaquette3D M ↦ covW β (sqChar p) (sqChar p')) p
    (nearSet p) (secondSet p) (self_mem_nearSet p) (nearSet_subset_secondSet p) hF hN hC hD
  have h2 : ((secondSet p).card : ℝ) ≤ 121 := by exact_mod_cast card_secondSet_le p
  have h1 : ((nearSet p).card : ℝ) ≤ 13 := by exact_mod_cast card_nearSet_le p
  have b2 := mul_le_mul_of_nonneg_right h2 hI4
  have b1 := mul_le_mul_of_nonneg_right h1 hI4
  refine h.trans ?_
  linarith

end Rows

section Lines

/-- The links of a line of the slice of side four: mutually free, different, on the line, four. -/
theorem line_free (s : Site3D M4) (a : Fin 3) :
    MutuallyFree (lineLinks s a 4) ∧
      (((lineWalk s a 4).map Prod.fst).filter (· ∈ lineLinks s a 4)).Nodup ∧
      (∀ e ∈ lineLinks s a 4, e ∈ (lineWalk s a 4).map Prod.fst) ∧
      (lineLinks s a 4).card = 4 := by
  refine ⟨mutuallyFree_lineLinks (fun _ ↦ by norm_num) s a 4,
    (nodup_lineWalk_side_four s a).filter _, fun e he ↦ List.mem_toFinset.mp he, ?_⟩
  unfold lineLinks
  rw [List.toFinset_card_of_nodup (nodup_lineWalk_side_four s a), List.length_map,
    length_lineWalk]

/-- **The second moment of a line of the slice of side four, at every coupling up to the first
rung**: between `0.99` and `1.0052`. -/
theorem line_sq_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) (s : Site3D M4)
    (a : Fin 3) :
    99 / 100 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        ∫ V, χ (walkVal (lineWalk s a 4) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) ∧
      ∫ V, χ (walkVal (lineWalk s a 4) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) ≤
        10052 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  obtain ⟨hT, hnd, hTg, hcard⟩ := line_free s a
  have hq := total_nonneg (M := M4) β
  have h1 := su2_integral_walk_sq_ge_rep even_side_four hβ hT hnd hTg (Φ := fun _ ↦ 1)
    continuous_const (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one) (u := 2035 / 10000)
    fun κ h0 h4 ↦ level_two_four_le h0 (by linarith)
  have h2 := su2_integral_walk_sq_le_rep even_side_four hβ hT hnd hTg (Φ := fun _ ↦ 1)
    continuous_const (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one) (u := 2035 / 10000)
    fun κ h0 h4 ↦ level_two_four_le h0 (by linarith)
  simp only [mul_one, one_mul] at h1 h2
  rw [hcard] at h1 h2
  exact ⟨(mul_le_mul_of_nonneg_right (by norm_num) hq).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right (by norm_num) hq)⟩

/-- **The covariance of two lines of one direction, at every coupling up to the first rung**: at
most `0.1525 q²`. -/
theorem abs_covW_parallel_lines_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (a : Fin 3) {u v u' v' : ZMod (2 * 2)} (h : (u, v) ≠ (u', v')) :
    |covW β (lineChar (a, u, v)) (lineChar (a, u', v'))| ≤
      1525 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
  obtain ⟨b, hb, hs⟩ := lineSite_separate (a := a) h
  obtain ⟨hT, hnd, hTg, hcard⟩ := line_free (lineSite a u v) a
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hW : Continuous fun V : Link3D M4 → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hW0 : ∀ V : Link3D M4 → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V :=
    spatW_nonneg SU2Group fun q g ↦ (wilsonP_pos β q g).le
  have hq := total_nonneg (M := M4) β
  have hX' : Continuous fun V : Link3D M4 → SU2Group ↦
      χ (walkVal (lineWalk (lineSite a u' v') a 4) V) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal _)
  have hdisj := lineLinks_disjoint_of_ne hb hs 4 4
  have h1 := su2_abs_integral_spinChar_walk_le_rep even_side_four hβ 1 hT hnd hTg
    (Φ := fun V ↦ χ (walkVal (lineWalk (lineSite a u' v') a 4) V)) hX'
    (fun e he V x ↦ by rw [walkVal_update_of_not_mem (hdisj e he) V x]) (u := 5251 / 10000)
    fun κ h0 h4 ↦ abs_level_one_four_le h0 (by linarith)
  simp only [spinChar_one] at h1
  rw [hcard] at h1
  have h2 := wint_abs_le_of_sq hW hW0 hX' (σ := 10026 / 10000) (by norm_num)
    ((line_sq_upto hβ hβ2 (lineSite a u' v') a).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) hq))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h0 := integral_line_eq_zero (M := M4) a 0 4 (lineSite a u v)
    (cutCount_side_four 0 _) β
  have e : covW β (lineChar (a, u, v)) (lineChar (a, u', v')) =
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) *
        ∫ V, χ (walkVal (lineWalk (lineSite a u v) a 4) V) *
          χ (walkVal (lineWalk (lineSite a u' v') a 4) V) * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) := by
    change _ - (∫ V, χ (walkVal (lineWalk (lineSite a u v) a 4) V) *
      spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) * _ = _
    rw [h0, zero_mul, sub_zero]
    rfl
  rw [e, abs_mul, abs_of_nonneg hq]
  refine (mul_le_mul_of_nonneg_left h3 hq).trans ?_
  have hn : (5251 / 10000 : ℝ) ^ 4 * (((1 : ℕ) : ℝ) + 1) * (10026 / 10000) ≤ 1525 / 10000 := by
    norm_num
  calc (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) *
        ((5251 / 10000 : ℝ) ^ 4 * (((1 : ℕ) : ℝ) + 1) *
          (10026 / 10000 *
            ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)))
      = (5251 / 10000 : ℝ) ^ 4 * (((1 : ℕ) : ℝ) + 1) * (10026 / 10000) *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by ring
    _ ≤ 1525 / 10000 *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 :=
        mul_le_mul_of_nonneg_right hn (sq_nonneg _)

/-- The covariance of a line with itself, at every coupling up to the first rung. -/
theorem covW_lineChar_self_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) :
    covW β (lineChar ℓ) (lineChar ℓ) ≤
      10052 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
  have h := (line_sq_upto hβ hβ2 (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1).2
  have h1 := mul_le_mul_of_nonneg_left h (total_nonneg (M := M4) β)
  have h2 := mul_self_nonneg (∫ V, lineChar ℓ V * spatW SU2Group (wilsonP χ β) V
    ∂(sliceHaar3D SU2Group M4))
  have e : ∫ V, lineChar ℓ V * lineChar ℓ V * spatW SU2Group (wilsonP χ β) V
      ∂(sliceHaar3D SU2Group M4) =
      ∫ V, χ (walkVal (lineWalk (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1 4) V) ^ 2 *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change lineChar ℓ V * lineChar ℓ V * spatW SU2Group (wilsonP χ β) V =
        lineChar ℓ V ^ 2 * spatW SU2Group (wilsonP χ β) V
      rw [pow_two])
  unfold covW
  rw [e]
  refine (sub_le_self _ h2).trans (h1.trans (le_of_eq ?_))
  ring

/-- **The row of a line, at every coupling up to the first rung**: the sum over the 48 lines of the
squares of the covariances with one line. -/
theorem sum_covW_line_row_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) :
    ∑ ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2), covW β (lineChar ℓ) (lineChar ℓ') ^ 2 ≤
      ((10052 / 10000) ^ 2 + 15 * (1525 / 10000) ^ 2) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4 := by
  obtain ⟨a, u, v⟩ := ℓ
  have hI2 : (0 : ℝ) ≤
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := sq_nonneg _
  have hF : ∀ y : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
      y ∉ (Finset.univ.filter fun ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2) ↦ ℓ'.1 = a) →
      |covW β (lineChar (a, u, v)) (lineChar y)| ≤
        0 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
    intro y hy
    have hd : y.1 ≠ a := fun hd ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hd⟩)
    rw [covW_lines_of_ne β (ℓ := (a, u, v)) (ℓ' := y) hd, abs_zero]
    exact le_of_eq (zero_mul _).symm
  have hN : ∀ y : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
      y ∉ ({(a, u, v)} : Finset (Fin 3 × ZMod (2 * 2) × ZMod (2 * 2))) →
      |covW β (lineChar (a, u, v)) (lineChar y)| ≤
        1525 / 10000 *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
    intro y hy
    have hne : y ≠ (a, u, v) := fun hne ↦ hy (Finset.mem_singleton.mpr hne)
    by_cases hd : y.1 = a
    · obtain ⟨a', u', v'⟩ := y
      have hd' : a' = a := hd
      rw [hd'] at hne ⊢
      have huv : (u, v) ≠ (u', v') := fun huv ↦
        hne (by rw [(Prod.mk.inj huv).1, (Prod.mk.inj huv).2])
      exact abs_covW_parallel_lines_upto hβ hβ2 a huv
    · rw [covW_lines_of_ne β (ℓ := (a, u, v)) (ℓ' := y) hd, abs_zero]
      exact mul_nonneg (by norm_num) hI2
  have hC : ∀ y ∈ ({(a, u, v)} : Finset (Fin 3 × ZMod (2 * 2) × ZMod (2 * 2))),
      y ≠ (a, u, v) → |covW β (lineChar (a, u, v)) (lineChar y)| ≤
        1525 / 10000 *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 :=
    fun y hy hne ↦ absurd (Finset.mem_singleton.mp hy) hne
  have hD : |covW β (lineChar (a, u, v)) (lineChar (a, u, v))| ≤
      10052 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
    rw [abs_of_nonneg (covW_self_nonneg β (continuous_lineChar (a, u, v)))]
    exact covW_lineChar_self_upto hβ hβ2 (a, u, v)
  have h := sum_sq_le_of_classes
    (fun y : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2) ↦ covW β (lineChar (a, u, v)) (lineChar y))
    (a, u, v) {(a, u, v)}
    (Finset.univ.filter fun ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2) ↦ ℓ'.1 = a)
    (Finset.mem_singleton_self _)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
    hF hN hC hD
  have h2 : (((Finset.univ.filter
      fun ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2) ↦ ℓ'.1 = a).card : ℕ) : ℝ) = 16 := by
    rw [card_same_direction a]
    norm_num
  rw [h2, Finset.card_singleton, Nat.cast_one] at h
  refine h.trans ?_
  linarith

/-- **THE SUM OVER THE PAIRS, AT EVERY COUPLING UP TO THE FIRST RUNG.** On the slice of side four,
over the pairs of the 192 squares and the 48 lines, the sum of the squares of the covariances is at
most `45.88 ^ 2` times the fourth power of the total. -/
theorem sum_covW_walkFam_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    ∑ i : WalkIdx, ∑ j : WalkIdx, covW β (walkFam i) (walkFam j) ^ 2 ≤
      (4588 / 100) ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4 := by
  have hI4 : (0 : ℝ) ≤
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4 := by positivity
  have hsq : ∀ p : Plaquette3D M4,
      ∑ j : WalkIdx, covW β (walkFam (Sum.inl p)) (walkFam j) ^ 2 ≤
        1062058 / 100000 *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4 := by
    intro p
    rw [Fintype.sum_sum_type]
    have h0 : ∑ ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
        covW β (walkFam (Sum.inl p)) (walkFam (Sum.inr ℓ')) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ℓ' _ ↦ by
        have e : covW β (walkFam (Sum.inl p)) (walkFam (Sum.inr ℓ')) = 0 := by
          rw [covW_comm]
          exact covW_line_square β ℓ' p
        rw [e]
        norm_num
    rw [h0, add_zero]
    have h := sum_covW_square_row_upto (M := M4) even_side_four (fun _ ↦ by norm_num) hβ hβ2 p
    rw [card_plaquettes_side_four] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) hI4)
  have hln : ∀ ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
      ∑ j : WalkIdx, covW β (walkFam (Sum.inr ℓ)) (walkFam j) ^ 2 ≤
        135928 / 100000 *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4 := by
    intro ℓ
    rw [Fintype.sum_sum_type]
    have h0 : ∑ p' : Plaquette3D M4,
        covW β (walkFam (Sum.inr ℓ)) (walkFam (Sum.inl p')) ^ 2 = 0 :=
      Finset.sum_eq_zero fun p' _ ↦ by
        have e : covW β (walkFam (Sum.inr ℓ)) (walkFam (Sum.inl p')) = 0 :=
          covW_line_square β ℓ p'
        rw [e]
        norm_num
    rw [h0, zero_add]
    exact (sum_covW_line_row_upto hβ hβ2 ℓ).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hI4)
  rw [Fintype.sum_sum_type]
  refine (add_le_add (Finset.sum_le_sum fun p _ ↦ hsq p)
    (Finset.sum_le_sum fun ℓ _ ↦ hln ℓ)).trans ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    card_plaquettes_side_four, card_lines_side_four]
  simp only [nsmul_eq_mul]
  push_cast
  linarith

end Lines

/-! ## Section 5. The closed walks of four links as walks -/

section Walks

/-- The closed walk of four steps of an index: round a square, or along a line. -/
def walkG : WalkIdx → List (Link3D M4 × Bool) :=
  Sum.elim
    (fun p ↦ walkOf p.1 [(p.2.1.1, false), (p.2.1.2, false), (p.2.1.1, true), (p.2.1.2, true)])
    fun ℓ ↦ lineWalk (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1 4

/-- The site where the closed walk of an index starts. -/
def walkStart : WalkIdx → Site3D M4 :=
  Sum.elim (fun p ↦ p.1) fun ℓ ↦ lineSite ℓ.1 ℓ.2.1 ℓ.2.2

theorem four_ones : ∀ x : ZMod (2 * 2), x + 1 + 1 + 1 + 1 = x := by decide

/-- Four steps along one direction of the slice of side four come back. -/
theorem shift_four (s : Site3D M4) (a : Fin 3) :
    shiftSite3D (shiftSite3D (shiftSite3D (shiftSite3D s a) a) a) a = s := by
  have hs : ∀ t : Site3D M4, shiftSite3D t a a = t a + 1 := fun t ↦ by
    unfold shiftSite3D
    exact Function.update_self _ _ _
  have hn : ∀ (t : Site3D M4) (b : Fin 3), b ≠ a → shiftSite3D t a b = t b := fun t b hb ↦ by
    unfold shiftSite3D
    exact Function.update_of_ne hb _ _
  funext b
  by_cases h : b = a
  · rw [h, hs, hs, hs, hs]
    exact four_ones (s a)
  · rw [hn _ b h, hn _ b h, hn _ b h, hn _ b h]

/-- The walk of an index is closed. -/
theorem chained_walkG : ∀ i : WalkIdx, Chained (walkStart i) (walkG i) (walkStart i) := by
  intro i
  rcases i with p | ℓ
  · have h := chained_walkOf
      [(p.2.1.1, false), (p.2.1.2, false), (p.2.1.1, true), (p.2.1.2, true)] p.1
    have he : endOf p.1
        [(p.2.1.1, false), (p.2.1.2, false), (p.2.1.1, true), (p.2.1.2, true)] = p.1 := by
      simp only [endOf, disp_fwd, disp_bwd]
      abel
    rw [he] at h
    exact h
  · exact ⟨rfl, rfl, rfl, rfl, shift_four (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1⟩

/-- The links of the walk round a square are the four links of the square. -/
theorem links_walkG_square (p : Plaquette3D M4) :
    (walkG (Sum.inl p)).map Prod.fst = ([0, 1, 2, 3] : List (Fin 4)).map (plaqLinks3D p) :=
  links_walkOf_square p.1 p.2.1.1 p.2.1.2 p.2.2

theorem mem_links_walkG_square {p : Plaquette3D M4} {e : Link3D M4} :
    e ∈ (walkG (Sum.inl p)).map Prod.fst ↔ ∃ i, plaqLinks3D p i = e := by
  rw [links_walkG_square, List.mem_map]
  constructor
  · rintro ⟨i, -, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (by decide : ∀ i : Fin 4, i ∈ ([0, 1, 2, 3] : List (Fin 4))) i, hi⟩

/-- The links of the walk of an index are different. -/
theorem nodup_walkG : ∀ i : WalkIdx, ((walkG i).map Prod.fst).Nodup := by
  intro i
  rcases i with p | ℓ
  · rw [links_walkG_square]
    exact List.Nodup.map (plaqLinks3D_injective even_side_four p) (by decide)
  · exact nodup_lineWalk_side_four _ _

theorem length_walkG : ∀ i : WalkIdx, (walkG i).length = 4 := by
  intro i
  rcases i with p | ℓ
  · exact length_walkOf _ _
  · exact length_lineWalk _ _ _

theorem walkG_ne_nil : ∀ i : WalkIdx, walkG i ≠ [] := by
  intro i h
  have h4 := length_walkG i
  rw [h] at h4
  exact absurd h4 (by decide)

/-- The character along the walk of an index is the member of the family. -/
theorem char_walkG (i : WalkIdx) (V : Link3D M4 → SU2Group) :
    χ (walkVal (walkG i) V) = walkFam i V := by
  rcases i with p | ℓ
  · exact congrArg (χ) (walkVal_walkOf_square p.1 p.2.1.1 p.2.1.2 p.2.2 V)
  · rfl

/-- Two different squares of a slice whose sides are three or more: one of the first two links of
the one is no link of the other. -/
theorem square_link_apart {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 3 ≤ M a)
    {p q : Plaquette3D M} (hqp : q ≠ p) :
    ∃ i : Fin 4, ∀ k, plaqLinks3D q k ≠ plaqLinks3D p i := by
  by_contra hno
  have h0 : ∃ k, plaqLinks3D q k = plaqLinks3D p 0 := by
    by_contra h
    exact hno ⟨0, fun k hk ↦ h ⟨k, hk⟩⟩
  have h1 : ∃ k, plaqLinks3D q k = plaqLinks3D p 1 := by
    by_contra h
    exact hno ⟨1, fun k hk ↦ h ⟨k, hk⟩⟩
  obtain ⟨k, hk⟩ := h0
  obtain ⟨l, hl⟩ := h1
  exact hqp (Aperanton.TwoLinksOfASquare4D.eq_of_two_common_links hM
    (by decide : (0 : Fin 4) ≠ 1) hk hl)

/-- **Two different indices have walks with different sets of links.** -/
theorem walkG_differ : ∀ i j : WalkIdx, i ≠ j →
    ∃ e, (e ∈ (walkG i).map Prod.fst ∧ e ∉ (walkG j).map Prod.fst) ∨
      (e ∈ (walkG j).map Prod.fst ∧ e ∉ (walkG i).map Prod.fst) := by
  -- a square has links of two directions
  have hsl : ∀ (p : Plaquette3D M4) (ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)),
      ∃ e, e ∈ (walkG (Sum.inl p)).map Prod.fst ∧ e ∉ (walkG (Sum.inr ℓ)).map Prod.fst := by
    intro p ℓ
    have l0 : plaqLinks3D p 0 = (p.1, p.2.1.1) := by simp [plaqLinks3D]
    have l1 : plaqLinks3D p 1 = (shiftSite3D p.1 p.2.1.1, p.2.1.2) := by simp [plaqLinks3D]
    by_cases h : p.2.1.1 = ℓ.1
    · refine ⟨plaqLinks3D p 1, mem_links_walkG_square.mpr ⟨1, rfl⟩, fun he ↦ ?_⟩
      have h2 := (fst_mem_lineWalk he).1
      rw [l1] at h2
      exact ne_of_lt p.2.2 (h.trans h2.symm)
    · refine ⟨plaqLinks3D p 0, mem_links_walkG_square.mpr ⟨0, rfl⟩, fun he ↦ ?_⟩
      have h2 := (fst_mem_lineWalk he).1
      rw [l0] at h2
      exact h h2
  intro i j hij
  rcases i with p | ℓ <;> rcases j with p' | ℓ'
  · have hpp : p' ≠ p := fun h ↦ hij (by rw [h])
    obtain ⟨k, hk⟩ := square_link_apart (fun _ ↦ by norm_num) hpp
    refine ⟨plaqLinks3D p k, Or.inl ⟨mem_links_walkG_square.mpr ⟨k, rfl⟩, fun he ↦ ?_⟩⟩
    obtain ⟨l, hl⟩ := mem_links_walkG_square.mp he
    exact hk l hl
  · obtain ⟨e, h1, h2⟩ := hsl p ℓ'
    exact ⟨e, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨e, h1, h2⟩ := hsl p' ℓ
    exact ⟨e, Or.inr ⟨h1, h2⟩⟩
  · obtain ⟨a, u, v⟩ := ℓ
    obtain ⟨a', u', v'⟩ := ℓ'
    have hl : (walkG (Sum.inr (a, u, v))).map Prod.fst =
        (lineSite a u v, a) ::
          (lineWalk (shiftSite3D (lineSite a u v) a) a 3).map Prod.fst := rfl
    refine ⟨(lineSite a u v, a), Or.inl ⟨?_, fun he ↦ ?_⟩⟩
    · rw [hl]
      exact List.mem_cons.mpr (Or.inl rfl)
    · obtain ⟨h1, h2⟩ := fst_mem_lineWalk he
      have ha : a = a' := h1
      subst ha
      have huv : (u, v) ≠ (u', v') := fun h ↦
        hij (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
      obtain ⟨b, hb, hs⟩ := lineSite_separate (a := a) huv
      exact hs (h2 b hb)

/-- The number of the indices is 240. -/
theorem card_walkIdx : Fintype.card WalkIdx = 240 := by
  have h : Fintype.card WalkIdx = Fintype.card (Plaquette3D M4) +
      Fintype.card (Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) := Fintype.card_sum
  rw [h, card_plaquettes_side_four, card_lines_side_four]

/-- **The pairs of the family, in the form of the centred inequality.** -/
theorem pairs_walkG_le {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    ∑ i, ∑ j, spinLevel 1 β ^ (walkG i).length * spinLevel 1 β ^ (walkG j).length *
        (halfTotal SU2Group M4 (wilsonP χ β) *
            wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
              (fun V ↦ χ (walkVal (walkG i) V) * χ (walkVal (walkG j) V)) -
          wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
              (fun V ↦ χ (walkVal (walkG i) V)) *
            wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
              (fun V ↦ χ (walkVal (walkG j) V))) ^ 2 ≤
      spinLevel 1 β ^ 8 * (4588 / 100) ^ 2 * halfTotal SU2Group M4 (wilsonP χ β) ^ 4 := by
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have ht : (0 : ℝ) ≤ spinLevel 1 β ^ 8 := pow_nonneg (spinLevel_one_nonneg hβ) 8
  rw [halfTotal_eq_integral_spatW SU2Group hw0]
  have e : ∀ i j : WalkIdx,
      spinLevel 1 β ^ (walkG i).length * spinLevel 1 β ^ (walkG j).length *
        ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) *
            wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
              (fun V ↦ χ (walkVal (walkG i) V) * χ (walkVal (walkG j) V)) -
          wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
              (fun V ↦ χ (walkVal (walkG i) V)) *
            wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
              (fun V ↦ χ (walkVal (walkG j) V))) ^ 2 =
      spinLevel 1 β ^ 8 * covW β (walkFam i) (walkFam j) ^ 2 := by
    intro i j
    simp only [char_walkG]
    rw [length_walkG i, length_walkG j, wint_cov_eq β (walkFam i) (walkFam j)]
    ring
  simp only [e]
  simp only [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_covW_walkFam_upto hβ hβ2) ht).trans (le_of_eq ?_)
  ring

/-- The second moment of a member of the family, from below. -/
theorem wint_walkFam_sq_ge {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) (i : WalkIdx) :
    99 / 100 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
        (fun V ↦ χ (walkVal (walkG i) V) * χ (walkVal (walkG i) V)) := by
  rw [wint_eq_integral β]
  rcases i with p | ℓ
  · refine (integral_square_sq_ge_upto (M := M4) even_side_four (fun _ ↦ by norm_num) hβ hβ2
      p).trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)))
    change χ (plaquetteHolonomy3D V p) ^ 2 * spatW SU2Group (wilsonP χ β) V =
      χ (walkVal (walkG (Sum.inl p)) V) * χ (walkVal (walkG (Sum.inl p)) V) *
        spatW SU2Group (wilsonP χ β) V
    rw [char_walkG, pow_two]
    rfl
  · refine (line_sq_upto hβ hβ2 (lineSite ℓ.1 ℓ.2.1 ℓ.2.2) ℓ.1).1.trans
      (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)))
    change χ (walkVal (walkG (Sum.inr ℓ)) V) ^ 2 * spatW SU2Group (wilsonP χ β) V =
      χ (walkVal (walkG (Sum.inr ℓ)) V) * χ (walkVal (walkG (Sum.inr ℓ)) V) *
        spatW SU2Group (wilsonP χ β) V
    rw [pow_two]

/-- **The floor of the family, in the form of the centred inequality.** -/
theorem floor_walkG_le {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    240 * (99 / 100) * spinLevel 1 β ^ 4 * halfTotal SU2Group M4 (wilsonP χ β) ≤
      ∑ i, spinLevel 1 β ^ (walkG i).length *
        wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
          (fun V ↦ χ (walkVal (walkG i) V) * χ (walkVal (walkG i) V)) := by
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have ht : (0 : ℝ) ≤ spinLevel 1 β ^ 4 := pow_nonneg (spinLevel_one_nonneg hβ) 4
  rw [halfTotal_eq_integral_spatW SU2Group hw0]
  have h : ∑ _i : WalkIdx, spinLevel 1 β ^ 4 *
      (99 / 100 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ≤
      ∑ i, spinLevel 1 β ^ (walkG i).length *
        wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
          (fun V ↦ χ (walkVal (walkG i) V) * χ (walkVal (walkG i) V)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [length_walkG i]
    exact mul_le_mul_of_nonneg_left (wint_walkFam_sq_ge hβ hβ2 i) ht
  rw [Finset.sum_const, Finset.card_univ, card_walkIdx, nsmul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring

end Walks

/-! ## Section 6. The law of the slice at one coupling and the sea of the first rung -/

section Sea

open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.NumbersOfThePhasesFromTables4D (linkPP_update_smul)
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.WeightsByTheNumbersOfWalks4D
open Aperanton.SpinOneAtOneLinkOfTheLayer4D
open Aperanton.SpinOneAtOneLinkByTheWalksThroughTheLink4D
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D
open Aperanton.FirstRungFromTheCutPartAtOneLink4D
open Aperanton.FirstRungFromTheSpinOneSea4D
open Aperanton.FirstRungFromTheSpinsAboveOne4D (cJ_two_le)
open Aperanton.SpinsAboveOneFromTheDensitiesOfTheTwoSeas4D (sum_links_le coef_density_le)
open Aperanton.FirstRungFromTheDensitiesOfTheTwoSeas4D (dens_two_H)
open Aperanton.ColdIntervalFromZero4D (half_add_hi_le_cut_upto linkPP_wP_sub_one_le
  linkPP_wP_le_h2P halfLayer_mean_le_upto)

/-- **The second moment of a walk by its links off a set, at every coupling up to the first
rung.** -/
theorem momentCeilingOff_upto {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) (D : Finset (Link3D M)) {p : List (Step M)}
    (hon : OnceOff D p) : MomentCeilingOff (wilsonP χ β) p D (nuC (offLen D p)) := by
  have hlf : ((p.map Prod.fst).filter fun x ↦ x ∉ D).Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun a ↦ ?_
    by_cases ha : a ∈ D
    · have h0 : ((p.map Prod.fst).filter fun x ↦ x ∉ D).count a = 0 :=
        List.count_eq_zero.mpr fun hmem ↦ of_decide_eq_true (List.mem_filter.mp hmem).2 ha
      rw [h0]
      exact Nat.zero_le 1
    · exact (List.Sublist.count_le a List.filter_sublist).trans (hon a ha)
  obtain ⟨T, hTS, hTfree, hcard⟩ :=
    exists_mutuallyFree_subset hM ((p.map Prod.fst).filter fun x ↦ x ∉ D).toFinset
  have hlen : ((p.map Prod.fst).filter fun x ↦ x ∉ D).toFinset.card = offLen D p :=
    List.toFinset_card_of_nodup hlf
  have hk : (offLen D p + 3) / 4 ≤ T.card := by omega
  have hTl : ∀ e ∈ T, e ∈ p.map Prod.fst ∧ e ∉ D := fun e he ↦
    ⟨(List.mem_filter.mp (List.mem_toFinset.mp (hTS he))).1,
      of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (hTS he))).2⟩
  have hnd : ((p.map Prod.fst).filter (· ∈ T)).Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun a ↦ ?_
    by_cases ha : a ∈ T
    · exact (List.Sublist.count_le a List.filter_sublist).trans (hon a (hTl a ha).2)
    · have h0 : ((p.map Prod.fst).filter (· ∈ T)).count a = 0 :=
        List.count_eq_zero.mpr fun hmem ↦ ha (of_decide_eq_true (List.mem_filter.mp hmem).2)
      rw [h0]
      exact Nat.zero_le 1
  unfold MomentCeilingOff
  intro Ψ hΨc hΨ0 hΨf
  have h := su2_integral_walk_sq_le_rep hM hβ hTfree hnd (fun e he ↦ (hTl e he).1) hΨc
    (fun e he V x ↦ hΨf e (hTl e he).1 (hTl e he).2 V x) hΨ0 (u := 2035 / 10000)
    fun κ h0 h4 ↦ level_two_four_le h0 (by linarith)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun V ↦ mul_nonneg (hΨ0 V)
    (spatW_nonneg SU2Group (fun q g ↦ (wilsonP_pos β q g).le) V)))
  have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2035 / 10000) (by norm_num) hk
  unfold nuC
  linarith

/-- The ceiling `ceilOff` holds for every walk, at every coupling up to the first rung. -/
theorem momentCeilingOff_ceilOff_upto {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (D : Finset (Link3D M)) (p : List (Step M)) :
    MomentCeilingOff (wilsonP χ β) p D (ceilOff D p) := by
  by_cases h : OnceOff D p
  · rw [ceilOff_of_onceOff h]
    exact momentCeilingOff_upto hM hβ hβ2 D h
  · have e : ceilOff D p = 4 := by
      unfold ceilOff
      simp only [h, ↓reduceIte]
    rw [e]
    exact momentCeilingOff_four (fun q ↦ continuous_wilsonP β q)
      (fun q g ↦ (wilsonP_pos β q g).le) p D

/-- **The layer with the spin one at one link, the two numbers apart.** On the slice of side four,
for the law of the slice at every coupling `0 ≤ β ≤ 0.32957` and every number
`0 ≤ t ≤ 0.1619`. -/
theorem oneLayer_mean_le_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 1619 / 10000) (e : Link3D M4) :
    ∫ V, oneLayerAll t e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      11211 / 10000000 * (132643 / 131656 *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) := by
  have hM : ∀ a : Fin 3, 2 ∣ M4 a := even_side_four
  have hloop : ∀ i : Link3D M4, far i ≠ i.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hW0 : 0 ≤ wmean (wilsonP χ β) (fun _ ↦ (1 : ℝ))
      (fun _ : Link3D M4 → SU2Group ↦ (1 : ℝ)) :=
    wmean_nonneg hw0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have e1 : ∑ A ∈ (Finset.univ : Finset (Link3D M4)).powerset,
      wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ Pt t V A) =
      ∫ V, halfLayer t V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
    rw [← wmean_sum hw continuous_const _ (fun A V ↦ Pt t V A) fun A ↦ continuous_Pt t A]
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (∑ A ∈ (Finset.univ : Finset (Link3D M4)).powerset, Pt t V A) * 1 *
        spatW SU2Group (wilsonP χ β) V = halfLayer t V * spatW SU2Group (wilsonP χ β) V
    rw [halfLayer_eq_sum, mul_one]
  have hE : ∑ A ∈ (Finset.univ : Finset (Link3D M4)).powerset,
      wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
      132643 / 100000 * wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [e1, wmean_one_one]
    exact halfLayer_mean_le_upto hβ hβ2 ht0 ht
  obtain ⟨N, hN⟩ := wmean_oneLayerAll_le hloop ht0 hw hw0 nuC nuC_nonneg nuC_anti
    (ceilOff {e}) (ceilOff_nonneg {e})
    (fun p ↦ momentCeiling_of_off (momentCeilingOff_ceilOff_upto hM hβ hβ2 {e} p))
    ceilOff ceilOff_nonneg (fun D p ↦ momentCeilingOff_ceilOff_upto hM hβ hβ2 D p) e
    (fun p hp ↦ le_of_eq (ceilOff_of_onceOff hp))
    (fun D p hp ↦ le_of_eq (ceilOff_of_onceOff hp))
    (fun i hie h ↦ no_double_link hie h)
    (fun U f hf f' hf' ↦ oth_far_ne_oth_base e hf hf')
    (132643 / 100000) (by norm_num) hE
  have eE : (132643 / 100000 : ℝ) *
      wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1) =
      131656 / 100000 * (132643 / 131656 *
        wmean (M := M4) (wilsonP χ β) (fun _ ↦ 1) (fun _ ↦ 1)) := by ring
  rw [eE] at hN
  have h := hN.trans (bracket_side_four_le e ht0 ht N
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 132643 / 131656) hW0))
  rw [wmean_one_one, wmean_one_right] at h
  exact h

/-- **THE SEA OF THE FIRST RUNG CUT AT THE SPIN ONE, UNDER THE LAW AT A LOWER COUPLING.** On the
slice of side four, for the law of the slice at every coupling `0 ≤ β ≤ 0.32957`: the mean of the
integral over the gauge members of the weight of `0.32957` cut at the spin one is at most
`1.40798`. -/
theorem sea_mean_le_upto {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    ∫ V, linkPP (fun _ : Link3D M4 ↦ h2P (32957 / 100000)) V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      140798 / 100000 *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 32957 / 100000 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; norm_num
  have hb1 : 32956 / 100000 ≤ b := by rw [hb]; norm_num
  have hb2 : b ≤ 32957 / 100000 := le_of_eq hb
  rw [← hb]
  have ht0 : 0 ≤ spinLevel 1 b := spinLevel_one_nonneg hb0
  have ht1 : spinLevel 1 b ≤ 1619 / 10000 :=
    Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D.level_one_window_le hb0 hb2
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hS : Continuous fun V : Link3D M4 → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hS0 : ∀ V : Link3D M4 → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V :=
    spatW_nonneg SU2Group fun q g ↦ (wilsonP_pos β q g).le
  obtain ⟨q, hq⟩ : ∃ q, q = ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact total_nonneg (M := M4) β
  have hc0 : 0 ≤ cJ b 2 := cJ_nonneg 2 hb0
  have hc1 : cJ b 2 ≤ 5289 / 100000 := by
    have h := (le_abs_self _).trans (level_two_window_le hb0 hb2)
    rw [cJ_eq]
    push_cast
    linarith
  -- at every field
  have hpt : ∀ V : Link3D M4 → SU2Group,
      (2 - 192 * (56082 / 10 ^ 8)) * linkPP (fun _ : Link3D M4 ↦ h2P b) V ≤
        2 * halfLayer (spinLevel 1 b) V +
          ∑ e : Link3D M4, cJ b 2 * oneLayerAll (spinLevel 1 b) e V := by
    intro V
    have hh0 : 0 ≤ linkPP (fun _ : Link3D M4 ↦ h2P b) V :=
      linkPP_nonneg _ (fun _ ↦ snn_h2P hb0) V
    have h2 : 2 * (linkPP (fun _ : Link3D M4 ↦ h2P b) V -
          linkPP (fun _ : Link3D M4 ↦ hP (spinLevel 1 b)) V) ≤
        ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P b) e (s2P b)) V +
          ∑ e : Link3D M4,
            linkPP (Function.update (fun _ : Link3D M4 ↦ hP (spinLevel 1 b)) e (s2P b)) V :=
      two_mul_linkPP_sub_le (snn_hP (spinLevel_nonneg 1 hb0)) (snn_s2P hb0) V
    have s1 : ∑ e : Link3D M4,
        linkPP (Function.update (fun _ : Link3D M4 ↦ h2P b) e (s2P b)) V ≤
        192 * (56082 / 10 ^ 8 * linkPP (fun _ : Link3D M4 ↦ h2P b) V) := by
      refine sum_links_le fun e ↦ ?_
      have e1 : linkPP (Function.update (fun _ : Link3D M4 ↦ h2P b) e (s2P b)) V =
          cJ b 2 * linkPP (Function.update (fun _ : Link3D M4 ↦ h2P b) e (sP 2)) V :=
        linkPP_update_smul _ e (cJ b 2) (sP 2) V
      rw [e1]
      exact (coef_density_le hc0 (cJ_two_le hb1 hb2) (by norm_num) hh0
        (dens_two_H hb1 hb2 e V)).trans (mul_le_mul_of_nonneg_right (by norm_num) hh0)
    have s2 : ∑ e : Link3D M4,
        linkPP (Function.update (fun _ : Link3D M4 ↦ hP (spinLevel 1 b)) e (s2P b)) V =
        ∑ e : Link3D M4, cJ b 2 * oneLayerAll (spinLevel 1 b) e V :=
      Finset.sum_congr rfl fun e _ ↦ by
        rw [oneLayerAll_eq_erase]
        exact linkPP_half_spin_one (spinLevel 1 b) (cJ b 2) e V
    rw [s2] at h2
    rw [halfLayer_eq_linkPP]
    linarith
  -- under the law
  have iA : Integrable (fun V : Link3D M4 → SU2Group ↦
      linkPP (fun _ : Link3D M4 ↦ h2P b) V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M4) :=
    integrable_of_continuous_slice ((continuous_linkPP _).mul hS)
  have hH : Continuous fun V : Link3D M4 → SU2Group ↦ halfLayer (spinLevel 1 b) V := by
    simp only [halfLayer_eq_linkPP]
    exact continuous_linkPP _
  have iB : Integrable (fun V : Link3D M4 → SU2Group ↦
      halfLayer (spinLevel 1 b) V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M4) := integrable_of_continuous_slice (hH.mul hS)
  have iO : ∀ e : Link3D M4, Integrable (fun V : Link3D M4 → SU2Group ↦
      cJ b 2 * (oneLayerAll (spinLevel 1 b) e V * spatW SU2Group (wilsonP χ β) V))
      (sliceHaar3D SU2Group M4) := fun e ↦
    integrable_of_continuous_slice
      (continuous_const.mul ((continuous_oneLayerAll (spinLevel 1 b) e).mul hS))
  have h1 : ∫ V, (2 - 192 * (56082 / 10 ^ 8)) *
        (linkPP (fun _ : Link3D M4 ↦ h2P b) V * spatW SU2Group (wilsonP χ β) V)
        ∂(sliceHaar3D SU2Group M4) ≤
      ∫ V, (2 * (halfLayer (spinLevel 1 b) V * spatW SU2Group (wilsonP χ β) V) +
        ∑ e : Link3D M4, cJ b 2 *
          (oneLayerAll (spinLevel 1 b) e V * spatW SU2Group (wilsonP χ β) V))
        ∂(sliceHaar3D SU2Group M4) := by
    refine integral_mono (iA.const_mul _)
      ((iB.const_mul _).add (integrable_finsetSum _ fun e _ ↦ iO e)) fun V ↦ ?_
    change (2 - 192 * (56082 / 10 ^ 8)) *
        (linkPP (fun _ : Link3D M4 ↦ h2P b) V * spatW SU2Group (wilsonP χ β) V) ≤
      2 * (halfLayer (spinLevel 1 b) V * spatW SU2Group (wilsonP χ β) V) +
        ∑ e : Link3D M4, cJ b 2 *
          (oneLayerAll (spinLevel 1 b) e V * spatW SU2Group (wilsonP χ β) V)
    have h := mul_le_mul_of_nonneg_right (hpt V) (hS0 V)
    rw [add_mul, Finset.sum_mul] at h
    have e2 : ∑ e : Link3D M4, cJ b 2 *
          (oneLayerAll (spinLevel 1 b) e V * spatW SU2Group (wilsonP χ β) V) =
        ∑ e : Link3D M4, cJ b 2 * oneLayerAll (spinLevel 1 b) e V *
          spatW SU2Group (wilsonP χ β) V :=
      Finset.sum_congr rfl fun e _ ↦ (mul_assoc _ _ _).symm
    rw [e2]
    linarith
  rw [integral_const_mul, integral_add (iB.const_mul _)
    (integrable_finsetSum _ fun e _ ↦ iO e), integral_const_mul,
    integral_finsetSum _ fun e _ ↦ iO e] at h1
  have h2 := halfLayer_mean_le_upto hβ hβ2 ht0 ht1
  rw [← hq] at h2 ⊢
  have h3 : ∑ e : Link3D M4, ∫ V, cJ b 2 *
        (oneLayerAll (spinLevel 1 b) e V * spatW SU2Group (wilsonP χ β) V)
        ∂(sliceHaar3D SU2Group M4) ≤
      192 * (5289 / 100000 * (11211 / 10000000 * (132643 / 131656 * q))) := by
    refine sum_links_le fun e ↦ ?_
    rw [integral_const_mul]
    have h4 := oneLayer_mean_le_upto hβ hβ2 ht0 ht1 e
    rw [← hq] at h4
    exact (mul_le_mul_of_nonneg_left h4 hc0).trans
      (mul_le_mul_of_nonneg_right hc1 (by positivity))
  linarith

/-- **THE LAYER ON THE DIAGONAL AT EVERY COUPLING UP TO THE FIRST RUNG, AT EVERY FIELD**, against
the sea of the first rung cut at the spin one. -/
theorem half_add_hi_le_upto {β ρ : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hρ : spinLevel 1 β ≤ ρ * spinLevel 1 (32957 / 100000))
    (V : Link3D M4 → SU2Group) :
    halfLayer (spinLevel 1 β) V + hiLayer β V ≤
      (1 + 3 / 10 ^ 4) * (1 + ρ ^ 4 *
        (10036 / 10000 * linkPP (fun _ : Link3D M4 ↦ h2P (32957 / 100000)) V - 1)) := by
  have hge : 1618759 / 10000000 ≤ spinLevel 1 (32957 / 100000) :=
    Aperanton.FloorOfTheFamilyFourSix4D.level_one_window_ge (by norm_num)
  have h1 := half_add_hi_le_cut_upto hβ hβ2 V
  have h2 := linkPP_wP_sub_one_le hβ hβ2 hρ0 hρ1 (by linarith) hρ V
  have h3 := linkPP_wP_le_h2P (β := 32957 / 100000) (by norm_num) le_rfl V
  have h4 : ρ ^ 4 * (linkPP (fun _ : Link3D M4 ↦ wP (32957 / 100000)) V - 1) ≤
      ρ ^ 4 * (10036 / 10000 * linkPP (fun _ : Link3D M4 ↦ h2P (32957 / 100000)) V - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ0 4)
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))

/-- **THE TRACE OF ONE STEP AT EVERY COUPLING UP TO THE FIRST RUNG.** On the slice of side four,
with a number `ρ ≤ 1` such that the level of the spin one half at `β` is at most `ρ` times its
value at `0.32957`: the trace of one step is at most `1.0003 (1 + 0.41305 ρ ^ 4)` times the level
of the vacuum times the total of the weight. -/
theorem trace_le_upto {β ρ : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hρ : spinLevel 1 β ≤ ρ * spinLevel 1 (32957 / 100000)) :
    ∫ V, spatW SU2Group (wilsonP χ β) V * layerOf SU2Group M4 (wilsonP χ β) V V
        ∂(sliceHaar3D SU2Group M4) ≤
      (1 + ((1 + 3 / 10 ^ 4) * (1 + ρ ^ 4 * (41305 / 100000)) - 1)) *
        (vacLevel SU2Group M4 (wilsonP χ β) * halfTotal SU2Group M4 (wilsonP χ β)) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun q g ↦
    (wilsonP_pos β q g).le
  have hS : Continuous fun V : Link3D M4 → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hHβ : Continuous fun V : Link3D M4 → SU2Group ↦ halfLayer (spinLevel 1 β) V := by
    simp only [halfLayer_eq_linkPP]
    exact continuous_linkPP _
  obtain ⟨q, hq⟩ : ∃ q, q = ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    ⟨_, rfl⟩
  have hmean := sea_mean_le_upto hβ hβ2
  rw [← hq] at hmean
  have hv : 0 ≤ vacLevel SU2Group M4 (wilsonP χ β) := vacLevel_wilsonP_nonneg β
  have hq0 : 0 ≤ q := by rw [hq]; exact total_nonneg (M := M4) β
  have hr0 : 0 ≤ ρ ^ 4 := pow_nonneg hρ0 4
  rw [integral_spatW_mul_layerOf_diag, halfTotal_eq_integral_spatW SU2Group hw0, ← hq]
  have iH : Integrable (fun V : Link3D M4 → SU2Group ↦
      linkPP (fun _ : Link3D M4 ↦ h2P (32957 / 100000)) V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M4) :=
    integrable_of_continuous_slice ((continuous_linkPP _).mul hS)
  have iS : Integrable (fun V : Link3D M4 → SU2Group ↦ spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M4) := integrable_of_continuous_slice hS
  have h1 : ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) +
      ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      ∫ V, ((1 + 3 / 10 ^ 4) * (ρ ^ 4 * (10036 / 10000)) *
          (linkPP (fun _ : Link3D M4 ↦ h2P (32957 / 100000)) V *
            spatW SU2Group (wilsonP χ β) V) +
        (1 + 3 / 10 ^ 4) * (1 - ρ ^ 4) * spatW SU2Group (wilsonP χ β) V)
          ∂(sliceHaar3D SU2Group M4) := by
    have iA : Integrable (fun V : Link3D M4 → SU2Group ↦
        halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V)
        (sliceHaar3D SU2Group M4) :=
      integrable_of_continuous_slice (hHβ.mul hS)
    have iB : Integrable (fun V : Link3D M4 → SU2Group ↦
        hiLayer β V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M4) :=
      integrable_of_continuous_slice ((continuous_hiLayer β).mul hS)
    rw [← integral_add iA iB]
    refine integral_mono (iA.add iB) ((iH.const_mul _).add (iS.const_mul _)) fun V ↦ ?_
    change halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V +
        hiLayer β V * spatW SU2Group (wilsonP χ β) V ≤
      (1 + 3 / 10 ^ 4) * (ρ ^ 4 * (10036 / 10000)) *
          (linkPP (fun _ : Link3D M4 ↦ h2P (32957 / 100000)) V *
            spatW SU2Group (wilsonP χ β) V) +
        (1 + 3 / 10 ^ 4) * (1 - ρ ^ 4) * spatW SU2Group (wilsonP χ β) V
    have h2 := mul_le_mul_of_nonneg_right (half_add_hi_le_upto hβ hβ2 hρ0 hρ1 hρ V)
      (spatW_nonneg SU2Group hw0 V)
    rw [add_mul] at h2
    refine h2.trans (le_of_eq ?_)
    ring
  rw [integral_add (iH.const_mul _) (iS.const_mul _), integral_const_mul, integral_const_mul,
    ← hq] at h1
  have h3 := mul_le_mul_of_nonneg_left hmean (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 3 / 10 ^ 4)
    (mul_nonneg hr0 (by norm_num : (0 : ℝ) ≤ 10036 / 10000)))
  have hrq : 0 ≤ ρ ^ 4 * q := mul_nonneg hr0 hq0
  have h4 : (1 + 3 / 10 ^ 4) * (ρ ^ 4 * (10036 / 10000)) * (140798 / 100000 * q) +
      (1 + 3 / 10 ^ 4) * (1 - ρ ^ 4) * q ≤
      (1 + ((1 + 3 / 10 ^ 4) * (1 + ρ ^ 4 * (41305 / 100000)) - 1)) * q := by
    have e : (1 + ((1 + 3 / 10 ^ 4) * (1 + ρ ^ 4 * (41305 / 100000)) - 1)) * q -
        ((1 + 3 / 10 ^ 4) * (ρ ^ 4 * (10036 / 10000)) * (140798 / 100000 * q) +
          (1 + 3 / 10 ^ 4) * (1 - ρ ^ 4) * q) =
        (1 + 3 / 10 ^ 4) * (141305 / 100000 - 10036 / 10000 * (140798 / 100000)) *
          (ρ ^ 4 * q) := by ring
    have h5 : (0 : ℝ) ≤
        (1 + 3 / 10 ^ 4) * (141305 / 100000 - 10036 / 10000 * (140798 / 100000)) := by norm_num
    have h6 := mul_nonneg h5 hrq
    rw [← e] at h6
    linarith
  have h7 : ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) +
      ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      (1 + ((1 + 3 / 10 ^ 4) * (1 + ρ ^ 4 * (41305 / 100000)) - 1)) * q := by
    linarith
  refine (mul_le_mul_of_nonneg_left h7 hv).trans (le_of_eq ?_)
  ring

end Sea

/-! ## Section 7. Every coupling from zero to the first rung is cold -/

section Interval

open Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.CentredConditionFromTheTraceThePairsAndTheFloor4D (centred_lt_of_trace_pairs_floor)
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
  (su2_carrierTwoLoopStep_tenth_bounds)

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

/-- **The number of the interval.** With `ρ ≤ 1` and `T` the level of the spin one half at the first
rung: the root of the pairs, plus the trace, less the floor, has a square under the bar
`804 / 10000`. -/
theorem centred_number_lt {ρ T : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hT1 : 1618759 / 10000000 ≤ T)
    (hT2 : T ≤ 1619 / 10000) :
    (Real.sqrt ((ρ * T) ^ 8 * (4588 / 100) ^ 2) +
      ((1 + 3 / 10 ^ 4) * (1 + ρ ^ 4 * (41305 / 100000)) - 1 -
        240 * (99 / 100) * (ρ * T) ^ 4)) ^ 2 < 804 / 10000 := by
  have hT0 : 0 ≤ T := by linarith
  have e : Real.sqrt ((ρ * T) ^ 8 * (4588 / 100) ^ 2) = (ρ * T) ^ 4 * (4588 / 100) := by
    have e1 : (ρ * T) ^ 8 * (4588 / 100) ^ 2 = ((ρ * T) ^ 4 * (4588 / 100)) ^ 2 := by ring
    rw [e1]
    exact Real.sqrt_sq (by positivity)
  rw [e]
  have a0 : 0 ≤ ρ ^ 4 := pow_nonneg h0 4
  have a1 : ρ ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have b1 : 68663 / 100000000 ≤ T ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT1 4)
  have b2 : T ^ 4 ≤ 68705 / 100000000 := (pow_le_pow_left₀ hT0 hT2 4).trans (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ,
      c = (1 + 3 / 10 ^ 4) * (41305 / 100000) - 19172 / 100 * T ^ 4 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by
    rw [hc]
    linarith
  have c1 : c ≤ 2816 / 10000 := by
    rw [hc]
    linarith
  have e2 : (ρ * T) ^ 4 * (4588 / 100) +
      ((1 + 3 / 10 ^ 4) * (1 + ρ ^ 4 * (41305 / 100000)) - 1 -
        240 * (99 / 100) * (ρ * T) ^ 4) = 3 / 10 ^ 4 + ρ ^ 4 * c := by
    rw [hc]
    ring
  rw [e2]
  have d0 : 0 ≤ ρ ^ 4 * c := mul_nonneg a0 c0
  have d1 : ρ ^ 4 * c ≤ 2816 / 10000 := (mul_le_of_le_one_left c0 a1).trans c1
  have f : (3 / 10 ^ 4 + ρ ^ 4 * c) ^ 2 ≤ (2819 / 10000) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact f.trans_lt (by norm_num)

/-- **EVERY COUPLING OF SU(2) FROM ZERO TO THE FIRST RUNG IS COLD.** For every `0 ≤ β ≤ 0.32957` the
swap defect of Wilson's weight of SU(2) in four dimensions has a cold coupling at `β`. -/
theorem su2_coldCoupling_upto_first_rung {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq) β := by
  obtain ⟨T, hT⟩ : ∃ T, T = spinLevel 1 (32957 / 100000) := ⟨_, rfl⟩
  have hT1 : 1618759 / 10000000 ≤ T := by
    rw [hT]
    exact Aperanton.FloorOfTheFamilyFourSix4D.level_one_window_ge (by norm_num)
  have hT2 : T ≤ 1619 / 10000 := by
    rw [hT]
    exact Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D.level_one_window_le (by norm_num)
      le_rfl
  have hT0 : 0 < T := by linarith
  have ht0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg hβ
  have htT : spinLevel 1 β ≤ T := by
    rw [hT]
    exact spinLevel_one_mono hβ2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = spinLevel 1 β / T := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg ht0 hT0.le
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact (div_le_one hT0).mpr htT
  have hρT : ρ * T = spinLevel 1 β := by
    rw [hρ]
    exact div_mul_cancel₀ _ hT0.ne'
  have htr := trace_le_upto hβ hβ2 hρ0 hρ1 (le_of_eq (by rw [← hT, hρT]))
  have hnum := centred_number_lt hρ0 hρ1 hT1 hT2
  rw [hρT] at hnum
  refine Aperanton.SecondRungAtTheMirrorBar4D.su2_coldCoupling_of_centred_mirrors hβ
    (ε := 804 / 10000) (by norm_num) le_rfl (w := wilsonP χ β) rfl ?_
  exact centred_lt_of_trace_pairs_floor hβ walkG walkStart chained_walkG nodup_walkG
    walkG_ne_nil walkG_differ (by positivity) htr (pairs_walkG_le hβ hβ2)
    (floor_walkG_le hβ hβ2) hnum

/-- **THE INTERVAL HAS NO GAP UNDER THE FIRST RUNG.** Every coupling from zero to the coupling that
the two-loop step reaches from `1 / 10` is cold. -/
theorem su2_coldCoupling_upto_step {β : ℝ} (hβ : 0 ≤ β)
    (hβ2 : β ≤ carrierTwoLoopStep (su2Car) (1 / 10)) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq) β :=
  su2_coldCoupling_upto_first_rung hβ (hβ2.trans su2_carrierTwoLoopStep_tenth_bounds.2)

end Interval

end

end Aperanton.ColdUpToTheFirstRung4D
