/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpCovarianceOfTwoSquaresFromTheRangesOfTheirMeansOverSomeOfTheirLinks4D

/-!
# The variance of the character of a square of SU(2) on the slice, on the window of the second
# rung

Namespace `Aperanton.VarianceOfASquareAtTheSecondWindow4D`.

## The statement it supplies
For SU(2) at Wilson's weight with `0.48890 ≤ β ≤ 0.48892` on a slice of even sides at least
three, with `q` the integral of the weight of the slice and `⟨f⟩` the integral of `f` against
it:

* `square_var_core_second`, `su2_square_second_moment_le_second`: for every square `p` and every
  field, the mean of `χ_p²` over the four links of `p`, the links off `p` given, is at most
  `0.562` times the mean of `χ_p` plus `0.8717`.
* `su2_integral_square_sq_le_second`: `⟨χ_p²⟩ ≤ 0.562 ⟨χ_p⟩ + 0.8717 q`.
* `su2_square_variance_le_sharp_second`: THE VARIANCE OF A SQUARE.
  `q ⟨χ_p²⟩ − ⟨χ_p⟩² ≤ 0.95067 q²` (root 2283 holds `1.1274 q²`).
* `su2_abs_cov_squares_sharing_a_link_sharp_second`: two different squares with a common
  link, `|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 0.34145 · 0.9751 q²`.
* `su2_abs_cov_squares_no_common_link_second`: two squares with no common link,
  `|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 0.18185 · 0.9751 q²`.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the sides of the slice are even and at least three.

## The field it works towards
The hypothesis `h` of `su2_second_rung_from_tenth_of_centred` and `hν` of
`su2_second_rung_from_tenth_of_three_quarters`: the sums over pairs of the squares of the
covariances of the characters of the closed walks of four links under the weight of the slice;
this is the diagonal of that sum, and the factor of the second square in every bound that
integrates one square only.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.VarianceOfASquareAtTheSecondWindow4D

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
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D
open Aperanton.SliceRulesAtTheSecondWindow4D (su2_abs_cov_square_le_second)
open Aperanton.SquaresThatShareALinkAtTheSecondWindow4D (wint_abs_centred_le
  su2_abs_cov_square_one_link_le_second)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The second moment against the mean, in the two ratios -/

section Core

theorem div_le_affine {a b c L W : ℝ} (hc : 0 < c) (h : a ≤ L * b + W * c) :
    a / c ≤ L * (b / c) + W := by
  rw [div_le_iff₀ hc]
  have e : (L * (b / c) + W) * c = L * b + W * c := by
    field_simp
  linarith

set_option maxHeartbeats 1600000 in
-- one linear inequality over some sixty hypotheses
/-- **The second moment against the mean on the window of the second rung.** With `t 0 = 1`,
the sizes of `t 1`, …, `t 9` under the fourth powers of the levels and the remainders under
the Taylor remainder: the numerator of the second moment is at most `0.562` times the
numerator of the mean plus `0.8717` times the denominator. -/
theorem square_var_core_second {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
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
    ∑ m ∈ Finset.range 10, shiftPoly 8 2 m β * t m + e2 ≤
      5620 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1) +
        8717 / 10000 * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) := by
  have h0 : (0 : ℝ) ≤ β := by linarith
  obtain ⟨u00, u01, u02, u03, u04, u05, u06, u07, u08, u09, u10, u11, u12, u13, u14, u15, u16,
    u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28,
    u29⟩ := shiftPoly_upper_second h0 hβ2
  obtain ⟨l00, l01, l02, l10, l11, l12, l20, l21, l22⟩ := shiftPoly_lower_second hβ1
  have hn : ∀ k m, 0 ≤ shiftPoly 8 k m β := fun k m ↦ shiftPoly_nonneg 8 k m h0
  obtain ⟨he0a, _⟩ := abs_le.mp he0
  obtain ⟨he1a, _⟩ := abs_le.mp he1
  obtain ⟨_, he2b⟩ := abs_le.mp he2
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
  have a_v_1 : (shiftPoly 8 2 1 β - 5620 / 10000 * shiftPoly 8 1 1 β -
        8717 / 10000 * shiftPoly 8 0 1 β) * t 1 ≤
      858670038 / 10000000000 * (197506045055 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u21, l21, u11, l11, u01, l01],
        by linarith only [u21, l21, u11, l11, u01, l01]⟩) ht1
  have a_v_2 : (shiftPoly 8 2 2 β - 5620 / 10000 * shiftPoly 8 1 2 β -
        8717 / 10000 * shiftPoly 8 0 2 β) * t 2 ≤
      9611738667 / 10000000000 * (9258904078 / 1000000000000) :=
    mul_le_mul_of_abs_le
      (abs_le.mpr ⟨by linarith only [u22, l22, u12, l12, u02, l02],
        by linarith only [u22, l22, u12, l12, u02, l02]⟩) ht2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
  linarith only [
    u20, l10, l00, a_v_1, a_v_2, he2b, he1a, he0a, q23.2, q24.2, q25.2, q26.2, q27.2, q28.2, q29.2,
    q13.1, q14.1, q15.1, q16.1, q17.1, q18.1, q19.1,
    q03.1, q04.1, q05.1, q06.1, q07.1, q08.1, q09.1]

end Core

/-! ## Section 2. The variance of a square -/

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The second moment of a square against its mean, the links off the square given.** For
every square `p` and every field, the mean of `χ_p²` over the four links of `p` is at most
`0.562` times the mean of `χ_p` plus `0.8717`. -/
theorem su2_square_second_moment_le_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M)
    (V : Link3D M → SU2Group) :
    condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V ≤
      5620 / 10000 * condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V + 8717 / 10000 := by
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
  obtain ⟨c0, _, _, _, _⟩ :=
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
  have cv := square_var_core_second hβ1 hβ2 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 he0' he1' he2'
  rw [hm1, hm2, h0', h1', h2', mul_div_mul_left _ _ hZ.ne', mul_div_mul_left _ _ hZ.ne']
  exact div_le_affine c0 cv

/-- `⟨χ_p²⟩ ≤ 0.562 ⟨χ_p⟩ + 0.8717 q` on the window of the second rung. -/
theorem su2_integral_square_sq_le_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) :
    ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      5620 / 10000 * ∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) +
        8717 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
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
  have hC1 := continuous_condList SU2Group hw hpos (sqLinks p) hX1
  have hC2 := continuous_condList SU2Group hw hpos (sqLinks p) hX2
  have t1 := integral_condList SU2Group hw hpos (sqLinks p) hX1
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  have t2 := integral_condList SU2Group hw hpos (sqLinks p) hX2
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at t1 t2
  rw [t1, t2]
  have i2 : Integrable (fun V : Link3D M → SU2Group ↦
      condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M) :=
    (hC2.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ia : Integrable (fun V : Link3D M → SU2Group ↦
      5620 / 10000 * (condList SU2Group (wilsonP χ β) (sqLinks p)
        (fun V ↦ χ (plaquetteHolonomy3D V p)) V * spatW SU2Group (wilsonP χ β) V))
      (sliceHaar3D SU2Group M) :=
    (continuous_const.mul (hC1.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ib : Integrable (fun V : Link3D M → SU2Group ↦
      8717 / 10000 * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    (continuous_const.mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ V : Link3D M → SU2Group,
      condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V * spatW SU2Group (wilsonP χ β) V ≤
        5620 / 10000 * (condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V * spatW SU2Group (wilsonP χ β) V) +
          8717 / 10000 * spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    have h := su2_square_second_moment_le_second hM hM3 hβ1 hβ2 p V
    nlinarith [mul_le_mul_of_nonneg_right h (hW0 V)]
  calc ∫ V, condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p) ^ 2) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M)
      ≤ ∫ V, (5620 / 10000 * (condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V * spatW SU2Group (wilsonP χ β) V) +
          8717 / 10000 * spatW SU2Group (wilsonP χ β) V) ∂(sliceHaar3D SU2Group M) :=
        integral_mono i2 (ia.add ib) hpt
    _ = 5620 / 10000 * ∫ V, condList SU2Group (wilsonP χ β) (sqLinks p)
          (fun V ↦ χ (plaquetteHolonomy3D V p)) V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) +
        8717 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
        rw [integral_add ia ib, integral_const_mul, integral_const_mul]

/-- **The variance of the character of a square under the weight of the slice on the window of
the second rung**: `q ⟨χ_p²⟩ − ⟨χ_p⟩² ≤ 0.95067 q²`. -/
theorem su2_square_variance_le_sharp_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) :
    (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      95067 / 100000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hq : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    integral_nonneg fun V ↦ by
      unfold spatW
      exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have h := su2_integral_square_sq_le_second hM hM3 hβ1 hβ2 p
  nlinarith [mul_le_mul_of_nonneg_left h hq, mul_nonneg hq hq,
    sq_nonneg ((∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
      ∂(sliceHaar3D SU2Group M)) - 2810 / 10000 * ∫ V,
      spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))]

/-! ## Section 3. The covariances that integrate one square -/

/-- **Two different squares with a common link, on the window of the second rung**:
`|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 0.34145 · 0.9751 q²`. -/
theorem su2_abs_cov_squares_sharing_a_link_sharp_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) {p p' : Plaquette3D M}
    (hpp : p' ≠ p) {j : Fin 4} (hj : p' ∈ starSet (plaqLinks3D p j)) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      34145 / 100000 * (9751 / 10000) *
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
  have hG := wint_abs_centred_le hW hWp hX' (σ := 9751 / 10000) (v := 95067 / 100000)
    (by norm_num) (by norm_num) (su2_square_variance_le_sharp_second hM hM3 hβ1 hβ2 p')
  calc _ ≤ 34145 / 100000 * ∫ V, |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          χ (plaquetteHolonomy3D V p') -
        ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M)| * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := hpeel
    _ ≤ 34145 / 100000 * (9751 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) :=
      mul_le_mul_of_nonneg_left hG (by norm_num)
    _ = 34145 / 100000 * (9751 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by ring

/-- **Two squares with no common link, on the window of the second rung**:
`|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 0.18185 · 0.9751 q²`. -/
theorem su2_abs_cov_squares_no_common_link_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M)
    (h1 : ∀ i k, plaqLinks3D p' k ≠ plaqLinks3D p i) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      18185 / 100000 * (9751 / 10000) *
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
  have hfree : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      χ (plaquetteHolonomy3D (Function.update V e x) p') =
        χ (plaquetteHolonomy3D V p') := by
    intro e he V x
    obtain ⟨i, rfl⟩ := mem_sqLinks.mp he
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (h1 i 0), Function.update_of_ne (h1 i 1),
      Function.update_of_ne (h1 i 2), Function.update_of_ne (h1 i 3)]
  have hpeel := su2_abs_cov_square_le_second hM hM3 hβ1 hβ2 p
    (F := fun _ ↦ 1) (H := fun V ↦ χ (plaquetteHolonomy3D V p')) continuous_const hX'
    (fun _ _ _ _ ↦ rfl) hfree
  simp only [mul_one, one_mul, sub_self, abs_zero, mul_zero, add_zero] at hpeel
  have hG := wint_abs_centred_le hW hWp hX' (σ := 9751 / 10000) (v := 95067 / 100000)
    (by norm_num) (by norm_num) (su2_square_variance_le_sharp_second hM hM3 hβ1 hβ2 p')
  calc _ ≤ 18185 / 100000 * ∫ V, |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          χ (plaquetteHolonomy3D V p') -
        ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M)| * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) := hpeel
    _ ≤ 18185 / 100000 * (9751 / 10000 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2) :=
      mul_le_mul_of_nonneg_left hG (by norm_num)
    _ = 18185 / 100000 * (9751 / 10000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by ring

end

end Aperanton.VarianceOfASquareAtTheSecondWindow4D
