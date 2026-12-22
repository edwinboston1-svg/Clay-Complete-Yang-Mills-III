/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FirstRungOfSU2FromThePartOfTheTraceOfOneStepWithASpinFromOneOnALink4D

/-!
# The part of the trace of one step of SU(2) with a spin from one on a link, cut at the spin three

Namespace `Aperanton.CutOfTheSpinsAboveThree4D`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_hiLayer`: the ceiling
`Uhi` of the integral of `hiLayer` against the weight of the slice. With this root the part of
Wilson's weight with the spins from one is a sum of five characters, and the ceiling is asked of
a finite sum over the maps from the links to the spins.

## What it proves
With `χ` the character of the defining representation of SU(2), `spinChar m` the character of
the spin `m / 2`, `spinLevel m β` its level in Wilson's weight, `rW β x` the part of the weight
over its Haar mean with the spins from one (the split of the trace of one step):

* `cJ β m`: the coefficient `(m + 1) · spinLevel m β` of `spinChar m` in the weight over its
  mean (`cJ_eq`, `cJ_zero`, `cJ_one`, `cJ_eq_div`); `rJ β x`: the sum over `2 ≤ m ≤ 6` of
  `(m + 1) · spinLevel m β · S_m (x)`, the part of the weight with the spins one to three
  (`rJ_chi`, `continuous_rJ`); `cut_weight_eq_sum`, `half_weight_eq_sum`: at a member `g`,
  `1 + 2 t χ g + rJ β (χ g)` is the sum over `m < 7` of `cJ β m · spinChar m g`, and
  `1 + 2 t χ g` the sum over `m < 2` (`sum_range_seven`).
* `taylor_eq_sum_spinChar`, `abs_exp_sub_sum_tiltPoly_le`, `abs_exp_sub_sum_tiltB_le`: the
  Taylor polynomial of the order `K` of `exp (κ χ g)` is the sum over `m < K` of
  `tiltPoly K m κ · spinChar m g`; for `0 ≤ κ ≤ κ'`, `2 κ' ≤ (K + 1) / 2` and `J ≤ K`,
  `exp (κ χ g)` less the sum over `m < J` of `tiltB m κ · spinChar m g` is at most
  `ρ (1 + Σ_{m < J} (m + 1)) + Σ_{J ≤ m < K} tiltPoly K m κ' · (m + 1)` in size, with
  `ρ = 2 (2 κ')^K / K!`.
* On the window `0.32956 ≤ β ≤ 0.32957` (`ballot_tabC`, `tiltZ_window_ge`, `tiltZ_window_le`,
  `abs_exp_sub_sum_tiltB_window_le`, `exp_window_le`, `full_weight_eq`, `rW_sub_rJ_chi`):
  `abs_rW_sub_rJ_chi_le`, `abs_rW_sub_rJ_le`: `|rW β x - rJ β x| ≤ 7 / 10⁷` at `x = χ g` and at
  every `-2 ≤ x ≤ 2` (`chi_diagRot`, `exists_chi_eq`); `full_weight_ge`: the weight over its mean
  is at least `49 / 100`; `cut_weight_ge`, `cut_weight_ge_real`: `48 / 100 ≤ 1 + 2 t x + rJ β x`;
  `full_weight_le_cut`, `full_weight_le_cut_real`:
  `1 + 2 t x + rW β x ≤ (1 + 15 / 10⁷) (1 + 2 t x + rJ β x)`.
* `hiLayerJ`, `hiTermJ`: `hiLayer`, `hiTerm` with `rJ` in the place of `rW`
  (`continuous_termJ_site`, `continuous_cutProd_site`, `continuous_cutProd_joint`,
  `half_add_hiJ`, `hiLayerJ_eq_sum`, `continuous_hiLayerJ`).
* `half_add_hiJ_eq_sum`: `halfLayer t V + hiLayerJ β V` is the sum over the maps `s` from the
  links to `{0, …, 6}` of the integral over the gauge members of the product over the links of
  `cJ β (s e) · spinChar (s e)` at the member of the link; `halfLayer_eq_sum_spins`: the maps
  with the values `0` and `1` give `halfLayer`; `hiLayerJ_eq_sum_spins`: `hiLayerJ β V` is the
  sum over the maps with a value from two on a link (`continuous_spinProd_site`,
  `cutProd_eq_sum`, `halfProd_eq_sum`, `filter_not_exists_eq`).
* On the slice `fun _ ↦ 2 * 2` at the window (`fullProd_le_cutProd`, `pow_window_le`):
  `half_add_hi_le_cut`: `halfLayer + hiLayer ≤ (1 + 3 / 10⁴) (halfLayer + hiLayerJ)` at every
  field; `hiLayer_le_cut`, `integral_hiLayer_le_cut`: the integral of `hiLayer` against the
  weight of the slice is at most `1 + 3 / 10⁴` times the integral of `hiLayerJ` plus `3 / 10⁴`
  times the integral of `halfLayer`; `integral_hiLayer_le_of_cut`: with a ceiling `UJ` of the
  integral of `hiLayerJ`, the ceiling `(1 + 3 / 10⁴) UJ + 3 / 10⁴ · 1.31656` of the integral of
  `hiLayer`.
* `su2_first_rung_from_tenth_of_hiLayerJ`: THE STATEMENT. If
  `(0.03246 + (0.31656 + ((1 + 3 / 10⁴) UJ + 3 / 10⁴ · 1.31656) - 0.23024))² < 49 / 2000` and on
  the window the integral of `hiLayerJ β V` against the weight of the slice is at most `UJ`
  times the total, then the coupling one step after `1 / 10` is a cold coupling of the swap
  defect of SU(2), and from a size on the swap defect at `1 / 10` is at most `1 / 700` and the
  step loses at most `1 / 700`. `su2_first_rung_from_tenth_of_hiLayerJ_number`: the same with
  `UJ = 373 / 10000`.

## From which hypotheses
The ceiling `UJ` of the integral of `hiLayerJ` against the weight of the slice on the window.

## The domain of the theorems
SU(2) at Wilson's weight; the bounds of the cut on the window `0.32956 ≤ β ≤ 0.32957`; the
sums over the maps on every slice; the integrals on the slice `fun _ ↦ 2 * 2`.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.CutOfTheSpinsAboveThree4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (continuous_weight)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D (card_link_four)
open Aperanton.SpinOneHalfTraceNumberWithTheLengthEight4D (halfLayer_side_four_window_le8)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.SpinsOfSU2OnTheLattice4D
  (spinLevel spinChar spinChar_zero spinChar_one continuous_spinChar)
open Aperanton.BallotMomentsOfSU2
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.MonopoleFreeOpenCylinder4D (su2DiagRot)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulCUT (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. A member of SU(2) with a given value of the character -/

section Member

/-- The character at a rotation of the diagonal subgroup. -/
theorem chi_diagRot (θ : ℝ) : χ (su2DiagRot θ) = 2 * Real.cos θ := by
  have h00 : ((su2DiagRot θ).1.1 0 0).re = Real.cos θ := by
    rfl
  rw [Aperanton.SU2HotWitness.charPlaq_eq, h00]

/-- Every number between `-2` and `2` is the character of a member of SU(2). -/
theorem exists_chi_eq {x : ℝ} (h1 : -2 ≤ x) (h2 : x ≤ 2) : ∃ g : SU2Group, χ g = x := by
  refine ⟨su2DiagRot (Real.arccos (x / 2)), ?_⟩
  rw [chi_diagRot, Real.cos_arccos (by linarith) (by linarith)]
  ring

end Member

/-! ## Section 2. The coefficients of the characters in Wilson's weight and the cut -/

section Coefficients

/-- The coefficient of the character of the spin `m / 2` in Wilson's weight of a plaquette over
its Haar mean. -/
def cJ (β : ℝ) (m : ℕ) : ℝ := if m = 0 then 1 else ((m : ℝ) + 1) * spinLevel m β

theorem cJ_eq (β : ℝ) (m : ℕ) : cJ β m = ((m : ℝ) + 1) * spinLevel m β := by
  unfold cJ
  split_ifs with h
  · rw [h, spinLevel_zero, Nat.cast_zero, zero_add, mul_one]
  · rfl

theorem cJ_zero (β : ℝ) : cJ β 0 = 1 := by
  rw [cJ_eq, spinLevel_zero, Nat.cast_zero, zero_add, mul_one]

theorem cJ_one (β : ℝ) : cJ β 1 = 2 * spinLevel 1 β := by
  rw [cJ_eq, Nat.cast_one, one_add_one_eq_two]

/-- The coefficient is the integral of the weight against the character over the mean of the
weight. -/
theorem cJ_eq_div (β : ℝ) (m : ℕ) : cJ β m = tiltB m β / tiltZ χ β := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [cJ_eq, spinLevel_eq, mul_div_assoc', mul_div_mul_left _ _ hm]

/-- The part of Wilson's weight of a plaquette over its Haar mean with the spins one, three
halves, two, five halves and three. -/
def rJ (β x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (2 : ℕ) 6,
    ((m : ℝ) + 1) * spinLevel m β * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x

theorem continuous_rJ (β : ℝ) : Continuous (rJ β) := by
  change Continuous fun x : ℝ ↦ ∑ m ∈ Finset.Icc (2 : ℕ) 6,
    ((m : ℝ) + 1) * spinLevel m β * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x
  exact continuous_finsetSum _ fun m _ ↦ continuous_const.mul (Polynomial.continuous _)

/-- The cut at a member: the sum of the characters of the spins one to three with their
coefficients. -/
theorem rJ_chi (β : ℝ) (g : SU2Group) :
    rJ β (χ g) = ∑ m ∈ Finset.Icc 2 6, cJ β m * spinChar m g := by
  change ∑ m ∈ Finset.Icc (2 : ℕ) 6, ((m : ℝ) + 1) * spinLevel m β * spinChar m g =
    ∑ m ∈ Finset.Icc 2 6, cJ β m * spinChar m g
  exact Finset.sum_congr rfl fun m _ ↦ by rw [cJ_eq]

/-- A sum over the numbers below seven: the terms at zero and one, and the sum from two to
six. -/
theorem sum_range_seven (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range 7, f m = f 0 + f 1 + ∑ m ∈ Finset.Icc 2 6, f m := by
  have e : Finset.range 7 = insert 0 (insert 1 (Finset.Icc 2 6)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 6) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · have h2 := (Finset.mem_Icc.mp h).1
      omega
  have h1 : (1 : ℕ) ∉ Finset.Icc 2 6 := by
    intro h
    have h2 := (Finset.mem_Icc.mp h).1
    omega
  rw [e, Finset.sum_insert h0, Finset.sum_insert h1, ← add_assoc]

/-- **The parts of the spins zero to three at a member**: the sum over `m < 7` of the
characters with their coefficients. -/
theorem cut_weight_eq_sum (β : ℝ) (g : SU2Group) :
    1 + 2 * spinLevel 1 β * χ g + rJ β (χ g) =
      ∑ m ∈ Finset.range 7, cJ β m * spinChar m g := by
  rw [sum_range_seven, cJ_zero, cJ_one, spinChar_zero, spinChar_one, one_mul, rJ_chi]

/-- The parts of the spins zero and one half at a member. -/
theorem half_weight_eq_sum (β : ℝ) (g : SU2Group) :
    1 + 2 * spinLevel 1 β * χ g = ∑ m ∈ Finset.range 2, cJ β m * spinChar m g := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, cJ_zero, cJ_one, spinChar_zero, spinChar_one,
    one_mul]

/-- The three parts of Wilson's weight are together the weight over its Haar mean. -/
theorem full_weight_eq (β x : ℝ) :
    1 + 2 * spinLevel 1 β * x + rW β x = Real.exp (β * x) / tiltZ χ β := by
  unfold rW
  ring

/-- The part with the spins from one less its cut, at a member. -/
theorem rW_sub_rJ_chi (β : ℝ) (g : SU2Group) :
    rW β (χ g) - rJ β (χ g) =
      (Real.exp (β * χ g) - ∑ m ∈ Finset.range 7, tiltB m β * spinChar m g) / tiltZ χ β := by
  have h := cut_weight_eq_sum β g
  have e : ∑ m ∈ Finset.range 7, cJ β m * spinChar m g =
      (∑ m ∈ Finset.range 7, tiltB m β * spinChar m g) / tiltZ χ β := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [cJ_eq_div, div_mul_eq_mul_div]
  rw [e] at h
  have hW := full_weight_eq β (χ g)
  rw [sub_div, ← h, ← hW]
  ring

end Coefficients

/-! ## Section 3. The exponential of the character in the characters of the spins -/

section Expansion

/-- The Taylor polynomial of the order `K` of `exp (κ χ)` at a member, in the characters of
the spins. -/
theorem taylor_eq_sum_spinChar (K : ℕ) (κ : ℝ) (g : SU2Group) :
    ∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ) =
      ∑ m ∈ Finset.range K, tiltPoly K m κ * spinChar m g := by
  have h1 : ∀ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ) =
      ∑ m ∈ Finset.range K, κ ^ n / (n.factorial : ℝ) * (ballot n m : ℝ) * spinChar m g := by
    intro n hn
    rw [mul_pow, charPlaq_pow_eq_sum_range (Finset.mem_range.mp hn) g, Finset.mul_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  unfold tiltPoly
  rw [Finset.sum_mul]

/-- The exponential of `κ χ` at a member is within `2 (2 |κ|)^K / K!` of the sum over the spins
below `K` of the Taylor polynomials times the characters. -/
theorem abs_exp_sub_sum_tiltPoly_le {K : ℕ} {κ : ℝ} (hκ : 2 * |κ| ≤ ((K : ℝ) + 1) / 2)
    (g : SU2Group) :
    |Real.exp (κ * χ g) - ∑ m ∈ Finset.range K, tiltPoly K m κ * spinChar m g| ≤
      2 * (2 * |κ|) ^ K / (K.factorial : ℝ) := by
  have hab : |κ * χ g| ≤ 2 * |κ| := by
    rw [abs_mul]
    calc |κ| * |χ g| ≤ |κ| * 2 :=
          mul_le_mul_of_nonneg_left (su2_abs_charPlaq_le_two g) (abs_nonneg κ)
      _ = 2 * |κ| := by ring
  have h1 := abs_exp_sub_taylor_le (x := κ * χ g) (K := K) (hab.trans hκ)
  rw [taylor_eq_sum_spinChar] at h1
  refine h1.trans ?_
  have hp : |κ * χ g| ^ K ≤ (2 * |κ|) ^ K := pow_le_pow_left₀ (abs_nonneg _) hab K
  exact div_factorial_le (by linarith) K

/-- **The exponential of the character less its parts of the spins below `J`.** For
`0 ≤ κ ≤ κ'` with `2 κ' ≤ (K + 1) / 2` and `J ≤ K`: the remainder of the series, the
differences of the integrals and their Taylor polynomials below `J`, and the Taylor polynomials
from `J` to `K`. -/
theorem abs_exp_sub_sum_tiltB_le {J K : ℕ} (hJK : J ≤ K) {κ κ' : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ κ') (hK : 2 * κ' ≤ ((K : ℝ) + 1) / 2) (g : SU2Group) :
    |Real.exp (κ * χ g) - ∑ m ∈ Finset.range J, tiltB m κ * spinChar m g| ≤
      2 * (2 * κ') ^ K / (K.factorial : ℝ) * (1 + ∑ m ∈ Finset.range J, ((m : ℝ) + 1)) +
        ∑ m ∈ Finset.Ico J K, tiltPoly K m κ' * ((m : ℝ) + 1) := by
  have habs : |κ| = κ := abs_of_nonneg hκ0
  have hκ'0 : 0 ≤ κ' := hκ0.trans hκ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * (2 * κ') ^ K / (K.factorial : ℝ) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    positivity
  have hρκ : 2 * (2 * κ) ^ K / (K.factorial : ℝ) ≤ ρ := by
    rw [hρ]
    have hp : (2 * κ) ^ K ≤ (2 * κ') ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
    exact div_factorial_le (by linarith) K
  have hKκ : 2 * |κ| ≤ ((K : ℝ) + 1) / 2 := by
    rw [habs]
    linarith
  have h1 := abs_exp_sub_sum_tiltPoly_le hKκ g
  rw [habs] at h1
  have h1' := h1.trans hρκ
  have hsplit := (Finset.sum_range_add_sum_Ico (fun m ↦ tiltPoly K m κ * spinChar m g) hJK).symm
  have e : Real.exp (κ * χ g) - ∑ m ∈ Finset.range J, tiltB m κ * spinChar m g =
      (Real.exp (κ * χ g) - ∑ m ∈ Finset.range K, tiltPoly K m κ * spinChar m g) +
        ∑ m ∈ Finset.range J, (tiltPoly K m κ - tiltB m κ) * spinChar m g +
        ∑ m ∈ Finset.Ico J K, tiltPoly K m κ * spinChar m g := by
    have e2 : ∑ m ∈ Finset.range J, (tiltPoly K m κ - tiltB m κ) * spinChar m g =
        ∑ m ∈ Finset.range J, tiltPoly K m κ * spinChar m g -
          ∑ m ∈ Finset.range J, tiltB m κ * spinChar m g := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ sub_mul _ _ _
    rw [hsplit, e2]
    ring
  have h2 : |∑ m ∈ Finset.range J, (tiltPoly K m κ - tiltB m κ) * spinChar m g| ≤
      ρ * ∑ m ∈ Finset.range J, ((m : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul]
    have hb := abs_tiltB_sub_le m (K := K) (κ := κ) hKκ
    rw [habs, abs_sub_comm] at hb
    exact mul_le_mul (hb.trans hρκ) (abs_spinChar_le m g) (abs_nonneg _) hρ0
  have h3 : |∑ m ∈ Finset.Ico J K, tiltPoly K m κ * spinChar m g| ≤
      ∑ m ∈ Finset.Ico J K, tiltPoly K m κ' * ((m : ℝ) + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (tiltPoly_nonneg K m hκ0)]
    exact mul_le_mul (tiltPoly_mono K m hκ0 hκ) (abs_spinChar_le m g) (abs_nonneg _)
      (tiltPoly_nonneg K m hκ'0)
  have e3 : ρ * (1 + ∑ m ∈ Finset.range J, ((m : ℝ) + 1)) +
      ∑ m ∈ Finset.Ico J K, tiltPoly K m κ' * ((m : ℝ) + 1) =
      ρ + ρ * ∑ m ∈ Finset.range J, ((m : ℝ) + 1) +
        ∑ m ∈ Finset.Ico J K, tiltPoly K m κ' * ((m : ℝ) + 1) := by ring
  rw [e, ← hρ, e3]
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h1' h2) h3)

end Expansion

/-! ## Section 4. The cut on the window of the first rung -/

section Window

set_option maxRecDepth 100000 in
/-- The entries of the ballot triangle to the row eleven that the Taylor polynomials of the order
twelve use: the columns zero and seven to eleven. -/
theorem ballot_tabC :
    ballot 0 0 = 1 ∧ ballot 1 0 = 0 ∧ ballot 2 0 = 1 ∧ ballot 3 0 = 0 ∧ ballot 4 0 = 2 ∧
    ballot 5 0 = 0 ∧ ballot 6 0 = 5 ∧ ballot 7 0 = 0 ∧ ballot 8 0 = 14 ∧ ballot 9 0 = 0 ∧
    ballot 10 0 = 42 ∧ ballot 11 0 = 0 ∧ ballot 0 7 = 0 ∧ ballot 1 7 = 0 ∧ ballot 2 7 = 0 ∧
    ballot 3 7 = 0 ∧ ballot 4 7 = 0 ∧ ballot 5 7 = 0 ∧ ballot 6 7 = 0 ∧ ballot 7 7 = 1 ∧
    ballot 8 7 = 0 ∧ ballot 9 7 = 8 ∧ ballot 10 7 = 0 ∧ ballot 11 7 = 44 ∧ ballot 0 8 = 0 ∧
    ballot 1 8 = 0 ∧ ballot 2 8 = 0 ∧ ballot 3 8 = 0 ∧ ballot 4 8 = 0 ∧ ballot 5 8 = 0 ∧
    ballot 6 8 = 0 ∧ ballot 7 8 = 0 ∧ ballot 8 8 = 1 ∧ ballot 9 8 = 0 ∧ ballot 10 8 = 9 ∧
    ballot 11 8 = 0 ∧ ballot 0 9 = 0 ∧ ballot 1 9 = 0 ∧ ballot 2 9 = 0 ∧ ballot 3 9 = 0 ∧
    ballot 4 9 = 0 ∧ ballot 5 9 = 0 ∧ ballot 6 9 = 0 ∧ ballot 7 9 = 0 ∧ ballot 8 9 = 0 ∧
    ballot 9 9 = 1 ∧ ballot 10 9 = 0 ∧ ballot 11 9 = 10 ∧ ballot 0 10 = 0 ∧ ballot 1 10 = 0 ∧
    ballot 2 10 = 0 ∧ ballot 3 10 = 0 ∧ ballot 4 10 = 0 ∧ ballot 5 10 = 0 ∧ ballot 6 10 = 0 ∧
    ballot 7 10 = 0 ∧ ballot 8 10 = 0 ∧ ballot 9 10 = 0 ∧ ballot 10 10 = 1 ∧ ballot 11 10 = 0 ∧
    ballot 0 11 = 0 ∧ ballot 1 11 = 0 ∧ ballot 2 11 = 0 ∧ ballot 3 11 = 0 ∧ ballot 4 11 = 0 ∧
    ballot 5 11 = 0 ∧ ballot 6 11 = 0 ∧ ballot 7 11 = 0 ∧ ballot 8 11 = 0 ∧ ballot 9 11 = 0 ∧
    ballot 10 11 = 0 ∧ ballot 11 11 = 1 := by
  refine ⟨
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;> decide

/-- The Haar mean of Wilson's weight on the window is at least `1.05`. -/
theorem tiltZ_window_ge {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    105 / 100 ≤ tiltZ χ β := by
  have hβ0 : 0 ≤ β := by linarith
  have habs : |β| = β := abs_of_nonneg hβ0
  have hK : 2 * (32957 / 100000 : ℝ) ≤ (((12 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have h0 := abs_le.mp (abs_tiltB_sub_le 0 (K := 12) (κ := β) (by rw [habs]; linarith))
  rw [habs, tiltB_zero] at h0
  have hmono : tiltPoly 12 0 (32956 / 100000) ≤ tiltPoly 12 0 β :=
    tiltPoly_mono 12 0 (by norm_num) hβ1
  have hρ : 2 * (2 * β) ^ 12 / ((12 : ℕ).factorial : ℝ) ≤ 29 / 10 ^ 12 := by
    have hp : (2 * β) ^ 12 ≤ (2 * (32957 / 100000 : ℝ)) ^ 12 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 12
    have h := div_factorial_le
      (show 2 * (2 * β) ^ 12 ≤ 2 * (2 * (32957 / 100000 : ℝ)) ^ 12 by linarith) 12
    refine h.trans ?_
    norm_num [Nat.factorial]
  have hval : 1055 / 1000 ≤ tiltPoly 12 0 (32956 / 100000) := by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabC, Nat.factorial]
  linarith [h0.1]

/-- The Haar mean of Wilson's weight on the window is at most `1.0554`. -/
theorem tiltZ_window_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    tiltZ χ β ≤ 10554 / 10000 := by
  have hK : 2 * (32957 / 100000 : ℝ) ≤ (((12 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have h := abs_tiltB_le 0 (K := 12) hβ0 hβ2 hK
  rw [tiltB_zero] at h
  refine (le_abs_self _).trans (h.trans ?_)
  norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabC, Nat.factorial]

/-- The exponential of the character less its parts of the spins zero to three, on the
window. -/
theorem abs_exp_sub_sum_tiltB_window_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : SU2Group) :
    |Real.exp (β * χ g) - ∑ m ∈ Finset.range 7, tiltB m β * spinChar m g| ≤
      7129 / 10 ^ 10 := by
  have hK : 2 * (32957 / 100000 : ℝ) ≤ (((12 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have h := abs_exp_sub_sum_tiltB_le (J := 7) (K := 12) (by norm_num) hβ0 hβ2 hK g
  refine h.trans ?_
  have hρ : 2 * (2 * (32957 / 100000 : ℝ)) ^ 12 / ((12 : ℕ).factorial : ℝ) ≤ 29 / 10 ^ 12 := by
    norm_num [Nat.factorial]
  have hsum : (1 : ℝ) + ∑ m ∈ Finset.range 7, ((m : ℝ) + 1) = 29 := by
    norm_num [Finset.sum_range_succ]
  have htail : ∑ m ∈ Finset.Ico 7 12, tiltPoly 12 m (32957 / 100000) * ((m : ℝ) + 1) ≤
      7120 / 10 ^ 10 := by
    rw [Finset.sum_Ico_eq_sum_range]
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabC, Nat.factorial]
  rw [hsum]
  calc 2 * (2 * (32957 / 100000 : ℝ)) ^ 12 / ((12 : ℕ).factorial : ℝ) * 29 +
        ∑ m ∈ Finset.Ico 7 12, tiltPoly 12 m (32957 / 100000) * ((m : ℝ) + 1)
      ≤ 29 / 10 ^ 12 * 29 + 7120 / 10 ^ 10 :=
        add_le_add (mul_le_mul_of_nonneg_right hρ (by norm_num)) htail
    _ ≤ 7129 / 10 ^ 10 := by norm_num

/-- **The cut of the spins above three at a member.** On the window the part of the weight with
the spins from one is within `7 / 10⁷` of its part with the spins one to three. -/
theorem abs_rW_sub_rJ_chi_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : SU2Group) : |rW β (χ g) - rJ β (χ g)| ≤ 7 / 10 ^ 7 := by
  have hβ0 : 0 ≤ β := by linarith
  have hZ := tiltZ_window_ge hβ1 hβ2
  have hZpos : 0 < tiltZ χ β := by linarith
  have hnum := abs_exp_sub_sum_tiltB_window_le hβ0 hβ2 g
  rw [rW_sub_rJ_chi, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
  calc |Real.exp (β * χ g) - ∑ m ∈ Finset.range 7, tiltB m β * spinChar m g|
      ≤ 7129 / 10 ^ 10 := hnum
    _ ≤ 7 / 10 ^ 7 * (105 / 100) := by norm_num
    _ ≤ 7 / 10 ^ 7 * tiltZ χ β := mul_le_mul_of_nonneg_left hZ (by norm_num)

theorem exp_window_le : Real.exp (65914 / 100000) ≤ 19332 / 10000 := by
  have h := Real.exp_bound' (x := (65914 / 100000 : ℝ)) (by norm_num) (by norm_num) (n := 8)
    (by norm_num)
  refine h.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Wilson's weight over its Haar mean is at least `49 / 100` on the window. -/
theorem full_weight_ge {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : SU2Group) : 49 / 100 ≤ 1 + 2 * spinLevel 1 β * χ g + rW β (χ g) := by
  have hβ0 : 0 ≤ β := by linarith
  have hZpos : 0 < tiltZ χ β := tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) β
  have hZle := tiltZ_window_le hβ0 hβ2
  have hχ := (abs_le.mp (su2_abs_charPlaq_le_two g)).1
  have h2 : β * (-2) ≤ β * χ g := mul_le_mul_of_nonneg_left hχ hβ0
  have hlow : -(65914 / 100000 : ℝ) ≤ β * χ g := by linarith
  have hE1 : Real.exp (-(65914 / 100000 : ℝ)) ≤ Real.exp (β * χ g) := Real.exp_le_exp.mpr hlow
  have hprod : Real.exp (-(65914 / 100000 : ℝ)) * Real.exp (65914 / 100000) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos : 0 < Real.exp (-(65914 / 100000 : ℝ)) := Real.exp_pos _
  have hmul : Real.exp (-(65914 / 100000 : ℝ)) * Real.exp (65914 / 100000) ≤
      Real.exp (-(65914 / 100000 : ℝ)) * (19332 / 10000) :=
    mul_le_mul_of_nonneg_left exp_window_le hpos.le
  rw [full_weight_eq, le_div_iff₀ hZpos]
  linarith

/-- **The weight cut at the spin three is at least `48 / 100` on the window.** -/
theorem cut_weight_ge {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : SU2Group) : 48 / 100 ≤ 1 + 2 * spinLevel 1 β * χ g + rJ β (χ g) := by
  have h1 := full_weight_ge hβ1 hβ2 g
  have h2 := (abs_le.mp (abs_rW_sub_rJ_chi_le hβ1 hβ2 g)).2
  linarith

/-- **The weight over its mean is at most `1 + 15 / 10⁷` times its cut at the spin three.** -/
theorem full_weight_le_cut {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : SU2Group) :
    1 + 2 * spinLevel 1 β * χ g + rW β (χ g) ≤
      (1 + 15 / 10 ^ 7) * (1 + 2 * spinLevel 1 β * χ g + rJ β (χ g)) := by
  have h1 := cut_weight_ge hβ1 hβ2 g
  have h2 := (abs_le.mp (abs_rW_sub_rJ_chi_le hβ1 hβ2 g)).2
  linarith

/-- The cut of the spins above three at every number between `-2` and `2`. -/
theorem abs_rW_sub_rJ_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {x : ℝ} (hx1 : -2 ≤ x) (hx2 : x ≤ 2) : |rW β x - rJ β x| ≤ 7 / 10 ^ 7 := by
  obtain ⟨g, hg⟩ := exists_chi_eq hx1 hx2
  rw [← hg]
  exact abs_rW_sub_rJ_chi_le hβ1 hβ2 g

theorem cut_weight_ge_real {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {x : ℝ} (hx1 : -2 ≤ x) (hx2 : x ≤ 2) : 48 / 100 ≤ 1 + 2 * spinLevel 1 β * x + rJ β x := by
  obtain ⟨g, hg⟩ := exists_chi_eq hx1 hx2
  rw [← hg]
  exact cut_weight_ge hβ1 hβ2 g

theorem full_weight_le_cut_real {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {x : ℝ} (hx1 : -2 ≤ x) (hx2 : x ≤ 2) :
    1 + 2 * spinLevel 1 β * x + rW β x ≤
      (1 + 15 / 10 ^ 7) * (1 + 2 * spinLevel 1 β * x + rJ β x) := by
  obtain ⟨g, hg⟩ := exists_chi_eq hx1 hx2
  rw [← hg]
  exact full_weight_le_cut hβ1 hβ2 g

end Window

/-! ## Section 5. The layer cut at the spin three and its sum over the maps to the spins -/

section Layer

/-- The part of the layer on the diagonal with a spin from one to three on a link, over the
level of the vacuum: `hiLayer` with the weight cut at the spin three. -/
def hiLayerJ {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (V : Link3D M → SU2Group) : ℝ :=
  ∫ τ, (∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) -
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e)) ∂(siteHaar3D SU2Group M)

/-- The term of a set `B` of links: the part with the spins one to three on the links of `B`,
the parts of the spins zero and one half on the other links. -/
def hiTermJ {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (V : Link3D M → SU2Group)
    (B : Finset (Link3D M)) : ℝ :=
  ∫ τ, (∏ e ∈ B, rJ β (linkF V τ e)) *
    ∏ e ∈ Finset.univ \ B, (1 + 2 * spinLevel 1 β * linkF V τ e) ∂(siteHaar3D SU2Group M)

theorem continuous_termJ_site {M : Fin 3 → ℕ} (β : ℝ) (V : Link3D M → SU2Group)
    (B A : Finset (Link3D M)) :
    Continuous fun τ : Site3D M → SU2Group ↦
      (∏ e ∈ B, rJ β (linkF V τ e)) * ∏ e ∈ A, (1 + 2 * spinLevel 1 β * linkF V τ e) :=
  (continuous_finsetProd B fun e _ ↦ (continuous_rJ β).comp (continuous_linkF_site V e)).mul
    (continuous_finsetProd A fun e _ ↦
      continuous_const.add (continuous_const.mul (continuous_linkF_site V e)))

theorem continuous_cutProd_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) :=
  continuous_finsetProd _ fun e _ ↦
    (continuous_const.add (continuous_const.mul (continuous_linkF_site V e))).add
      ((continuous_rJ β).comp (continuous_linkF_site V e))

theorem continuous_cutProd_joint {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF q.1 q.2 e + rJ β (linkF q.1 q.2 e)) :=
  continuous_finsetProd _ fun e _ ↦
    (continuous_const.add (continuous_const.mul (continuous_linkF_joint e))).add
      ((continuous_rJ β).comp (continuous_linkF_joint e))

/-- The spin one half part and the part with a spin from one to three are together the integral
of the product over the links of the weight cut at the spin three. -/
theorem half_add_hiJ {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) :
    halfLayer (spinLevel 1 β) V + hiLayerJ β V =
      ∫ τ, ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e))
        ∂(siteHaar3D SU2Group M) := by
  unfold halfLayer hiLayerJ
  exact integral_add_sub_site (continuous_halfProd_site (spinLevel 1 β) V)
    (continuous_cutProd_site β V)

/-- The part with a spin from one to three, set by set: the sum over the sets `B` of links that
are not empty of the term of `B`. -/
theorem hiLayerJ_eq_sum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) :
    hiLayerJ β V =
      ∑ B ∈ (Finset.univ : Finset (Link3D M)).powerset.erase ∅, hiTermJ β V B := by
  unfold hiLayerJ hiTermJ
  rw [← integral_finsetSum _ fun B _ ↦
    integrable_of_continuous_site (continuous_termJ_site β V B (Finset.univ \ B))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) -
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e) =
    ∑ B ∈ (Finset.univ : Finset (Link3D M)).powerset.erase ∅,
      (∏ e ∈ B, rJ β (linkF V τ e)) *
        ∏ e ∈ Finset.univ \ B, (1 + 2 * spinLevel 1 β * linkF V τ e)
  have h1 : ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) =
      ∑ B ∈ (Finset.univ : Finset (Link3D M)).powerset,
        (∏ e ∈ B, rJ β (linkF V τ e)) *
          ∏ e ∈ Finset.univ \ B, (1 + 2 * spinLevel 1 β * linkF V τ e) :=
    (Finset.prod_congr rfl fun e _ ↦ add_comm _ _).trans (Finset.prod_add _ _ _)
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), Finset.prod_empty, one_mul,
    Finset.sdiff_empty]
  ring

theorem continuous_hiLayerJ {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) :
    Continuous fun V : Link3D M → SU2Group ↦ hiLayerJ β V := by
  change Continuous fun V : Link3D M → SU2Group ↦
    ∫ τ, (∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) -
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e)) ∂(siteHaar3D SU2Group M)
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) -
      ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e))
    ((continuous_cutProd_joint β).sub (continuous_halfProd_joint (spinLevel 1 β)))

/-- The product over the links of the characters of the spins `s e` at the members of the
links, with their coefficients, as a function of the gauge members. -/
theorem continuous_spinProd_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) (s : Link3D M → ℕ) :
    Continuous fun τ : Site3D M → SU2Group ↦
      ∏ e : Link3D M,
        cJ β (s e) * spinChar (s e) (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹) :=
  continuous_finsetProd _ fun e _ ↦ continuous_const.mul
    ((continuous_spinChar (s e)).comp
      ((((continuous_apply e.1).mul continuous_const).mul (continuous_apply (far e)).inv).mul
        continuous_const))

/-- The product over the links of the weight cut at the spin three is the sum over the maps
from the links to `{0, …, 6}` of the products of the characters with their coefficients. -/
theorem cutProd_eq_sum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) (τ : Site3D M → SU2Group) :
    ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) =
      ∑ s ∈ Fintype.piFinset (fun _ : Link3D M ↦ Finset.range 7),
        ∏ e : Link3D M,
          cJ β (s e) * spinChar (s e) (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹) := by
  have h := Finset.prod_univ_sum (fun _ : Link3D M ↦ Finset.range 7)
    (fun (e : Link3D M) (m : ℕ) ↦
      cJ β m * spinChar m (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹))
  refine Eq.trans (Finset.prod_congr rfl fun e _ ↦ ?_) h
  exact cut_weight_eq_sum β (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹)

/-- **The spin one half part and the part with a spin from one to three, over the maps to the
spins.** Their sum is the sum over the maps `s` from the links to `{0, …, 6}` of the integral
over the gauge members of the product over the links of `cJ β (s e)` times the character of the
spin `s e / 2` at the member of the link. -/
theorem half_add_hiJ_eq_sum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) :
    halfLayer (spinLevel 1 β) V + hiLayerJ β V =
      ∑ s ∈ Fintype.piFinset (fun _ : Link3D M ↦ Finset.range 7),
        ∫ τ, ∏ e : Link3D M,
          cJ β (s e) * spinChar (s e) (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹)
          ∂(siteHaar3D SU2Group M) := by
  rw [half_add_hiJ, ← integral_finsetSum _ fun s _ ↦
    integrable_of_continuous_site (continuous_spinProd_site β V s)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ cutProd_eq_sum β V τ)

/-- The product over the links of the parts of the spins zero and one half is the sum over the
maps from the links to `{0, 1}`. -/
theorem halfProd_eq_sum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) (τ : Site3D M → SU2Group) :
    ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e) =
      ∑ s ∈ Fintype.piFinset (fun _ : Link3D M ↦ Finset.range 2),
        ∏ e : Link3D M,
          cJ β (s e) * spinChar (s e) (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹) := by
  have h := Finset.prod_univ_sum (fun _ : Link3D M ↦ Finset.range 2)
    (fun (e : Link3D M) (m : ℕ) ↦
      cJ β m * spinChar m (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹))
  refine Eq.trans (Finset.prod_congr rfl fun e _ ↦ ?_) h
  exact half_weight_eq_sum β (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹)

/-- The spin one half part is the sum over the maps from the links to `{0, 1}`. -/
theorem halfLayer_eq_sum_spins {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) :
    halfLayer (spinLevel 1 β) V =
      ∑ s ∈ Fintype.piFinset (fun _ : Link3D M ↦ Finset.range 2),
        ∫ τ, ∏ e : Link3D M,
          cJ β (s e) * spinChar (s e) (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹)
          ∂(siteHaar3D SU2Group M) := by
  unfold halfLayer
  rw [← integral_finsetSum _ fun s _ ↦
    integrable_of_continuous_site (continuous_spinProd_site β V s)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ halfProd_eq_sum β V τ)

/-- The maps to `{0, …, 6}` with no value from two on are the maps to `{0, 1}`. -/
theorem filter_not_exists_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] :
    (Fintype.piFinset (fun _ : Link3D M ↦ Finset.range 7)).filter
        (fun s ↦ ¬ ∃ e, 2 ≤ s e) =
      Fintype.piFinset (fun _ : Link3D M ↦ Finset.range 2) := by
  ext s
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, not_exists, not_le]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨fun e ↦ (h e).trans (by norm_num), h⟩

/-- **The part with a spin from one to three, over the maps to the spins.** It is the sum over
the maps `s` from the links to `{0, …, 6}` with a value from two on at a link of the integral
over the gauge members of the product over the links of `cJ β (s e)` times the character of the
spin `s e / 2` at the member of the link. -/
theorem hiLayerJ_eq_sum_spins {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (V : Link3D M → SU2Group) :
    hiLayerJ β V =
      ∑ s ∈ (Fintype.piFinset (fun _ : Link3D M ↦ Finset.range 7)).filter
          (fun s ↦ ∃ e, 2 ≤ s e),
        ∫ τ, ∏ e : Link3D M,
          cJ β (s e) * spinChar (s e) (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹)
          ∂(siteHaar3D SU2Group M) := by
  have h7 := half_add_hiJ_eq_sum β V
  have h2 := halfLayer_eq_sum_spins β V
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s : Link3D M → ℕ ↦ ∃ e, 2 ≤ s e),
    filter_not_exists_eq, ← h2] at h7
  linarith

end Layer

/-! ## Section 6. The trace of one step from the layer cut at the spin three -/

section Trace

/-- The product over the links of the weight over its mean is at most `1 + 15 / 10⁷` to the
number of the links times the product of the weight cut at the spin three. -/
theorem fullProd_le_cutProd {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (V : Link3D M → SU2Group)
    (τ : Site3D M → SU2Group) :
    ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rW β (linkF V τ e)) ≤
      (1 + 15 / 10 ^ 7) ^ Fintype.card (Link3D M) *
        ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) := by
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun e _ ↦ ?_) fun e _ ↦ ?_
  · exact (by norm_num : (0 : ℝ) ≤ 49 / 100).trans
      (full_weight_ge hβ1 hβ2 (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹))
  · exact full_weight_le_cut hβ1 hβ2 (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹)

theorem pow_window_le : (1 + 15 / 10 ^ 7 : ℝ) ^ 192 ≤ 1 + 3 / 10 ^ 4 := by norm_num

/-- **The two parts of the layer and their cut, at every field.** On the slice of side four at
the window. -/
theorem half_add_hi_le_cut {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (V : Link3D M4 → SU2Group) :
    halfLayer (spinLevel 1 β) V + hiLayer β V ≤
      (1 + 3 / 10 ^ 4) * (halfLayer (spinLevel 1 β) V + hiLayerJ β V) := by
  rw [half_add_hi, half_add_hiJ, ← integral_const_mul]
  refine integral_mono (integrable_of_continuous_site (continuous_fullProd_site β V))
    (integrable_of_continuous_site (continuous_const.mul (continuous_cutProd_site β V)))
    fun τ ↦ ?_
  have h := fullProd_le_cutProd hβ1 hβ2 V τ
  have hc : (1 + 15 / 10 ^ 7 : ℝ) ^ Fintype.card (Link3D M4) ≤ 1 + 3 / 10 ^ 4 :=
    (le_of_eq (congrArg (fun n : ℕ ↦ (1 + 15 / 10 ^ 7 : ℝ) ^ n) card_link_four)).trans
      pow_window_le
  have h0 : 0 ≤ ∏ e : Link3D M4,
      (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) :=
    Finset.prod_nonneg fun e _ ↦ (by norm_num : (0 : ℝ) ≤ 48 / 100).trans
      (cut_weight_ge hβ1 hβ2 (τ e.1 * V e * (τ (far e))⁻¹ * (V e)⁻¹))
  exact h.trans (mul_le_mul_of_nonneg_right hc h0)

/-- The part with a spin from one on a link, from its cut and the spin one half part. -/
theorem hiLayer_le_cut {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (V : Link3D M4 → SU2Group) :
    hiLayer β V ≤
      (1 + 3 / 10 ^ 4) * hiLayerJ β V + 3 / 10 ^ 4 * halfLayer (spinLevel 1 β) V := by
  have h := half_add_hi_le_cut hβ1 hβ2 V
  linarith

/-- **The integral of the part with a spin from one against the weight of the slice, from its
cut.** On the slice of side four at the window. -/
theorem integral_hiLayer_le_cut {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) :
    ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      (1 + 3 / 10 ^ 4) *
          ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) +
        3 / 10 ^ 4 *
          ∫ V, halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M4) := by
  have hw : ∀ q : Plane4, Continuous (wilsonP χ β q) := fun _ ↦ continuous_weight β
  have hw0 : ∀ (q : Plane4) (g : SU2Group), 0 ≤ wilsonP χ β q g := fun _ _ ↦
    (Real.exp_pos _).le
  have hS : Continuous fun V : Link3D M4 → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have h1 : Integrable (fun V : Link3D M4 → SU2Group ↦
      hiLayer β V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M4) :=
    integrable_of_continuous_slice ((continuous_hiLayer β).mul hS)
  have h2 : Integrable (fun V : Link3D M4 → SU2Group ↦
      hiLayerJ β V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M4) :=
    integrable_of_continuous_slice ((continuous_hiLayerJ β).mul hS)
  have h3 : Integrable (fun V : Link3D M4 → SU2Group ↦
      halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M4) :=
    integrable_of_continuous_slice ((continuous_halfLayer_slice (spinLevel 1 β)).mul hS)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h2.const_mul _) (h3.const_mul _)]
  refine integral_mono h1 ((h2.const_mul _).add (h3.const_mul _)) fun V ↦ ?_
  have h := hiLayer_le_cut hβ1 hβ2 V
  have hs := spatW_nonneg SU2Group hw0 V
  have hm := mul_le_mul_of_nonneg_right h hs
  change hiLayer β V * spatW SU2Group (wilsonP χ β) V ≤
    (1 + 3 / 10 ^ 4) * (hiLayerJ β V * spatW SU2Group (wilsonP χ β) V) +
      3 / 10 ^ 4 * (halfLayer (spinLevel 1 β) V * spatW SU2Group (wilsonP χ β) V)
  linarith

/-- **The ceiling of the part with a spin from one, from a ceiling of its cut.** On the slice
of side four at the window: if the integral of `hiLayerJ β V` against the weight of the slice is
at most `UJ` times the total, the integral of `hiLayer β V` is at most
`(1 + 3 / 10⁴) UJ + 3 / 10⁴ · 1.31656` times the total. -/
theorem integral_hiLayer_le_of_cut {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {UJ : ℝ}
    (hJ : ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      UJ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
    ∫ V, hiLayer β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      ((1 + 3 / 10 ^ 4) * UJ + 3 / 10 ^ 4 * (131656 / 100000)) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have h1 := integral_hiLayer_le_cut hβ1 hβ2
  have h3 := halfLayer_side_four_window_le8 hβ1 hβ2
  linarith

end Trace

/-! ## Section 7. The first rung from the layer cut at the spin three -/

section Rung

open Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.FirstRungFromThePartWithASpinFromOne4D (su2_first_rung_from_tenth_of_hiLayer)

/-- **The first rung of SU(2) from the part of the trace of one step with a spin from one to
three on a link.** On the slice `fun _ ↦ 2 * 2`: if on the window `0.32956 ≤ β ≤ 0.32957` the
integral of `hiLayerJ β V` against the weight of the slice is at most `UJ` times the total of
the weight, with
`(0.03246 + (0.31656 + ((1 + 3 / 10⁴) UJ + 3 / 10⁴ · 1.31656) - 0.23024))² < 49 / 2000`, then
the coupling one step after `1 / 10` is a cold coupling, and from a size on the swap defect at
`1 / 10` is at most `1 / 700` and the step loses at most `1 / 700`. -/
theorem su2_first_rung_from_tenth_of_hiLayerJ {UJ : ℝ}
    (hU : (3246 / 100000 + (31656 / 100000 +
      ((1 + 3 / 10 ^ 4) * UJ + 3 / 10 ^ 4 * (131656 / 100000)) - 23024 / 100000)) ^ 2 <
        (49 / 2000 : ℝ))
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) ≤
        UJ * ∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 :=
  su2_first_rung_from_tenth_of_hiLayer
    (Uhi := (1 + 3 / 10 ^ 4) * UJ + 3 / 10 ^ 4 * (131656 / 100000)) hU fun β hβ1 hβ2 ↦
      integral_hiLayer_le_of_cut hβ1 hβ2 (h β hβ1 hβ2)

/-- **The same with the number `373 / 10000`.** -/
theorem su2_first_rung_from_tenth_of_hiLayerJ_number
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) ≤
        373 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 :=
  su2_first_rung_from_tenth_of_hiLayerJ (UJ := 373 / 10000) (by norm_num) h

end Rung

end

end Aperanton.CutOfTheSpinsAboveThree4D
