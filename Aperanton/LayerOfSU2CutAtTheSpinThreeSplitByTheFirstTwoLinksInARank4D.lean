/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PartOfTheTraceOfOneStepOfSU2WithASpinFromOneCutAtTheSpinThree4D
import Aperanton.LayerWithTheSpinOneAtOneLinkSummedOverTheSetsOfTheOtherLinks4D

/-!
# The layer of SU(2) cut at the spin three, split by the first two links in a rank

Namespace `Aperanton.TelescopedSplitOfTheCutLayer4D`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_hiLayerJ`: the ceiling
`UJ` of the integral of `hiLayerJ` against the weight of the slice. With this root `hiLayerJ` is
three sums: the layers with the spin one at one link, the layers with one link at a spin from
three halves, and the terms of the pairs of links, each with the two first links of the pair in a
rank at a spin from one and the whole weight on the links after the second.

## What it proves
* `tiltB_nonneg`, `spinLevel_nonneg`, `cJ_nonneg`: at a coupling that is not negative the
  integral of Wilson's weight against the character of every spin, the level of every spin and
  the coefficient `cJ β m` are not negative.
* On the window `0.32956 ≤ β ≤ 0.32957` (`ballot_tabD`, `tiltZ_window_floor`, `cJ_le_of_poly`):
  `cJ_two_window_le`, `cJ_three_window_le`, `cJ_four_window_le`, `cJ_five_window_le`,
  `cJ_six_window_le`: `cJ β 2 ≤ 0.052882`, `cJ β 3 ≤ 0.0057781`, `cJ β 4 ≤ 0.00047441`,
  `cJ β 5 ≤ 0.000031186`, `cJ β 6 ≤ 0.0000017097`.
* `prod_add_telescope`: for an injective rank `ρ` on an index type and a finite set `s`,
  the product over `s` of `H f + r f` is the product of `H f` plus the sum over `e` in `s` of
  (the product of `H f` over the `f` of `s` below `e`) times `r e` times (the product of
  `H f + r f` over the `f` of `s` above `e`). `prod_full_eq_telescope`: over a finite index
  type, the product of `H f + r f` is the product of `H f`, plus the sum over `e` of `r e` times
  the product of `H f` over `f ≠ e`, plus the sum over the pairs `ρ e < ρ e'` of
  `r e · r e'` times the product of `H f` over `f ≠ e` below `e'` times the product of
  `H f + r f` over the `f` above `e'`.
* `leadF`, `oneF`, `pairF`: the three integrands; `oneJ β e V`: the integral over the gauge
  members of `(rJ β x_e - cJ β 2 · (x_e² - 1))` times the product over the other links of
  `1 + 2 t x_f`; `pairJ ρ β e e' V`: the integral of `rJ β x_e · rJ β x_e'` times the product of
  `1 + 2 t x_f` over `f ≠ e` below `e'` times the product of `1 + 2 t x_f + rJ β x_f` over
  the `f` above `e'` (`oneJ_eq`, `pairJ_eq`, `oneLayer_eq_integral_leadF`).
* `cutProd_sub_halfProd_eq`, `hiLayerJ_eq_leading_add_one_add_pairs`: THE SPLIT. On every
  slice, for an injective rank `ρ` of the links,
  `hiLayerJ β V = cJ β 2 · Σ_e oneLayer t e (the links other than e) V + Σ_e oneJ β e V +
  Σ_{ρ e < ρ e'} pairJ ρ β e e' V`.
* `continuous_oneLayer_slice`, `continuous_oneJ`, `continuous_pairJ`,
  `integral_hiLayerJ_split`: the three families are continuous in the field, and the integral
  of `hiLayerJ` against the weight of the slice is the same combination of the integrals of the
  three families (`integral_three_sums`, `three_sums_mul`, with the continuity of the
  integrands `continuous_halfOn_site`, `continuous_cutOn_site`, `continuous_halfOn_joint`,
  `continuous_cutOn_joint`, `continuous_leadF_joint`, `continuous_oneF_joint`,
  `continuous_pairF_joint`, `continuous_leadF_site`, `continuous_oneF_site`,
  `continuous_pairF_site`).

## From which hypotheses
None beyond the injectivity of the rank; the ceilings of the coefficients on the window
`0.32956 ≤ β ≤ 0.32957`.

## The domain of the theorems
SU(2) at Wilson's weight; the signs at every coupling that is not negative; the split on every
slice.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.TelescopedSplitOfTheCutLayer4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (continuous_weight)
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.SpinOneAtOneLinkOfTheLayer4D (oneLayer)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel spinChar)
open Aperanton.BallotMomentsOfSU2

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The signs of the levels -/

section Signs

/-- **The integral of Wilson's weight against the character of a spin is not negative** at a
coupling that is not negative: its Taylor polynomials are not negative and their remainders tend
to zero. -/
theorem tiltB_nonneg (m : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ tiltB m κ := by
  have habs : |κ| = κ := abs_of_nonneg hκ
  have hlim : Filter.Tendsto (fun K : ℕ ↦ -(2 * ((2 * κ) ^ K / (K.factorial : ℝ))))
      Filter.atTop (nhds 0) := by
    have h := ((FloorSemiring.tendsto_pow_div_factorial_atTop (2 * κ)).const_mul 2).neg
    rw [mul_zero, neg_zero] at h
    exact h
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (4 * κ))] with K hK
  have h4 : 4 * κ ≤ (K : ℝ) := (Nat.le_ceil (4 * κ)).trans (Nat.cast_le.mpr hK)
  have hK' : 2 * |κ| ≤ ((K : ℝ) + 1) / 2 := by
    rw [habs]
    linarith
  have h := (abs_le.mp (abs_tiltB_sub_le m (K := K) (κ := κ) hK')).1
  rw [habs] at h
  have hp := tiltPoly_nonneg K m hκ
  have e : 2 * (2 * κ) ^ K / (K.factorial : ℝ) = 2 * ((2 * κ) ^ K / (K.factorial : ℝ)) := by
    ring
  rw [e] at h
  change -(2 * ((2 * κ) ^ K / (K.factorial : ℝ))) ≤ tiltB m κ
  linarith

/-- The level of every spin is not negative at a coupling that is not negative. -/
theorem spinLevel_nonneg (m : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ spinLevel m κ := by
  rw [spinLevel_eq]
  exact div_nonneg (tiltB_nonneg m hκ)
    (mul_nonneg (by positivity) (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) κ).le)

/-- The coefficient of the character of every spin in Wilson's weight over its mean is not
negative at a coupling that is not negative. -/
theorem cJ_nonneg (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ cJ β m := by
  rw [cJ_eq]
  exact mul_nonneg (by positivity) (spinLevel_nonneg m hβ)

end Signs

/-! ## Section 2. The ceilings of the coefficients on the window of the first rung -/

section Ceilings

set_option maxRecDepth 100000 in
/-- The entries of the ballot triangle to the row eleven in the columns two to six. -/
theorem ballot_tabD :
    ballot 0 2 = 0 ∧ ballot 1 2 = 0 ∧ ballot 2 2 = 1 ∧ ballot 3 2 = 0 ∧ ballot 4 2 = 3 ∧
    ballot 5 2 = 0 ∧ ballot 6 2 = 9 ∧ ballot 7 2 = 0 ∧ ballot 8 2 = 28 ∧ ballot 9 2 = 0 ∧
    ballot 10 2 = 90 ∧ ballot 11 2 = 0 ∧ ballot 0 3 = 0 ∧ ballot 1 3 = 0 ∧ ballot 2 3 = 0 ∧
    ballot 3 3 = 1 ∧ ballot 4 3 = 0 ∧ ballot 5 3 = 4 ∧ ballot 6 3 = 0 ∧ ballot 7 3 = 14 ∧
    ballot 8 3 = 0 ∧ ballot 9 3 = 48 ∧ ballot 10 3 = 0 ∧ ballot 11 3 = 165 ∧ ballot 0 4 = 0 ∧
    ballot 1 4 = 0 ∧ ballot 2 4 = 0 ∧ ballot 3 4 = 0 ∧ ballot 4 4 = 1 ∧ ballot 5 4 = 0 ∧
    ballot 6 4 = 5 ∧ ballot 7 4 = 0 ∧ ballot 8 4 = 20 ∧ ballot 9 4 = 0 ∧ ballot 10 4 = 75 ∧
    ballot 11 4 = 0 ∧ ballot 0 5 = 0 ∧ ballot 1 5 = 0 ∧ ballot 2 5 = 0 ∧ ballot 3 5 = 0 ∧
    ballot 4 5 = 0 ∧ ballot 5 5 = 1 ∧ ballot 6 5 = 0 ∧ ballot 7 5 = 6 ∧ ballot 8 5 = 0 ∧
    ballot 9 5 = 27 ∧ ballot 10 5 = 0 ∧ ballot 11 5 = 110 ∧ ballot 0 6 = 0 ∧ ballot 1 6 = 0 ∧
    ballot 2 6 = 0 ∧ ballot 3 6 = 0 ∧ ballot 4 6 = 0 ∧ ballot 5 6 = 0 ∧ ballot 6 6 = 1 ∧
    ballot 7 6 = 0 ∧ ballot 8 6 = 7 ∧ ballot 9 6 = 0 ∧ ballot 10 6 = 35 ∧ ballot 11 6 = 0 := by
  refine ⟨
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The Haar mean of Wilson's weight on the window is at least `1.0552`. -/
theorem tiltZ_window_floor {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    10552 / 10000 ≤ tiltZ χ β := by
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
  have hval : 10552 / 10000 + 29 / 10 ^ 12 ≤ tiltPoly 12 0 (32956 / 100000) := by
    norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabC, Nat.factorial]
  linarith [h0.1]

/-- A ceiling of a coefficient on the window from the Taylor polynomial of the order twelve at
the upper end of the window. -/
theorem cJ_le_of_poly {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (m : ℕ)
    {c : ℝ} (hc : 0 ≤ c)
    (hnum : tiltPoly 12 m (32957 / 100000) +
      2 * (2 * (32957 / 100000 : ℝ)) ^ 12 / ((12 : ℕ).factorial : ℝ) ≤ c * (10552 / 10000)) :
    cJ β m ≤ c := by
  have hβ0 : 0 ≤ β := by linarith
  have hZ := tiltZ_window_floor hβ1 hβ2
  have hZpos : 0 < tiltZ χ β := by linarith
  have hK : 2 * (32957 / 100000 : ℝ) ≤ (((12 : ℕ) : ℝ) + 1) / 2 := by norm_num
  have h := abs_tiltB_le m (K := 12) hβ0 hβ2 hK
  rw [cJ_eq_div, div_le_iff₀ hZpos]
  calc tiltB m β ≤ |tiltB m β| := le_abs_self _
    _ ≤ tiltPoly 12 m (32957 / 100000) +
        2 * (2 * (32957 / 100000 : ℝ)) ^ 12 / ((12 : ℕ).factorial : ℝ) := h
    _ ≤ c * (10552 / 10000) := hnum
    _ ≤ c * tiltZ χ β := mul_le_mul_of_nonneg_left hZ hc

/-- The coefficient of the spin one on the window. -/
theorem cJ_two_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    cJ β 2 ≤ 52882 / 10 ^ 6 :=
  cJ_le_of_poly hβ1 hβ2 2 (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])

/-- The coefficient of the spin three halves on the window. -/
theorem cJ_three_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    cJ β 3 ≤ 57781 / 10 ^ 7 :=
  cJ_le_of_poly hβ1 hβ2 3 (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])

/-- The coefficient of the spin two on the window. -/
theorem cJ_four_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    cJ β 4 ≤ 47441 / 10 ^ 8 :=
  cJ_le_of_poly hβ1 hβ2 4 (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])

/-- The coefficient of the spin five halves on the window. -/
theorem cJ_five_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    cJ β 5 ≤ 31186 / 10 ^ 9 :=
  cJ_le_of_poly hβ1 hβ2 5 (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])

/-- The coefficient of the spin three on the window. -/
theorem cJ_six_window_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    cJ β 6 ≤ 17097 / 10 ^ 10 :=
  cJ_le_of_poly hβ1 hβ2 6 (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tabD, Nat.factorial])

end Ceilings

/-! ## Section 3. A product of sums by the first and the first two members in a rank -/

section Telescope

/-- **A product of sums by the first member in a rank at the second summand.** For an
injective rank `ρ` and a finite set `s`: the product over `s` of `H f + r f` is the product of
`H f`, plus the sum over `e` in `s` of the product of `H f` over the `f` of `s` below `e`,
times `r e`, times the product of `H f + r f` over the `f` of `s` above `e`. -/
theorem prod_add_telescope {ι R : Type*} [CommRing R] (ρ : ι → ℕ)
    (hρ : Function.Injective ρ) (H r : ι → R) (s : Finset ι) :
    ∏ f ∈ s, (H f + r f) = ∏ f ∈ s, H f +
      ∑ e ∈ s, (∏ f ∈ s.filter (fun f ↦ ρ f < ρ e), H f) * r e *
        ∏ f ∈ s.filter (fun f ↦ ρ e < ρ f), (H f + r f) := by
  classical
  refine Finset.induction_on_max_value ρ s ?_ ?_
  · simp
  · intro a s ha hmax ih
    have hlt : ∀ x ∈ s, ρ x < ρ a := fun x hx ↦
      lt_of_le_of_ne (hmax x hx) fun h ↦ ha (by rw [← hρ h]; exact hx)
    have e1 : (insert a s).filter (fun f ↦ ρ f < ρ a) = s := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx | hx, hlt'⟩
        · rw [hx] at hlt'
          exact absurd hlt' (lt_irrefl _)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hlt x hx⟩
    have e2 : (insert a s).filter (fun f ↦ ρ a < ρ f) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]
        exact lt_irrefl _
      · exact not_lt.mpr (hmax x h)
    have e3 : ∀ e ∈ s, (insert a s).filter (fun f ↦ ρ f < ρ e) =
        s.filter (fun f ↦ ρ f < ρ e) := by
      intro e he
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx | hx, hlt'⟩
        · rw [hx] at hlt'
          exact absurd (hlt'.trans (hlt e he)) (lt_irrefl _)
        · exact ⟨hx, hlt'⟩
      · rintro ⟨hx, hlt'⟩
        exact ⟨Or.inr hx, hlt'⟩
    have e4 : ∀ e ∈ s, (insert a s).filter (fun f ↦ ρ e < ρ f) =
        insert a (s.filter (fun f ↦ ρ e < ρ f)) := by
      intro e he
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx | hx, hlt'⟩
        · exact Or.inl hx
        · exact Or.inr ⟨hx, hlt'⟩
      · rintro (hx | ⟨hx, hlt'⟩)
        · rw [hx]
          exact ⟨Or.inl rfl, hlt e he⟩
        · exact ⟨Or.inr hx, hlt'⟩
    have ha4 : ∀ e ∈ s, a ∉ s.filter (fun f ↦ ρ e < ρ f) := fun e _ h ↦
      ha (Finset.mem_filter.mp h).1
    have e5 : ∑ e ∈ s, (∏ f ∈ (insert a s).filter (fun f ↦ ρ f < ρ e), H f) * r e *
          ∏ f ∈ (insert a s).filter (fun f ↦ ρ e < ρ f), (H f + r f) =
        (H a + r a) * ∑ e ∈ s, (∏ f ∈ s.filter (fun f ↦ ρ f < ρ e), H f) * r e *
          ∏ f ∈ s.filter (fun f ↦ ρ e < ρ f), (H f + r f) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [e3 e he, e4 e he, Finset.prod_insert (ha4 e he)]
      ring
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, e1, e2,
      Finset.prod_empty, mul_one, ih, e5]
    ring

/-- **A product of sums by the first two members in a rank at the second summand.** Over a
finite index type with an injective rank `ρ`: the product of `H f + r f` is the product of
`H f`, plus the sum over `e` of `r e` times the product of `H f` over `f ≠ e`, plus the sum
over the pairs `ρ e < ρ e'` of `r e · r e'` times the product of `H f` over the `f ≠ e`
below `e'` times the product of `H f + r f` over the `f` above `e'`. -/
theorem prod_full_eq_telescope {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (ρ : ι → ℕ) (hρ : Function.Injective ρ) (H r : ι → R) :
    ∏ f, (H f + r f) =
      ∏ f, H f + ∑ e, r e * ∏ f ∈ Finset.univ.erase e, H f +
        ∑ e, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
          r e * r e' * (∏ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ρ f < ρ e'), H f) *
            ∏ f ∈ Finset.univ.filter (fun f ↦ ρ e' < ρ f), (H f + r f) := by
  rw [prod_add_telescope ρ hρ H r Finset.univ, add_assoc, add_right_inj,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hP1 : (∏ f ∈ Finset.univ.filter (fun f ↦ ρ f < ρ e), H f) * r e *
      ∏ f ∈ Finset.univ.filter (fun f ↦ ρ e < ρ f), H f =
      r e * ∏ f ∈ Finset.univ.erase e, H f := by
    have hU : Finset.univ.erase e = Finset.univ.filter (fun f ↦ ρ f < ρ e) ∪
        Finset.univ.filter (fun f ↦ ρ e < ρ f) := by
      ext f
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      rw [← hρ.ne_iff]
      omega
    have hD : Disjoint (Finset.univ.filter (fun f ↦ ρ f < ρ e))
        (Finset.univ.filter (fun f ↦ ρ e < ρ f)) :=
      Finset.disjoint_filter.mpr fun f _ h1 ↦ by omega
    rw [hU, Finset.prod_union hD]
    ring
  have hT : ∀ e' ∈ Finset.univ.filter (fun f ↦ ρ e < ρ f),
      (∏ f ∈ Finset.univ.filter (fun f ↦ ρ f < ρ e), H f) * r e *
        ((∏ f ∈ (Finset.univ.filter (fun f ↦ ρ e < ρ f)).filter (fun f ↦ ρ f < ρ e'), H f) *
          r e' *
          ∏ f ∈ (Finset.univ.filter (fun f ↦ ρ e < ρ f)).filter (fun f ↦ ρ e' < ρ f),
            (H f + r f)) =
      r e * r e' * (∏ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ρ f < ρ e'), H f) *
        ∏ f ∈ Finset.univ.filter (fun f ↦ ρ e' < ρ f), (H f + r f) := by
    intro e' he'
    have hlt : ρ e < ρ e' := (Finset.mem_filter.mp he').2
    have hA : Finset.univ.filter (fun f ↦ f ≠ e ∧ ρ f < ρ e') =
        Finset.univ.filter (fun f ↦ ρ f < ρ e) ∪
          (Finset.univ.filter (fun f ↦ ρ e < ρ f)).filter (fun f ↦ ρ f < ρ e') := by
      ext f
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hρ.ne_iff]
      omega
    have hDA : Disjoint (Finset.univ.filter (fun f ↦ ρ f < ρ e))
        ((Finset.univ.filter (fun f ↦ ρ e < ρ f)).filter (fun f ↦ ρ f < ρ e')) := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      omega
    have hB : (Finset.univ.filter (fun f ↦ ρ e < ρ f)).filter (fun f ↦ ρ e' < ρ f) =
        Finset.univ.filter (fun f ↦ ρ e' < ρ f) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hA, Finset.prod_union hDA, hB]
    ring
  rw [prod_add_telescope ρ hρ H r (Finset.univ.filter fun f ↦ ρ e < ρ f), mul_add,
    Finset.mul_sum, hP1, Finset.sum_congr rfl hT]

end Telescope

/-! ## Section 4. The three integrands and their continuity -/

section Integrands

/-- The integrand of the layer with the spin one at the link `e`: the square of the factor of
`e` less one, times the parts of the spins zero and one half on the other links. -/
def leadF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) (τ : Site3D M → SU2Group) : ℝ :=
  (linkF V τ e ^ 2 - 1) * ∏ f ∈ Finset.univ.erase e, (1 + 2 * t * linkF V τ f)

/-- The integrand with one link at a spin from three halves: the part of the weight of `e`
with the spins one to three less its part of the spin one, times the parts of the spins zero
and one half on the other links. -/
def oneF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) (τ : Site3D M → SU2Group) : ℝ :=
  (rJ β (linkF V τ e) - cJ β 2 * (linkF V τ e ^ 2 - 1)) *
    ∏ f ∈ Finset.univ.erase e, (1 + 2 * spinLevel 1 β * linkF V τ f)

/-- The integrand of a pair of links `ρ e < ρ e'`: the parts with the spins one to three at
`e` and at `e'`, the parts of the spins zero and one half on the links other than `e` below
`e'`, and the weight cut at the spin three on the links above `e'`. -/
def pairF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (ρ : Link3D M → ℕ) (β : ℝ) (e e' : Link3D M)
    (V : Link3D M → SU2Group) (τ : Site3D M → SU2Group) : ℝ :=
  rJ β (linkF V τ e) * rJ β (linkF V τ e') *
    (∏ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ρ f < ρ e'),
      (1 + 2 * spinLevel 1 β * linkF V τ f)) *
    ∏ f ∈ Finset.univ.filter (fun f ↦ ρ e' < ρ f),
      (1 + 2 * spinLevel 1 β * linkF V τ f + rJ β (linkF V τ f))

/-- The layer with one link at a spin from three halves and the other links at the spins zero
and one half. -/
def oneJ {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) : ℝ :=
  ∫ τ, oneF β e V τ ∂(siteHaar3D SU2Group M)

/-- The term of the pair of links `e`, `e'`: the two first links in the rank at a spin from
one. -/
def pairJ {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (ρ : Link3D M → ℕ) (β : ℝ) (e e' : Link3D M)
    (V : Link3D M → SU2Group) : ℝ :=
  ∫ τ, pairF ρ β e e' V τ ∂(siteHaar3D SU2Group M)

theorem oneJ_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    oneJ β e V = ∫ τ, (rJ β (linkF V τ e) - cJ β 2 * (linkF V τ e ^ 2 - 1)) *
      ∏ f ∈ Finset.univ.erase e, (1 + 2 * spinLevel 1 β * linkF V τ f)
        ∂(siteHaar3D SU2Group M) :=
  rfl

theorem pairJ_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (ρ : Link3D M → ℕ) (β : ℝ)
    (e e' : Link3D M) (V : Link3D M → SU2Group) :
    pairJ ρ β e e' V = ∫ τ, rJ β (linkF V τ e) * rJ β (linkF V τ e') *
      (∏ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ρ f < ρ e'),
        (1 + 2 * spinLevel 1 β * linkF V τ f)) *
      ∏ f ∈ Finset.univ.filter (fun f ↦ ρ e' < ρ f),
        (1 + 2 * spinLevel 1 β * linkF V τ f + rJ β (linkF V τ f))
          ∂(siteHaar3D SU2Group M) :=
  rfl

/-- The layer with the spin one at one link is the integral of its integrand. -/
theorem oneLayer_eq_integral_leadF {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ)
    (e : Link3D M) (V : Link3D M → SU2Group) :
    oneLayer t e (Finset.univ.erase e) V = ∫ τ, leadF t e V τ ∂(siteHaar3D SU2Group M) :=
  rfl

theorem continuous_halfOn_site {M : Fin 3 → ℕ} (t : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) :
    Continuous fun τ : Site3D M → SU2Group ↦ ∏ f ∈ A, (1 + 2 * t * linkF V τ f) :=
  continuous_finsetProd A fun f _ ↦
    continuous_const.add (continuous_const.mul (continuous_linkF_site V f))

theorem continuous_cutOn_site {M : Fin 3 → ℕ} (β : ℝ) (V : Link3D M → SU2Group)
    (A : Finset (Link3D M)) :
    Continuous fun τ : Site3D M → SU2Group ↦
      ∏ f ∈ A, (1 + 2 * spinLevel 1 β * linkF V τ f + rJ β (linkF V τ f)) :=
  continuous_finsetProd A fun f _ ↦
    (continuous_const.add (continuous_const.mul (continuous_linkF_site V f))).add
      ((continuous_rJ β).comp (continuous_linkF_site V f))

theorem continuous_halfOn_joint {M : Fin 3 → ℕ} (t : ℝ) (A : Finset (Link3D M)) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      ∏ f ∈ A, (1 + 2 * t * linkF q.1 q.2 f) :=
  continuous_finsetProd A fun f _ ↦
    continuous_const.add (continuous_const.mul (continuous_linkF_joint f))

theorem continuous_cutOn_joint {M : Fin 3 → ℕ} (β : ℝ) (A : Finset (Link3D M)) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      ∏ f ∈ A, (1 + 2 * spinLevel 1 β * linkF q.1 q.2 f + rJ β (linkF q.1 q.2 f)) :=
  continuous_finsetProd A fun f _ ↦
    (continuous_const.add (continuous_const.mul (continuous_linkF_joint f))).add
      ((continuous_rJ β).comp (continuous_linkF_joint f))

theorem continuous_leadF_joint {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (e : Link3D M) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      leadF t e q.1 q.2 := by
  unfold leadF
  exact (((continuous_linkF_joint e).pow 2).sub continuous_const).mul
    (continuous_halfOn_joint t _)

theorem continuous_oneF_joint {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (e : Link3D M) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      oneF β e q.1 q.2 := by
  unfold oneF
  exact (((continuous_rJ β).comp (continuous_linkF_joint e)).sub
    (continuous_const.mul (((continuous_linkF_joint e).pow 2).sub continuous_const))).mul
    (continuous_halfOn_joint (spinLevel 1 β) _)

theorem continuous_pairF_joint {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (ρ : Link3D M → ℕ)
    (β : ℝ) (e e' : Link3D M) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      pairF ρ β e e' q.1 q.2 := by
  unfold pairF
  exact ((((continuous_rJ β).comp (continuous_linkF_joint e)).mul
    ((continuous_rJ β).comp (continuous_linkF_joint e'))).mul
    (continuous_halfOn_joint (spinLevel 1 β) _)).mul (continuous_cutOn_joint β _)

theorem continuous_leadF_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦ leadF t e V τ := by
  unfold leadF
  exact (((continuous_linkF_site V e).pow 2).sub continuous_const).mul
    (continuous_halfOn_site t V _)

theorem continuous_oneF_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦ oneF β e V τ := by
  unfold oneF
  exact (((continuous_rJ β).comp (continuous_linkF_site V e)).sub
    (continuous_const.mul (((continuous_linkF_site V e).pow 2).sub continuous_const))).mul
    (continuous_halfOn_site (spinLevel 1 β) V _)

theorem continuous_pairF_site {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (ρ : Link3D M → ℕ)
    (β : ℝ) (e e' : Link3D M) (V : Link3D M → SU2Group) :
    Continuous fun τ : Site3D M → SU2Group ↦ pairF ρ β e e' V τ := by
  unfold pairF
  exact ((((continuous_rJ β).comp (continuous_linkF_site V e)).mul
    ((continuous_rJ β).comp (continuous_linkF_site V e'))).mul
    (continuous_halfOn_site (spinLevel 1 β) V _)).mul (continuous_cutOn_site β V _)

end Integrands

/-! ## Section 5. The split of the layer cut at the spin three -/

section Split

/-- The integral of three finite sums, the third over the pairs of a family of sets. -/
theorem integral_three_sums {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    (S : ι → Finset ι) {a b : ι → α → ℝ} {c : ι → ι → α → ℝ}
    (ha : ∀ e, Integrable (a e) μ) (hb : ∀ e, Integrable (b e) μ)
    (hc : ∀ e e', Integrable (c e e') μ) :
    ∫ x, (∑ e, a e x + ∑ e, b e x + ∑ e, ∑ e' ∈ S e, c e e' x) ∂μ =
      ∑ e, ∫ x, a e x ∂μ + ∑ e, ∫ x, b e x ∂μ + ∑ e, ∑ e' ∈ S e, ∫ x, c e e' x ∂μ := by
  have hA : Integrable (fun x ↦ ∑ e, a e x) μ := integrable_finsetSum _ fun e _ ↦ ha e
  have hB : Integrable (fun x ↦ ∑ e, b e x) μ := integrable_finsetSum _ fun e _ ↦ hb e
  have hCe : ∀ e, Integrable (fun x ↦ ∑ e' ∈ S e, c e e' x) μ := fun e ↦
    integrable_finsetSum _ fun e' _ ↦ hc e e'
  have hC : Integrable (fun x ↦ ∑ e, ∑ e' ∈ S e, c e e' x) μ :=
    integrable_finsetSum _ fun e _ ↦ hCe e
  have hAB : Integrable (fun x ↦ ∑ e, a e x + ∑ e, b e x) μ := hA.add hB
  have e3 : ∑ e, ∫ x, ∑ e' ∈ S e, c e e' x ∂μ = ∑ e, ∑ e' ∈ S e, ∫ x, c e e' x ∂μ :=
    Finset.sum_congr rfl fun e _ ↦ integral_finsetSum _ fun e' _ ↦ hc e e'
  rw [integral_add hAB hC, integral_add hA hB, integral_finsetSum _ fun e _ ↦ ha e,
    integral_finsetSum _ fun e _ ↦ hb e, integral_finsetSum _ fun e _ ↦ hCe e, e3]

/-- Three sums times a number. -/
theorem three_sums_mul {ι : Type*} [Fintype ι] (S : ι → Finset ι) (k : ℝ) (L O : ι → ℝ)
    (P : ι → ι → ℝ) (w : ℝ) :
    (k * ∑ e, L e + ∑ e, O e + ∑ e, ∑ e' ∈ S e, P e e') * w =
      ∑ e, k * (L e * w) + ∑ e, O e * w + ∑ e, ∑ e' ∈ S e, P e e' * w := by
  have e1 : k * (∑ e, L e) * w = ∑ e, k * (L e * w) := by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  have e2 : (∑ e, O e) * w = ∑ e, O e * w := Finset.sum_mul _ _ _
  have e3 : (∑ e, ∑ e' ∈ S e, P e e') * w = ∑ e, ∑ e' ∈ S e, P e e' * w := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_mul _ _ _
  rw [add_mul, add_mul, e1, e2, e3]

/-- **The split under the integral.** The product over the links of the weight cut at the spin
three, less the product of its parts of the spins zero and one half, is the sum of the three
families of integrands. -/
theorem cutProd_sub_halfProd_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (ρ : Link3D M → ℕ)
    (hρ : Function.Injective ρ) (β : ℝ) (V : Link3D M → SU2Group)
    (τ : Site3D M → SU2Group) :
    ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e + rJ β (linkF V τ e)) -
        ∏ e : Link3D M, (1 + 2 * spinLevel 1 β * linkF V τ e) =
      ∑ e : Link3D M, cJ β 2 * leadF (spinLevel 1 β) e V τ + ∑ e : Link3D M, oneF β e V τ +
        ∑ e : Link3D M, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
          pairF ρ β e e' V τ := by
  have h := prod_full_eq_telescope ρ hρ
    (fun f : Link3D M ↦ 1 + 2 * spinLevel 1 β * linkF V τ f)
    (fun f : Link3D M ↦ rJ β (linkF V τ f))
  have e4 : ∀ e : Link3D M, cJ β 2 * leadF (spinLevel 1 β) e V τ + oneF β e V τ =
      rJ β (linkF V τ e) *
        ∏ f ∈ Finset.univ.erase e, (1 + 2 * spinLevel 1 β * linkF V τ f) := fun e ↦ by
    unfold leadF oneF
    ring
  unfold pairF
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun e _ ↦ e4 e, h]
  ring

/-- **The split of the layer cut at the spin three.** On every slice, for an injective rank
`ρ` of the links: `hiLayerJ β V` is `cJ β 2` times the sum over the links `e` of the layer with
the spin one at `e`, plus the sum over `e` of the layer with `e` at a spin from three halves,
plus the sum over the pairs `ρ e < ρ e'` of the term of the pair. -/
theorem hiLayerJ_eq_leading_add_one_add_pairs {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (ρ : Link3D M → ℕ) (hρ : Function.Injective ρ) (β : ℝ) (V : Link3D M → SU2Group) :
    hiLayerJ β V =
      cJ β 2 * ∑ e : Link3D M, oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V +
        ∑ e : Link3D M, oneJ β e V +
        ∑ e : Link3D M, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
          pairJ ρ β e e' V := by
  have h1 : hiLayerJ β V =
      ∫ τ, (∑ e : Link3D M, cJ β 2 * leadF (spinLevel 1 β) e V τ +
        ∑ e : Link3D M, oneF β e V τ +
        ∑ e : Link3D M, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
          pairF ρ β e e' V τ) ∂(siteHaar3D SU2Group M) := by
    unfold hiLayerJ
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun τ ↦ cutProd_sub_halfProd_eq ρ hρ β V τ)
  have ha : ∀ e : Link3D M, Integrable
      (fun τ : Site3D M → SU2Group ↦ cJ β 2 * leadF (spinLevel 1 β) e V τ)
      (siteHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_site
      (continuous_const.mul (continuous_leadF_site (spinLevel 1 β) e V))
  have hb : ∀ e : Link3D M, Integrable (fun τ : Site3D M → SU2Group ↦ oneF β e V τ)
      (siteHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_site (continuous_oneF_site β e V)
  have hc : ∀ e e' : Link3D M, Integrable
      (fun τ : Site3D M → SU2Group ↦ pairF ρ β e e' V τ) (siteHaar3D SU2Group M) :=
    fun e e' ↦ integrable_of_continuous_site (continuous_pairF_site ρ β e e' V)
  have e1 : ∀ e : Link3D M,
      ∫ τ, cJ β 2 * leadF (spinLevel 1 β) e V τ ∂(siteHaar3D SU2Group M) =
        cJ β 2 * oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V := fun e ↦ by
    rw [oneLayer_eq_integral_leadF]
    exact integral_const_mul _ _
  rw [h1, integral_three_sums (fun e ↦ Finset.univ.filter (fun e' ↦ ρ e < ρ e')) ha hb hc,
    Finset.sum_congr rfl fun e _ ↦ e1 e, ← Finset.mul_sum]
  rfl

end Split

/-! ## Section 6. The three families against the weight of the slice -/

section Slice

theorem continuous_oneLayer_slice {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (t : ℝ)
    (e : Link3D M) :
    Continuous fun V : Link3D M → SU2Group ↦ oneLayer t e (Finset.univ.erase e) V := by
  change Continuous fun V : Link3D M → SU2Group ↦
    ∫ τ, leadF t e V τ ∂(siteHaar3D SU2Group M)
  exact continuous_integral_compact (siteHaar3D SU2Group M) (fun V τ ↦ leadF t e V τ)
    (continuous_leadF_joint t e)

theorem continuous_oneJ {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (e : Link3D M) :
    Continuous fun V : Link3D M → SU2Group ↦ oneJ β e V := by
  change Continuous fun V : Link3D M → SU2Group ↦
    ∫ τ, oneF β e V τ ∂(siteHaar3D SU2Group M)
  exact continuous_integral_compact (siteHaar3D SU2Group M) (fun V τ ↦ oneF β e V τ)
    (continuous_oneF_joint β e)

theorem continuous_pairJ {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (ρ : Link3D M → ℕ) (β : ℝ)
    (e e' : Link3D M) :
    Continuous fun V : Link3D M → SU2Group ↦ pairJ ρ β e e' V := by
  change Continuous fun V : Link3D M → SU2Group ↦
    ∫ τ, pairF ρ β e e' V τ ∂(siteHaar3D SU2Group M)
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ pairF ρ β e e' V τ) (continuous_pairF_joint ρ β e e')

/-- **The split against the weight of the slice.** The integral of `hiLayerJ β V` against the
weight of the slice is `cJ β 2` times the sum of the integrals of the layers with the spin one
at one link, plus the sum of the integrals of the layers with one link at a spin from three
halves, plus the sum over the pairs `ρ e < ρ e'` of the integrals of the terms of the
pairs. -/
theorem integral_hiLayerJ_split {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (ρ : Link3D M → ℕ)
    (hρ : Function.Injective ρ) (β : ℝ) :
    ∫ V, hiLayerJ β V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) =
      cJ β 2 * ∑ e : Link3D M,
          ∫ V, oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        ∑ e : Link3D M,
          ∫ V, oneJ β e V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        ∑ e : Link3D M, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
          ∫ V, pairJ ρ β e e' V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q : Plane4, Continuous (wilsonP χ β q) := fun _ ↦ continuous_weight β
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hpt : ∀ V : Link3D M → SU2Group,
      hiLayerJ β V * spatW SU2Group (wilsonP χ β) V =
        ∑ e : Link3D M, cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
            spatW SU2Group (wilsonP χ β) V) +
          ∑ e : Link3D M, oneJ β e V * spatW SU2Group (wilsonP χ β) V +
          ∑ e : Link3D M, ∑ e' ∈ Finset.univ.filter (fun e' ↦ ρ e < ρ e'),
            pairJ ρ β e e' V * spatW SU2Group (wilsonP χ β) V := fun V ↦ by
    rw [hiLayerJ_eq_leading_add_one_add_pairs ρ hρ β V]
    exact three_sums_mul (fun e ↦ Finset.univ.filter (fun e' ↦ ρ e < ρ e')) _ _ _ _ _
  have ha : ∀ e : Link3D M, Integrable (fun V : Link3D M → SU2Group ↦
      cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
        spatW SU2Group (wilsonP χ β) V)) (sliceHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_slice
      (continuous_const.mul ((continuous_oneLayer_slice (spinLevel 1 β) e).mul hS))
  have hb : ∀ e : Link3D M, Integrable (fun V : Link3D M → SU2Group ↦
      oneJ β e V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) := fun e ↦
    integrable_of_continuous_slice ((continuous_oneJ β e).mul hS)
  have hc : ∀ e e' : Link3D M, Integrable (fun V : Link3D M → SU2Group ↦
      pairJ ρ β e e' V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    fun e e' ↦ integrable_of_continuous_slice ((continuous_pairJ ρ β e e').mul hS)
  have e1 : ∀ e : Link3D M,
      ∫ V, cJ β 2 * (oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
          spatW SU2Group (wilsonP χ β) V) ∂(sliceHaar3D SU2Group M) =
        cJ β 2 * ∫ V, oneLayer (spinLevel 1 β) e (Finset.univ.erase e) V *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := fun e ↦
    integral_const_mul _ _
  refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_three_sums (fun e ↦ Finset.univ.filter (fun e' ↦ ρ e < ρ e')) ha hb hc,
    Finset.sum_congr rfl fun e _ ↦ e1 e, ← Finset.mul_sum]

end Slice

end

end Aperanton.TelescopedSplitOfTheCutLayer4D
