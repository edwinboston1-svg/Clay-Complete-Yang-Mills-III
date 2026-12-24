/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FirstRungOfSU2FromTheSpinsAboveOneAloneByTheTwoStrandsOfTheSpinOneInItsSea4D

/-!
# The spins above one of SU(2) from the densities of the spins at a link of the two seas, and
the first rung

Namespace `Aperanton.SpinsAboveOneFromTheDensitiesOfTheTwoSeas4D`.

The first rung of SU(2) from the start `1 / 10` stands on one hypothesis: on the window
`0.32956 ≤ β ≤ 0.32957`, the integral against the weight of the slice of side four of the
weight cut at the spin three less the weight cut at the spin one is at most `53 / 10000` times
the total of the weight (`su2_first_rung_from_tenth_of_spins_above_one`). Here that hypothesis
is reduced to eight numbers: the densities of the spins three halves, two, five halves and three
at one link of the full sea, and at one link of the sea cut at the spin one, each against the
mean of its own sea.

* `linkPP_update_sum`: the integral of a family is additive in the member at a link over a
  finite sum. `sum_Icc_three_six`: a sum over the spins from three halves to three, as four
  terms. `sum_links_le`: a sum over the 192 links of the slice of side four.
* `wmean_source_eq`: the mean with the spins from three halves at a link of a sea is the sum
  over the four spins of the coefficient times the mean with the spin at the link.
* `wmean_le_of_pointwise`: a bound of the family with a member at a link by a number times the
  family of the sea, at every field, gives the bound of the means.
* `source_le_of_densities`: the mean with the spins from three halves at a link of a sea from
  the four densities, with the ceilings of the coefficients on the window.
* `two_mul_famMean_sub_le`: THE HALF SUM. Twice the mean of the full sea less the mean of the
  sea cut at the spin one is at most the sum over the links of the means with the spins from
  three halves at the link in the full sea, plus the same sum in the sea cut at the spin one.
* `spins_above_one_le_of_densities`: THE STATEMENT. With `Δ_F` and `Δ_K` ceilings of
  `192 (c₃ D₃ + c₄ D₄ + c₅ D₅ + c₆ D₆)` at the densities of the full sea and of the sea cut at
  the spin one: if `Δ_F < 2` and `13486 / 10000 · (Δ_F + Δ_K) ≤ 53 / 10000 · (2 − Δ_F)`, then
  the integral of the weight cut at the spin three less the weight cut at the spin one is at
  most `53 / 10000` times the total of the weight.
* `su2_first_rung_from_tenth_of_densities`: the first rung of SU(2) from the eight densities.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: the ceilings of the coefficients on the window
are `c₃ ≤ 0.0057781`, `c₄ ≤ 0.00047441`, `c₅ ≤ 0.000031186`, `c₆ ≤ 0.0000017097`. The
condition asks `Δ_F + Δ_K ≤ 0.00784` at `Δ_F = 0.0041`. With the density of the spin three
halves `0.002069748` in the full sea and `0.001266862` in the sea cut at the spin one (the
numbers `fD3t`, `cD3t` of the potentials with the branch on the side four) and
`D₄ = 0.01`, `D₅ = 0.1`, `D₆ = 1` in both seas: `Δ_F = 0.0041341`, `Δ_K = 0.0032434`,
`13486 / 10000 · (Δ_F + Δ_K) = 0.009949` against `53 / 10000 · (2 − Δ_F) = 0.010578`. With
one sum alone (the full sea, `Δ_F < 1` and `13486 / 10000 · Δ_F ≤ 53 / 10000 · (1 − Δ_F)`) the
condition is `Δ_F ≤ 0.0039146`, which `Δ_F = 0.0041341` does not meet.

THE CONTROLS: the mean of the full sea enters its own bound: it is the mean of the sea cut at
the spin one plus the integral that is bounded, and the bound closes because `Δ_F < 2`; with
the densities of the spin three halves `0.002759664` and `0.001689148` (the starts with two
lines) and the same other six densities, `13486 / 10000 · (Δ_F + Δ_K) = 0.011613` is above
`53 / 10000 · (2 − Δ_F) = 0.010574`: the condition fails.

THE FIELD IT WORKS TOWARDS: the first premise `ColdSchedule F M b e` of the end theorem (root
1594) at the first point of the orbit of `1 / 10` for SU(2): the statements still asked are the
eight densities.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.SpinsAboveOneFromTheDensitiesOfTheTwoSeas4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (wmean_one_right)
open Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D (card_link_four)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.FirstRungFromTheCutPartAtOneLink4D
open Aperanton.FirstRungFromTheSpinOneSea4D
open Aperanton.MeanAgainstACeilingWithSplitMembers4D
open Aperanton.NumbersOfThePhasesFromTables4D (linkPP_update_add linkPP_update_smul)
open Aperanton.FirstRungFromTheSpinsAboveOne4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The sources of the spins from three halves, by the spins -/

/-- The integral of a family is additive in the member at a link, over a finite sum. -/
theorem linkPP_update_sum (P : Link3D M4 → ℝ[X]) (l : Link3D M4) (s : Finset ℕ)
    (f : ℕ → ℝ[X]) (V : Link3D M4 → SU2Group) :
    linkPP (Function.update P l (∑ m ∈ s, f m)) V =
      ∑ m ∈ s, linkPP (Function.update P l (f m)) V := by
  induction s using Finset.induction_on with
  | empty =>
    have h := linkPP_update_smul P l 0 (1 : ℝ[X]) V
    rw [C_0, zero_mul, zero_mul] at h
    rw [Finset.sum_empty, Finset.sum_empty]
    exact h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, linkPP_update_add, ih]

/-- A sum over the spins from three halves to three, as four terms. -/
theorem sum_Icc_three_six (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc (3 : ℕ) 6, f m = f 3 + (f 4 + (f 5 + f 6)) := by
  have h : Finset.Icc (3 : ℕ) 6 = {3, 4, 5, 6} := by decide
  rw [h, Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton]

set_option maxRecDepth 8000 in
/-- A sum over the 192 links of the slice of side four of terms with one ceiling. -/
theorem sum_links_le {f : Link3D M4 → ℝ} {c : ℝ} (h : ∀ e, f e ≤ c) :
    ∑ e : Link3D M4, f e ≤ 192 * c := by
  have h1 := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (Link3D M4))) ↦ h e
  rw [Finset.sum_const, Finset.card_univ, card_link_four, nsmul_eq_mul] at h1
  push_cast at h1
  exact h1

/-- **The sources of the spins from three halves at a link of a sea, by the spins.** -/
theorem wmean_source_eq {β : ℝ} (Q : ℝ[X]) (e : Link3D M4) :
    wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (r3P β)) V) =
      ∑ m ∈ Finset.Icc (3 : ℕ) 6, cJ β m * wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP m)) V) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hΦ : Continuous fun _ : Link3D M4 → SU2Group ↦ (1 : ℝ) := continuous_const
  have e1 : (fun V : Link3D M4 → SU2Group ↦
        linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (r3P β)) V) = fun V ↦
      ∑ m ∈ Finset.Icc (3 : ℕ) 6,
        cJ β m * linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP m)) V := by
    funext V
    unfold r3P
    rw [linkPP_update_sum]
    exact Finset.sum_congr rfl fun m _ ↦ linkPP_update_smul _ e (cJ β m) (sP m) V
  have hws : wmean (wilsonP χ β) (fun _ ↦ 1) (fun V : Link3D M4 → SU2Group ↦
        ∑ m ∈ Finset.Icc (3 : ℕ) 6,
          cJ β m * linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP m)) V) =
      ∑ m ∈ Finset.Icc (3 : ℕ) 6, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ cJ β m * linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP m)) V) :=
    wmean_sum hw hΦ (Finset.Icc (3 : ℕ) 6)
      (fun m V ↦ cJ β m * linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP m)) V)
      (fun m ↦ continuous_const.mul (continuous_linkPP _))
  rw [e1, hws]
  exact Finset.sum_congr rfl fun m _ ↦ wmean_const_mul (wilsonP χ β) (fun _ ↦ 1)
    (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP m)) V) (cJ β m)

/-- A bound of the family with a member at a link by a number times the family of the sea, at
every field, gives the bound of the means. -/
theorem wmean_le_of_pointwise {β : ℝ} (Q S : ℝ[X]) (e : Link3D M4) {D : ℝ}
    (h : ∀ V : Link3D M4 → SU2Group, linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (S)) V ≤
      D * linkPP (fun _ : Link3D M4 ↦ Q) V) :
    wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (S)) V) ≤
      D * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ Q) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hΦ : Continuous fun _ : Link3D M4 → SU2Group ↦ (1 : ℝ) := continuous_const
  have hm : wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V : Link3D M4 → SU2Group ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (S)) V) ≤
      wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V : Link3D M4 → SU2Group ↦ D * linkPP (fun _ : Link3D M4 ↦ Q) V) :=
    wmean_mono hw hw0 hΦ (fun _ ↦ zero_le_one) (continuous_linkPP _)
      (continuous_const.mul (continuous_linkPP _)) h
  have e1 : wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V : Link3D M4 → SU2Group ↦ D * linkPP (fun _ : Link3D M4 ↦ Q) V) =
      D * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ Q) :=
    wmean_const_mul (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ linkPP (fun _ : Link3D M4 ↦ Q) V) D
  rw [e1] at hm
  exact hm

/-! ## Section 2. The source at a link of a sea from the four densities -/

/-- A coefficient with a ceiling times a mean with a density. -/
theorem coef_density_le {c C w D Z : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hw : w ≤ D * Z) : c * w ≤ C * D * Z := by
  have h1 := mul_le_mul_of_nonneg_left hw hc
  have h2 := mul_le_mul_of_nonneg_right hcC (mul_nonneg hD hZ)
  linarith

/-- **The mean with the spins from three halves at a link of a sea, from the four densities.** -/
theorem source_le_of_densities {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (Q : ℝ[X]) {Z D₃ D₄ D₅ D₆ : ℝ} (hZ : 0 ≤ Z) (hD3 : 0 ≤ D₃) (hD4 : 0 ≤ D₄) (hD5 : 0 ≤ D₅)
    (hD6 : 0 ≤ D₆) (e : Link3D M4)
    (h3 : wmean (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP 3)) V) ≤ D₃ * Z)
    (h4 : wmean (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP 4)) V) ≤ D₄ * Z)
    (h5 : wmean (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP 5)) V) ≤ D₅ * Z)
    (h6 : wmean (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (sP 6)) V) ≤ D₆ * Z) :
    wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ Q) e (r3P β)) V) ≤
      (57781 / 10000000 * D₃ + 47441 / 100000000 * D₄ + 31186 / 1000000000 * D₅ +
      17097 / 10000000000 * D₆) * Z := by
  have hβ : 0 ≤ β := by linarith
  have hc3 : cJ β 3 ≤ 57781 / 10000000 := by
    have h := cJ_three_window_le hβ1 hβ2
    have e : (57781 : ℝ) / 10 ^ 7 = 57781 / 10000000 := by norm_num
    rw [e] at h
    exact h
  have hc4 : cJ β 4 ≤ 47441 / 100000000 := by
    have h := cJ_four_window_le hβ1 hβ2
    have e : (47441 : ℝ) / 10 ^ 8 = 47441 / 100000000 := by norm_num
    rw [e] at h
    exact h
  have hc5 : cJ β 5 ≤ 31186 / 1000000000 := by
    have h := cJ_five_window_le hβ1 hβ2
    have e : (31186 : ℝ) / 10 ^ 9 = 31186 / 1000000000 := by norm_num
    rw [e] at h
    exact h
  have hc6 : cJ β 6 ≤ 17097 / 10000000000 := by
    have h := cJ_six_window_le hβ1 hβ2
    have e : (17097 : ℝ) / 10 ^ 10 = 17097 / 10000000000 := by norm_num
    rw [e] at h
    exact h
  rw [wmean_source_eq Q e, sum_Icc_three_six]
  have a3 := coef_density_le (cJ_nonneg 3 hβ) hc3 hD3 hZ h3
  have a4 := coef_density_le (cJ_nonneg 4 hβ) hc4 hD4 hZ h4
  have a5 := coef_density_le (cJ_nonneg 5 hβ) hc5 hD5 hZ h5
  have a6 := coef_density_le (cJ_nonneg 6 hβ) hc6 hD6 hZ h6
  linarith

/-! ## Section 3. The half sum -/

set_option maxRecDepth 8000 in
/-- **THE HALF SUM.** Twice the mean of the full sea less the mean of the sea cut at the spin
one is at most the sum over the links of the means with the spins from three halves at the link
in the full sea, plus the same sum in the sea cut at the spin one. -/
theorem two_mul_famMean_sub_le {β : ℝ} (hβ : 0 ≤ β) :
    2 * (famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β) -
        famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β)) ≤
      ∑ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V) +
        ∑ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hΦ : Continuous fun _ : Link3D M4 → SU2Group ↦ (1 : ℝ) := continuous_const
  have hfam : (fun _ : Link3D M4 ↦ wP β) = fun _ : Link3D M4 ↦ h2P β + r3P β :=
    funext fun _ ↦ wP_eq β
  have hpt : ∀ V : Link3D M4 → SU2Group,
      2 * linkPP (fun _ : Link3D M4 ↦ wP β) V ≤
        2 * linkPP (fun _ : Link3D M4 ↦ h2P β) V +
          (∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V +
            ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V) := by
    intro V
    have h2 := two_mul_linkPP_sub_le (snn_h2P hβ) (snn_r3P hβ) V
    rw [← hfam] at h2
    linarith
  have hcA : ∀ e : Link3D M4, Continuous fun V : Link3D M4 → SU2Group ↦
      linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V := fun _ ↦ continuous_linkPP _
  have hcB : ∀ e : Link3D M4, Continuous fun V : Link3D M4 → SU2Group ↦
      linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V :=
    fun _ ↦ continuous_linkPP _
  have hcSA : Continuous fun V : Link3D M4 → SU2Group ↦
      ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V :=
    continuous_finsetSum _ fun e _ ↦ hcA e
  have hcSB : Continuous fun V : Link3D M4 → SU2Group ↦
      ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V :=
    continuous_finsetSum _ fun e _ ↦ hcB e
  have hc0 : Continuous fun V : Link3D M4 → SU2Group ↦
      2 * linkPP (fun _ : Link3D M4 ↦ wP β) V := continuous_const.mul (continuous_linkPP _)
  have hc1 : Continuous fun V : Link3D M4 → SU2Group ↦
      2 * linkPP (fun _ : Link3D M4 ↦ h2P β) V := continuous_const.mul (continuous_linkPP _)
  have hm : wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V : Link3D M4 → SU2Group ↦ 2 * linkPP (fun _ : Link3D M4 ↦ wP β) V) ≤
      wmean (wilsonP χ β) (fun _ ↦ 1) (fun V : Link3D M4 → SU2Group ↦
        2 * linkPP (fun _ : Link3D M4 ↦ h2P β) V +
          (∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V +
            ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V)) :=
    wmean_mono hw hw0 hΦ (fun _ ↦ zero_le_one) hc0 (hc1.add (hcSA.add hcSB)) hpt
  have e0 : wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V : Link3D M4 → SU2Group ↦ 2 * linkPP (fun _ : Link3D M4 ↦ wP β) V) =
      2 * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β) :=
    wmean_const_mul (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ linkPP (fun _ : Link3D M4 ↦ wP β) V) 2
  have a1 : wmean (wilsonP χ β) (fun _ ↦ 1) (fun V : Link3D M4 → SU2Group ↦
        2 * linkPP (fun _ : Link3D M4 ↦ h2P β) V +
          (∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V +
            ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V)) =
      wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V : Link3D M4 → SU2Group ↦ 2 * linkPP (fun _ : Link3D M4 ↦ h2P β) V) +
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V : Link3D M4 → SU2Group ↦
          ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V +
            ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V) :=
    wmean_add hw hΦ hc1 (hcSA.add hcSB)
  have a2 : wmean (wilsonP χ β) (fun _ ↦ 1) (fun V : Link3D M4 → SU2Group ↦
        ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V +
          ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V) =
      wmean (wilsonP χ β) (fun _ ↦ 1) (fun V : Link3D M4 → SU2Group ↦
          ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V) +
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V : Link3D M4 → SU2Group ↦
          ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V) :=
    wmean_add hw hΦ hcSA hcSB
  have a3 : wmean (wilsonP χ β) (fun _ ↦ 1) (fun V : Link3D M4 → SU2Group ↦
        ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V) =
      ∑ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V) :=
    wmean_sum hw hΦ (Finset.univ : Finset (Link3D M4))
      (fun e V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V) hcA
  have a4 : wmean (wilsonP χ β) (fun _ ↦ 1) (fun V : Link3D M4 → SU2Group ↦
        ∑ e : Link3D M4, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V) =
      ∑ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V) :=
    wmean_sum hw hΦ (Finset.univ : Finset (Link3D M4))
      (fun e V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V) hcB
  have a5 : wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V : Link3D M4 → SU2Group ↦ 2 * linkPP (fun _ : Link3D M4 ↦ h2P β) V) =
      2 * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) :=
    wmean_const_mul (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ linkPP (fun _ : Link3D M4 ↦ h2P β) V) 2
  rw [e0, a1, a2, a3, a4, a5] at hm
  linarith

/-! ## Section 4. The spins above one from the densities of the two seas -/

set_option maxRecDepth 8000 in
/-- **THE STATEMENT. The spins above one from the densities of the spins at a link of the full
sea and of the sea cut at the spin one.** -/
theorem spins_above_one_le_of_densities {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {F₃ F₄ F₅ F₆ K₃ K₄ K₅ K₆ ΔF ΔK : ℝ} (hF3 : 0 ≤ F₃)
    (hF4 : 0 ≤ F₄) (hF5 : 0 ≤ F₅) (hF6 : 0 ≤ F₆) (hK3 : 0 ≤ K₃) (hK4 : 0 ≤ K₄) (hK5 : 0 ≤ K₅)
    (hK6 : 0 ≤ K₆)
    (w3 : ∀ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (sP 3)) V) ≤
      F₃ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β))
    (w4 : ∀ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (sP 4)) V) ≤
      F₄ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β))
    (w5 : ∀ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (sP 5)) V) ≤
      F₅ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β))
    (w6 : ∀ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (sP 6)) V) ≤
      F₆ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β))
    (h3 : ∀ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (sP 3)) V) ≤
      K₃ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β))
    (h4 : ∀ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (sP 4)) V) ≤
      K₄ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β))
    (h5 : ∀ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (sP 5)) V) ≤
      K₅ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β))
    (h6 : ∀ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (sP 6)) V) ≤
      K₆ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β))
    (hΔF : 192 * (57781 / 10000000 * F₃ + 47441 / 100000000 * F₄ + 31186 / 1000000000 * F₅ +
      17097 / 10000000000 * F₆) ≤ ΔF)
    (hΔK : 192 * (57781 / 10000000 * K₃ + 47441 / 100000000 * K₄ + 31186 / 1000000000 * K₅ +
      17097 / 10000000000 * K₆) ≤ ΔK)
    (hΔ1 : 13486 / 10000 * (ΔF + ΔK) ≤ 53 / 10000 * (2 - ΔF)) (hΔ2 : ΔF < 2) :
    ∫ V, (linkPP (fun _ : Link3D M4 ↦ wP β) V - linkPP (fun _ : Link3D M4 ↦ h2P β) V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      53 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hβ : 0 ≤ β := by linarith
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hS : Continuous fun V : Link3D M4 → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hZw0 : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    integral_nonneg fun V ↦ spatW_nonneg SU2Group hw0 V
  have hZW0 : 0 ≤ famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β) :=
    famMean_nonneg hw0 fun _ ↦ snn_wP hβ
  have hZ20 : 0 ≤ famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) :=
    famMean_nonneg hw0 fun _ ↦ snn_h2P hβ
  -- the means of the two seas as integrals
  have eZW : famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β) =
      ∫ V, linkPP (fun _ : Link3D M4 ↦ wP β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) :=
    wmean_one_right (wilsonP χ β) (fun V ↦ linkPP (fun _ : Link3D M4 ↦ wP β) V)
  have eZ2 : famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) =
      ∫ V, linkPP (fun _ : Link3D M4 ↦ h2P β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) :=
    wmean_one_right (wilsonP χ β) (fun V ↦ linkPP (fun _ : Link3D M4 ↦ h2P β) V)
  have hD1 : Integrable (fun V : Link3D M4 → SU2Group ↦
      linkPP (fun _ : Link3D M4 ↦ wP β) V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M4) :=
    integrable_of_continuous_slice ((continuous_linkPP _).mul hS)
  have hD2 : Integrable (fun V : Link3D M4 → SU2Group ↦
      linkPP (fun _ : Link3D M4 ↦ h2P β) V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M4) :=
    integrable_of_continuous_slice ((continuous_linkPP _).mul hS)
  have esub : ∫ V, (linkPP (fun _ : Link3D M4 ↦ wP β) V -
          linkPP (fun _ : Link3D M4 ↦ h2P β) V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) =
      famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β) -
        famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) := by
    rw [eZW, eZ2, ← integral_sub hD1 hD2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (linkPP (fun _ : Link3D M4 ↦ wP β) V - linkPP (fun _ : Link3D M4 ↦ h2P β) V) *
        spatW SU2Group (wilsonP χ β) V =
      linkPP (fun _ : Link3D M4 ↦ wP β) V * spatW SU2Group (wilsonP χ β) V -
        linkPP (fun _ : Link3D M4 ↦ h2P β) V * spatW SU2Group (wilsonP χ β) V
    ring
  -- the two sums of the sources
  have htwo := two_mul_famMean_sub_le hβ
  have hsF : ∑ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (r3P β)) V) ≤
      192 * ((57781 / 10000000 * F₃ + 47441 / 100000000 * F₄ + 31186 / 1000000000 * F₅ +
      17097 / 10000000000 * F₆) * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β)) :=
    sum_links_le fun e ↦ source_le_of_densities hβ1 hβ2 (wP β) hZW0 hF3 hF4 hF5 hF6 e (w3 e)
      (w4 e) (w5 e) (w6 e)
  have hsK : ∑ e : Link3D M4, wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (r3P β)) V) ≤
      192 * ((57781 / 10000000 * K₃ + 47441 / 100000000 * K₄ + 31186 / 1000000000 * K₅ +
      17097 / 10000000000 * K₆) * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β)) :=
    sum_links_le fun e ↦ source_le_of_densities hβ1 hβ2 (h2P β) hZ20 hK3 hK4 hK5 hK6 e (h3 e)
      (h4 e) (h5 e) (h6 e)
  -- the mean of the sea cut at the spin one
  have hZ2 := mean_sea_le hβ1 hβ2
  have hΔF0 : 0 ≤ ΔF := by
    have p3 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 57781 / 10000000) hF3
    have p4 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 47441 / 100000000) hF4
    have p5 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 31186 / 1000000000) hF5
    have p6 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 17097 / 10000000000) hF6
    linarith
  have hΔK0 : 0 ≤ ΔK := by
    have p3 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 57781 / 10000000) hK3
    have p4 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 47441 / 100000000) hK4
    have p5 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 31186 / 1000000000) hK5
    have p6 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 17097 / 10000000000) hK6
    linarith
  have b1 := mul_le_mul_of_nonneg_right hΔF hZW0
  have b1' := mul_le_mul_of_nonneg_right hΔK hZ20
  have b2 := mul_le_mul_of_nonneg_left hZ2 (add_nonneg hΔF0 hΔK0)
  have b3 := mul_le_mul_of_nonneg_right hΔ1 hZw0
  rw [esub]
  have hfin : (2 - ΔF) * (famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β) -
        famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β)) ≤
      (2 - ΔF) * (53 / 10000 *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) := by
    linarith
  exact le_of_mul_le_mul_left hfin (sub_pos.mpr hΔ2)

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

/-- **The first rung of SU(2) from the densities of the spins from three halves to three at a
link of the full sea and of the sea cut at the spin one.** -/
theorem su2_first_rung_from_tenth_of_densities {F₃ F₄ F₅ F₆ K₃ K₄ K₅ K₆ ΔF ΔK : ℝ}
    (hF3 : 0 ≤ F₃) (hF4 : 0 ≤ F₄) (hF5 : 0 ≤ F₅) (hF6 : 0 ≤ F₆) (hK3 : 0 ≤ K₃) (hK4 : 0 ≤ K₄)
    (hK5 : 0 ≤ K₅) (hK6 : 0 ≤ K₆)
    (hΔF : 192 * (57781 / 10000000 * F₃ + 47441 / 100000000 * F₄ + 31186 / 1000000000 * F₅ +
      17097 / 10000000000 * F₆) ≤ ΔF)
    (hΔK : 192 * (57781 / 10000000 * K₃ + 47441 / 100000000 * K₄ + 31186 / 1000000000 * K₅ +
      17097 / 10000000000 * K₆) ≤ ΔK)
    (hΔ1 : 13486 / 10000 * (ΔF + ΔK) ≤ 53 / 10000 * (2 - ΔF)) (hΔ2 : ΔF < 2)
    (w3 : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 → ∀ e : Link3D M4,
      wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (sP 3)) V) ≤
        F₃ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β))
    (w4 : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 → ∀ e : Link3D M4,
      wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (sP 4)) V) ≤
        F₄ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β))
    (w5 : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 → ∀ e : Link3D M4,
      wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (sP 5)) V) ≤
        F₅ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β))
    (w6 : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 → ∀ e : Link3D M4,
      wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ wP β) e (sP 6)) V) ≤
        F₆ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ wP β))
    (h3 : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 → ∀ e : Link3D M4,
      wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (sP 3)) V) ≤
        K₃ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β))
    (h4 : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 → ∀ e : Link3D M4,
      wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (sP 4)) V) ≤
        K₄ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β))
    (h5 : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 → ∀ e : Link3D M4,
      wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (sP 5)) V) ≤
        K₅ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β))
    (h6 : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 → ∀ e : Link3D M4,
      wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (sP 6)) V) ≤
        K₆ * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β)) :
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
  su2_first_rung_from_tenth_of_spins_above_one fun β hβ1 hβ2 ↦
    spins_above_one_le_of_densities hβ1 hβ2 hF3 hF4 hF5 hF6 hK3 hK4 hK5 hK6 (w3 β hβ1 hβ2)
      (w4 β hβ1 hβ2) (w5 β hβ1 hβ2) (w6 β hβ1 hβ2) (h3 β hβ1 hβ2) (h4 β hβ1 hβ2) (h5 β hβ1 hβ2)
      (h6 β hβ1 hβ2) hΔF hΔK hΔ1 hΔ2

end Rung

end

end Aperanton.SpinsAboveOneFromTheDensitiesOfTheTwoSeas4D
