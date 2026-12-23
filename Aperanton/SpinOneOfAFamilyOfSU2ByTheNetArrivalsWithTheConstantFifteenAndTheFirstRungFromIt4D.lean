/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FirstRungOfSU2FromTheClosingTermsOfTheWalksOfTheSpinOneInTheSeaCutAtTheSpinOne4D
import Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D

/-!
# The spin one of a family of SU(2) by the net arrivals, with the constant fifteen

Namespace `Aperanton.SpinOneWithTheConstantFifteen4D`.

A family of bonds carries at every index a member of the cone of the sums of the polynomials of
the spins. An index `g` has the base `src g` and the far site `dst g`. Root 2202 holds
`25 · PP[S₂ at g] ≤ 2 · Σ_i Σ_j netArrX`, from `PP[S₂ at g] ≤ Σ_i PP[S₂ at g, X (P i)' at i]`:
the spin one of `g` is met at its far site by at least one line. Here the count is of two lines.

* `integral_spinOne_mul_half_translate`: the Haar mean of the polynomial of the spin one at a
  translate times the character at another translate is zero (the central element `-1` turns
  the second factor into its negative and leaves the first).
* `PP_eq_zero_of_spinOne_and_half`: `PP` is zero for a family that has, at one site, the spin
  one at an index, `X` at another index and constants at the other indices.
* `two_PP_le_const_add_sum_parts`: THE EXPANSION TO THE SECOND ORDER. For a set `S` of indices
  and constants `s i ≥ 0` with `P i − s i` in the cone: `2 · PP` is at most `2 · PP` with the
  constants at the indices of `S`, plus the sum over `S` of `PP` with `P i − s i` at `i` and the
  constants at the other indices of `S`, plus the sum over `S` of `PP` with `P i − s i` at `i`.
* `two_PP_spinOne_le_sum_far`: THE COUNT OF TWO LINES. If every member at the far site of `g` is
  `s i + q i X + R i` with `s i, q i ≥ 0`, `R i` in the cone and
  `X (P i)' − (q i X + R i + R i)` in the cone, then
  `2 · PP[S₂ at g] ≤ Σ_i PP[S₂ at g, X (P i)' at i]`.
* `fifteen_PP_spinOne_le_sum_netArrX`: THE STATEMENT.
  `15 · PP[S₂ at g] ≤ Σ_i Σ_j netArrX(X at g, (P i)' at i; the bond from the other site of i to
  the base of g; through j)`: the constant `1/15` in the place of `2/25` of root 2202.
* `linkPP_spin_one_le_sum_arrX_fifteen`, `linkPP_spin_one_le_sum_closSum_fifteen`,
  `wmean_linkPP_spin_one_le_sum_closSum_fifteen`: the same for the links of the slice, with the
  closing terms of the walks of the first strand (roots 2254, 2258), at a field and under the
  mean.
* `x_derivative_h2P`, `wmean_spin_one_sea_le_sum_closSum_fifteen`,
  `integral_spin_one_sea_le_fifteen`: the sea `1 + c₁ X + c₂ S₂` of root 2225 meets the
  hypothesis, with `s = 1`, `q = c₁`, `R = c₂ S₂` and the difference `2 c₂`.
* `su2_first_rung_from_tenth_of_closing_sums_fifteen`: THE FIRST RUNG, in the form of root 2268
  with `(192 (1/15) S₂ + 1139/100000) / 2 + B₃ ≤ 373/10000` in the place of
  `(192 (2/25) S₂ + 1139/100000) / 2 + B₃ ≤ 373/10000`.

THE FIELD IT WORKS TOWARDS: the hypothesis (hA) of `su2_first_rung_from_tenth_of_spin_one_sea`
(root 2225), through the hypothesis `hS` of root 2268: the same sum of the closing terms is now
asked under the bar `S₂ ≤ 4.15 · 10⁻³` (at `B₃ = 0.005`) in the place of `3.46 · 10⁻³`.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.SpinOneWithTheConstantFifteen4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (continuous_weight)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.CharacterAgainstPolynomialsOfCharactersAtASite
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (no_double_link wmean_one_right)
open Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D (card_link_four)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.FirstRungFromTheLeadingTermAndTheWeightAfterIt4D
  (lead_family_eq integral_spatW_nonneg)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.StartOfTheLinesOfALink4D (PP_update_add PP_update_smul PP_update_mono
  PP_mono_fam TP_self_one TP_le_const_add_sum_parts PP_eq_zero_of_alone)
open Aperanton.SpinOneByTheBondsFromItsTwoEnds4D
open Aperanton.NetArrivalWithTheWholeTermOfX4D
open Aperanton.NetArrivalThroughTheLinks4D
open Aperanton.SpinOneByTheNetArrivalsAtItsBase4D
open Aperanton.FirstRungFromTheCutPartAtOneLink4D
open Aperanton.FirstRungFromTheSpinOneSea4D
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D
open Aperanton.FirstRungFromTheClosingTermsInTheSpinOneSea4D
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D (chi_negOne_mul)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The spin one and a single character, alone at a site -/

/-- The Haar mean of the polynomial of the spin one at a translate, times the character at
another translate, is zero. -/
theorem integral_spinOne_mul_half_translate (Z₁ Z₂ : SU2Group) :
    ∫ x, (sP 2).eval (χ (x * Z₁)) * χ (x * Z₂) ∂μH = 0 := by
  have h1 : ∀ (x Z : SU2Group), χ (ClayYangMillsDefs.su2NegOne * x * Z) = -χ (x * Z) := by
    intro x Z
    rw [mul_assoc]
    exact chi_negOne_mul (x * Z)
  have hodd : ∀ x : SU2Group,
      (sP 2).eval (χ (ClayYangMillsDefs.su2NegOne * x * Z₁)) *
          χ (ClayYangMillsDefs.su2NegOne * x * Z₂) =
        -((sP 2).eval (χ (x * Z₁)) * χ (x * Z₂)) := by
    intro x
    rw [h1 x Z₁, h1 x Z₂, sP_two_eq]
    simp only [eval_sub, eval_mul, eval_X, eval_one]
    ring
  have hinv : ∫ x, (sP 2).eval (χ (ClayYangMillsDefs.su2NegOne * x * Z₁)) *
        χ (ClayYangMillsDefs.su2NegOne * x * Z₂) ∂μH =
      ∫ x, (sP 2).eval (χ (x * Z₁)) * χ (x * Z₂) ∂μH :=
    integral_mul_left_eq_self
      (fun x : SU2Group ↦ (sP 2).eval (χ (x * Z₁)) * χ (x * Z₂)) ClayYangMillsDefs.su2NegOne
  have e : (fun x : SU2Group ↦ (sP 2).eval (χ (ClayYangMillsDefs.su2NegOne * x * Z₁)) *
      χ (ClayYangMillsDefs.su2NegOne * x * Z₂)) =
      fun x ↦ -((sP 2).eval (χ (x * Z₁)) * χ (x * Z₂)) := funext hodd
  rw [e, integral_neg] at hinv
  linarith

/-- **The spin one at an index and `X` at another, alone at a site.** For a family that has, at
the site `c`, the polynomial of the spin one at `g`, `X` at `j` and constants at the other
indices, `PP` is zero. -/
theorem PP_eq_zero_of_spinOne_and_half {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {c : Site3D M} {g j : ι} (hg : g ∈ atF src dst B c)
    (hj : j ∈ (atF src dst B c).erase g) (hPg : P g = sP 2) (hPj : P j = X)
    (hc : ∀ i ∈ ((atF src dst B c).erase g).erase j, ∃ k : ℝ, P i = C k) :
    PP P src dst W B = 0 := by
  have c0 : Continuous fun τ : Site3D M → SU2Group ↦ polyF P src dst W B τ :=
    continuous_polyF P src dst W B
  have h0 : PP P src dst W B =
      ∫ τ, ∫ x, polyF P src dst W B (Function.update τ c x) ∂μH ∂(siteHaar3D SU2Group M) :=
    integral_site c c0
  have hin : ∀ τ : Site3D M → SU2Group,
      ∫ x, polyF P src dst W B (Function.update τ c x) ∂μH = 0 := by
    intro τ
    obtain ⟨Z, hZ⟩ : ∃ Z : ι → SU2Group, ∀ x : SU2Group,
        polyF P src dst W B (Function.update τ c x) =
          polyProd (atF src dst B c) Z P x *
            ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
              (P i).eval (bondF τ (src i) (dst i) (W i)) :=
      ⟨_, fun x ↦ polyF_update P src dst W hne c τ x⟩
    have e1 : ∀ x : SU2Group, polyProd (atF src dst B c) Z P x =
        (sP 2).eval (χ (x * Z g)) * (χ (x * Z j) *
          ∏ i ∈ ((atF src dst B c).erase g).erase j, (P i).eval 0) := by
      intro x
      have h1 := polyProd_update_mem hg Z P (P g) x
      rw [Function.update_eq_self] at h1
      have h2 := polyProd_update_mem hj Z P (P j) x
      rw [Function.update_eq_self] at h2
      have ec : polyProd (((atF src dst B c).erase g).erase j) Z P x =
          ∏ i ∈ ((atF src dst B c).erase g).erase j, (P i).eval 0 := by
        unfold polyProd
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        obtain ⟨k, hk⟩ := hc i hi
        rw [hk, eval_C, eval_C]
      rw [h1, h2, hPg, hPj, ec, eval_X]
    have e2 : (fun x : SU2Group ↦ polyF P src dst W B (Function.update τ c x)) =
        fun x ↦ (sP 2).eval (χ (x * Z g)) * χ (x * Z j) *
          ((∏ i ∈ ((atF src dst B c).erase g).erase j, (P i).eval 0) *
            ∏ i ∈ B.filter (fun i ↦ ¬(src i = c ∨ dst i = c)),
              (P i).eval (bondF τ (src i) (dst i) (W i))) := by
      funext x
      rw [hZ x, e1 x]
      ring
    rw [e2, integral_mul_const, integral_spinOne_mul_half_translate, zero_mul]
  have e3 : (fun τ : Site3D M → SU2Group ↦
      ∫ x, polyF P src dst W B (Function.update τ c x) ∂μH) = fun _ ↦ (0 : ℝ) := funext hin
  rw [h0, e3, integral_zero]

/-! ## Section 2. The parts of the factors of a set of indices, to the second order -/

/-- **The expansion to the second order.** For a set `S` of indices and constants `s i ≥ 0`
with `P i − s i` in the cone: twice `PP` is at most twice `PP` with the constants at the indices
of `S`, plus the sum over `S` of `PP` with `P i − s i` at `i` and the constants at the other
indices of `S`, plus the sum over `S` of `PP` with `P i − s i` at `i`. -/
theorem two_PP_le_const_add_sum_parts {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∀ S : Finset ι, S ⊆ B → ∀ P : ι → ℝ[X], (∀ i ∈ B, SNN (P i)) →
      (∀ i ∈ S, SNN (P i - C (s i))) →
      2 * PP P src dst W B ≤
        2 * PP (fun x ↦ if x ∈ S then C (s x) else P x) src dst W B +
          ∑ i ∈ S, PP (Function.update (fun x ↦ if x ∈ S then C (s x) else P x) i
            (P i - C (s i))) src dst W B +
          ∑ i ∈ S, PP (Function.update P i (P i - C (s i))) src dst W B := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ P _ _
    have e : (fun x ↦ if x ∈ (∅ : Finset ι) then C (s x) else P x) = P := by
      funext x
      rw [ite_eq_right (Finset.notMem_empty x)]
    rw [e, Finset.sum_empty, add_zero, add_zero]
  | insert k S hk ih =>
    intro hS P hP hq
    have hkB : k ∈ B := hS (Finset.mem_insert_self k S)
    have hS' : S ⊆ B := fun i hi ↦ hS (Finset.mem_insert_of_mem hi)
    have hQk : SNN (P k - C (s k)) := hq k (Finset.mem_insert_self k S)
    have hnk : ∀ i ∈ S, i ≠ k := by
      intro i hi h
      rw [h] at hi
      exact hk hi
    have hP0 : ∀ i ∈ B, SNN ((Function.update P k (C (s k))) i) :=
      snn_update hP k (SNN.const_mem (hs k))
    have hP1 : ∀ i ∈ B, SNN ((Function.update P k (P k - C (s k))) i) :=
      snn_update hP k hQk
    have h0i : ∀ i ∈ S, (Function.update P k (C (s k))) i = P i := fun i hi ↦
      Function.update_of_ne (hnk i hi) _ _
    have h1i : ∀ i ∈ S, (Function.update P k (P k - C (s k))) i = P i := fun i hi ↦
      Function.update_of_ne (hnk i hi) _ _
    have hq0 : ∀ i ∈ S, SNN ((Function.update P k (C (s k))) i - C (s i)) := by
      intro i hi
      rw [h0i i hi]
      exact hq i (Finset.mem_insert_of_mem hi)
    have hq1 : ∀ i ∈ S, SNN ((Function.update P k (P k - C (s k))) i - C (s i)) := by
      intro i hi
      rw [h1i i hi]
      exact hq i (Finset.mem_insert_of_mem hi)
    have eP : Function.update P k (C (s k) + (P k - C (s k))) = P := by
      have e : C (s k) + (P k - C (s k)) = P k := by ring
      rw [e]
      exact Function.update_eq_self k P
    have hsplit := PP_update_add P src dst W hkB (C (s k)) (P k - C (s k))
    rw [eP] at hsplit
    have hI := ih hS' (Function.update P k (C (s k))) hP0 hq0
    have hT := TP_le_const_add_sum_parts src dst W (src k) (src k) 1 s hs S hS'
      (Function.update P k (P k - C (s k))) hP1 hq1
    simp only [TP_self_one] at hT
    rw [← Finset.mul_sum] at hT
    have hni : ∀ x : ι, x ∉ S → x ≠ k → x ∉ insert k S := by
      intro x hx hxk h
      rcases Finset.mem_insert.mp h with h | h
      · exact hxk h
      · exact hx h
    have E1 : (fun x ↦ if x ∈ S then C (s x) else (Function.update P k (C (s k))) x) =
        fun x ↦ if x ∈ insert k S then C (s x) else P x := by
      funext x
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx, ite_eq_left (Finset.mem_insert_of_mem hx)]
      · by_cases hxk : x = k
        · rw [ite_eq_right hx, hxk, Function.update_self, ite_eq_left (Finset.mem_insert_self k S)]
        · rw [ite_eq_right hx, Function.update_of_ne hxk, ite_eq_right (hni x hx hxk)]
    have E2 : (fun x ↦ if x ∈ S then C (s x)
          else (Function.update P k (P k - C (s k))) x) =
        Function.update (fun x ↦ if x ∈ insert k S then C (s x) else P x) k
          (P k - C (s k)) := by
      funext x
      by_cases hxk : x = k
      · rw [hxk, ite_eq_right hk, Function.update_self, Function.update_self]
      · have hr : Function.update (fun x ↦ if x ∈ insert k S then C (s x) else P x) k
            (P k - C (s k)) x = if x ∈ insert k S then C (s x) else P x :=
          Function.update_of_ne hxk _ _
        rw [hr]
        by_cases hx : x ∈ S
        · rw [ite_eq_left hx, ite_eq_left (Finset.mem_insert_of_mem hx)]
        · rw [ite_eq_right hx, Function.update_of_ne hxk, ite_eq_right (hni x hx hxk)]
    rw [E1] at hI
    rw [E2] at hT
    have hsumA : ∑ i ∈ S, PP (Function.update
          (fun x ↦ if x ∈ insert k S then C (s x) else P x) i
          ((Function.update P k (C (s k))) i - C (s i))) src dst W B =
        ∑ i ∈ S, PP (Function.update
          (fun x ↦ if x ∈ insert k S then C (s x) else P x) i
          (P i - C (s i))) src dst W B :=
      Finset.sum_congr rfl fun i hi ↦ by rw [h0i i hi]
    have hsumB : ∑ i ∈ S, PP (Function.update (Function.update P k (C (s k))) i
          ((Function.update P k (C (s k))) i - C (s i))) src dst W B +
        ∑ i ∈ S, PP (Function.update (Function.update P k (P k - C (s k))) i
          ((Function.update P k (P k - C (s k))) i - C (s i))) src dst W B =
        ∑ i ∈ S, PP (Function.update P i (P i - C (s i))) src dst W B := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hki : k ≠ i := fun h ↦ hnk i hi h.symm
      have hadd := PP_update_add (Function.update P i (P i - C (s i))) src dst W hkB
        (C (s k)) (P k - C (s k))
      have e : C (s k) + (P k - C (s k)) = (Function.update P i (P i - C (s i))) k := by
        rw [Function.update_of_ne hki]
        ring
      rw [e, Function.update_eq_self] at hadd
      rw [h0i i hi, h1i i hi, Function.update_comm hki, Function.update_comm hki]
      exact hadd.symm
    rw [hsumA] at hI
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    linarith

/-! ## Section 3. The count of two lines at the far site -/

/-- **Twice the integral with the spin one at `g` is at most the sum of the integrals with
`X (P i)'` at an index of the far site.** Every member at the far site is `s i + q i X + R i`
with `R i` in the cone, and `X (P i)' − (q i X + R i + R i)` is in the cone. -/
theorem two_PP_spinOne_le_sum_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (s q : ι → ℝ) (R : ι → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, 0 ≤ q i)
    (hR : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (R i))
    (hsplit : ∀ i ∈ (atF src dst B (dst g)).erase g, P i = C (s i) + C (q i) * X + R i)
    (hx : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (C (q i) * X + R i + R i))) :
    2 * PP (Function.update P g (sP 2)) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (sP 2)) i (X * derivative (P i)))
          src dst W B := by
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have hSB : (atF src dst B (dst g)).erase g ⊆ B := fun i hi ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
  have hgS : g ∉ (atF src dst B (dst g)).erase g := Finset.notMem_erase g _
  have hG : ∀ i ∈ B, SNN ((Function.update P g (sP 2)) i) := snn_update hP g (SNN.sP_mem 2)
  have hGi : ∀ i ∈ (atF src dst B (dst g)).erase g, (Function.update P g (sP 2)) i = P i :=
    fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hQ : ∀ i ∈ (atF src dst B (dst g)).erase g,
      (Function.update P g (sP 2)) i - C (s i) = C (q i) * X + R i := by
    intro i hi
    rw [hGi i hi, hsplit i hi]
    ring
  have hQs : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (C (q i) * X + R i) := fun i hi ↦
    (SNN.X_mem.smul (hq i hi)).add' (hR i hi)
  have hq2 : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN ((Function.update P g (sP 2)) i - C (s i)) := by
    intro i hi
    rw [hQ i hi]
    exact hQs i hi
  have hL := two_PP_le_const_add_sum_parts src dst W s hs ((atF src dst B (dst g)).erase g)
    hSB (Function.update P g (sP 2)) hG hq2
  obtain ⟨Gc, hGc⟩ : ∃ Gc : ι → ℝ[X], Gc = fun x ↦
      if x ∈ (atF src dst B (dst g)).erase g then C (s x)
      else (Function.update P g (sP 2)) x := ⟨_, rfl⟩
  rw [← hGc] at hL
  have hGcS : ∀ i ∈ (atF src dst B (dst g)).erase g, Gc i = C (s i) := by
    intro i hi
    rw [hGc]
    exact ite_eq_left hi
  have hGcN : ∀ i : ι, i ∉ (atF src dst B (dst g)).erase g →
      Gc i = (Function.update P g (sP 2)) i := by
    intro i hi
    rw [hGc]
    exact ite_eq_right hi
  have hGcg : Gc g = sP 2 := by
    rw [hGcN g hgS, Function.update_self]
  have hGcsnn : ∀ i ∈ B, SNN (Gc i) := by
    intro i hi
    by_cases hiS : i ∈ (atF src dst B (dst g)).erase g
    · rw [hGcS i hiS]
      exact SNN.const_mem (hs i)
    · rw [hGcN i hiS]
      exact hG i hi
  have hzero : PP Gc src dst W B = 0 :=
    PP_eq_zero_of_alone Gc src dst W hne hgat 1 hGcg (fun i hi ↦ ⟨s i, hGcS i hi⟩)
  have hterm : ∀ i ∈ (atF src dst B (dst g)).erase g,
      PP (Function.update Gc i ((Function.update P g (sP 2)) i - C (s i))) src dst W B ≤
        PP (Function.update (Function.update P g (sP 2)) i (R i)) src dst W B := by
    intro i hi
    have hiB : i ∈ B := hSB hi
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have hgi : g ≠ i := fun h ↦ hig h.symm
    have hz : PP (Function.update Gc i X) src dst W B = 0 := by
      refine PP_eq_zero_of_spinOne_and_half _ src dst W hne hgat hi ?_ ?_ ?_
      · rw [Function.update_of_ne hgi, hGcg]
      · exact Function.update_self i X Gc
      · intro l hl
        have hli : l ≠ i := Finset.ne_of_mem_erase hl
        have hlS : l ∈ (atF src dst B (dst g)).erase g := Finset.mem_of_mem_erase hl
        exact ⟨s l, by rw [Function.update_of_ne hli, hGcS l hlS]⟩
    rw [hQ i hi, PP_update_add Gc src dst W hiB (C (q i) * X) (R i),
      PP_update_smul Gc src dst W hiB (q i) X, hz, mul_zero, zero_add]
    refine PP_mono_fam src dst W (snn_update hGcsnn i (hR i hi)) (snn_update hG i (hR i hi)) ?_
    intro l _
    by_cases hli : l = i
    · rw [hli, Function.update_self, Function.update_self, sub_self]
      exact SNN.zero
    · rw [Function.update_of_ne hli, Function.update_of_ne hli]
      by_cases hlS : l ∈ (atF src dst B (dst g)).erase g
      · rw [hGcS l hlS]
        exact hq2 l hlS
      · rw [hGcN l hlS, sub_self]
        exact SNN.zero
  have hfin : ∀ i ∈ (atF src dst B (dst g)).erase g,
      PP (Function.update (Function.update P g (sP 2)) i (R i)) src dst W B +
          PP (Function.update (Function.update P g (sP 2)) i
            ((Function.update P g (sP 2)) i - C (s i))) src dst W B ≤
        PP (Function.update (Function.update P g (sP 2)) i (X * derivative (P i)))
          src dst W B := by
    intro i hi
    have hiB : i ∈ B := hSB hi
    rw [hQ i hi, ← PP_update_add (Function.update P g (sP 2)) src dst W hiB (R i)
      (C (q i) * X + R i)]
    refine PP_update_mono (Function.update P g (sP 2)) src dst W hG hiB ?_
    have e : X * derivative (P i) - (R i + (C (q i) * X + R i)) =
        X * derivative (P i) - (C (q i) * X + R i + R i) := by ring
    rw [e]
    exact hx i hi
  have hsum1 := Finset.sum_le_sum hterm
  have hsum2 := Finset.sum_le_sum hfin
  rw [Finset.sum_add_distrib] at hsum2
  rw [hzero] at hL
  linarith

/-! ## Section 4. The constant fifteen -/

/-- **THE STATEMENT. Fifteen times the integral with the spin one at `g` is at most the sum of
the net arrivals at the base of `g` of the bonds from its far site.** -/
theorem fifteen_PP_spinOne_le_sum_netArrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g))
    (s q : ι → ℝ) (R : ι → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, 0 ≤ q i)
    (hR : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (R i))
    (hsplit : ∀ i ∈ (atF src dst B (dst g)).erase g, P i = C (s i) + C (q i) * X + R i)
    (hx : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (C (q i) * X + R i + R i)))
    (hqa : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j))) :
    15 * PP (Function.update P g (sP 2)) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
        netArrX (Function.update (Function.update P g X) i (derivative (P i))) src dst W B
          (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ s j := by
  have h1 := spinOne_far_end P src dst W hne hg
  have ha := two_PP_spinOne_le_sum_far P src dst W hne hP hg s q R hs hq hR hsplit hx
  have hb : ∑ i ∈ (atF src dst B (dst g)).erase g, 5 * farT P src dst W B g i ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        (5 / 2 * PP (Function.update (Function.update P g 1) i (X * derivative (P i)))
            src dst W B +
          ∑ j ∈ (atF src dst B (src g)).erase g,
            netArrX (Function.update (Function.update P g X) i (derivative (P i))) src dst W B
              (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ s j) :=
    Finset.sum_le_sum fun i hi ↦
      five_farT_le_sum_netArrX P src dst W hne hP hg hi (hB i hi) s hs hqa
  rw [Finset.sum_add_distrib] at h1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  linarith

/-! ## Section 5. The links of the slice -/

/-- **The spin one at a link by the net arrivals at its base, at a field of the slice, with the
constant fifteen.** -/
theorem linkPP_spin_one_le_sum_arrX_fifteen {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (g : Link3D M)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
    (s q : Link3D M → ℝ) (R : Link3D M → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, 0 ≤ q i)
    (hR : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (R i))
    (hsplit : ∀ i ∈ (atS Finset.univ (far g)).erase g, P i = C (s i) + C (q i) * X + R i)
    (hx : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (C (q i) * X + R i + R i)))
    (hqa : ∀ j ∈ (atS Finset.univ g.1).erase g, SNN (P j - C (s j)))
    (V : Link3D M → SU2Group) :
    15 * linkPP (Function.update P g (sP 2)) V ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        linkArrX (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) s j V := by
  have h := fifteen_PP_spinOne_le_sum_netArrX P (fun e : Link3D M ↦ e.1) far V
    (B := Finset.univ) (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (Finset.mem_univ g) hB
    s q R hs hq hR hsplit hx hqa
  have e : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        linkArrX (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) s j V =
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        netArrX (Function.update (Function.update P g X) i (derivative (P i)))
          (fun e : Link3D M ↦ e.1) far V Finset.univ (oth (far g) i) g.1
          (V g * holL V (far g) i)⁻¹ s j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← netArrX_link, walkVal_farWalk]
  unfold linkPP
  rw [e]
  exact h

/-- **The spin one at a link is at most `1/15` of the closing terms of the walks of its first
strand, at a field.** -/
theorem linkPP_spin_one_le_sum_closSum_fifteen {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (s : Link3D M → ℝ)
    (hP : ∀ e, Good (P e) (s e)) (g : Link3D M)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
    (q : Link3D M → ℝ) (R : Link3D M → ℝ[X])
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, 0 ≤ q i)
    (hR : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (R i))
    (hsplit : ∀ i ∈ (atS Finset.univ (far g)).erase g, P i = C (s i) + C (q i) * X + R i)
    (hx : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (C (q i) * X + R i + R i))) (n : ℕ)
    (hn : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      famDeg (Function.update (Function.update P g X) i (derivative (P i))) ≤ n)
    (V : Link3D M → SU2Group) :
    15 * linkPP (Function.update P g (sP 2)) V ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        closSum n (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) j V := by
  have h := linkPP_spin_one_le_sum_arrX_fifteen hloop P (fun e ↦ (hP e).snn) g hB s q R
    (fun i ↦ (hP i).nonneg) hq hR hsplit hx (fun j _ ↦ (hP j).sub_snn) V
  have hle : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        linkArrX (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) s j V ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        closSum n (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) j V := by
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨si, hsi⟩ := good_derivative (hP i)
    have hjg : j ≠ g := Finset.ne_of_mem_erase hj
    have hjat : j ∈ atS Finset.univ g.1 := Finset.mem_of_mem_erase hj
    have hji : j ≠ i := by
      intro hji
      rw [hji] at hjat
      exact hB i hi (Finset.mem_filter.mp hjat).2
    have hG : ∀ e, Good (Function.update (Function.update P g X) i (derivative (P i)) e)
        (Function.update (Function.update s g 0) i si e) := by
      intro e
      by_cases h1 : e = i
      · rw [h1, Function.update_self, Function.update_self]
        exact hsi
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        by_cases h2 : e = g
        · rw [h2, Function.update_self, Function.update_self]
          exact good_X
        · rw [Function.update_of_ne h2, Function.update_of_ne h2]
          exact hP e
    have hsj : Function.update (Function.update s g 0) i si j = s j := by
      rw [Function.update_of_ne hji, Function.update_of_ne hjg]
    have e1 : linkArrX (Function.update (Function.update P g X) i (derivative (P i)))
        (oth (far g) i) g.1 (farWalk g i) s j V =
        linkArrX (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) (Function.update (Function.update s g 0) i si)
          j V := by
      unfold linkArrX
      rw [hsj]
    rw [e1]
    exact linkArrX_le_closSum hloop V n _ _ hG (hn i hi) (oth (far g) i) g.1 (farWalk g i) j
      hjat
  linarith

/-- **The statement under the mean, with the constant fifteen.** With the weight `w` of the
squares and a factor `Φ` that is continuous and not negative. -/
theorem wmean_linkPP_spin_one_le_sum_closSum_fifteen {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ p, Continuous (w p)) (hw0 : ∀ p x, 0 ≤ w p x)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (P : Link3D M → ℝ[X]) (s : Link3D M → ℝ) (hP : ∀ e, Good (P e) (s e)) (g : Link3D M)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
    (q : Link3D M → ℝ) (R : Link3D M → ℝ[X])
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, 0 ≤ q i)
    (hR : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (R i))
    (hsplit : ∀ i ∈ (atS Finset.univ (far g)).erase g, P i = C (s i) + C (q i) * X + R i)
    (hx : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (C (q i) * X + R i + R i))) (n : ℕ)
    (hn : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      famDeg (Function.update (Function.update P g X) i (derivative (P i))) ≤ n) :
    15 * wmean w Φ (fun V ↦ linkPP (Function.update P g (sP 2)) V) ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean w Φ (fun V ↦
          closSum n (Function.update (Function.update P g X) i (derivative (P i)))
            (oth (far g) i) g.1 (farWalk g i) j V) := by
  have hc : ∀ i j : Link3D M, Continuous fun V : Link3D M → SU2Group ↦
      closSum n (Function.update (Function.update P g X) i (derivative (P i)))
        (oth (far g) i) g.1 (farWalk g i) j V := fun i j ↦
    continuous_closSum n _ _ _ _ j
  have hin : ∀ i : Link3D M, Continuous fun V : Link3D M → SU2Group ↦
      ∑ j ∈ (atS Finset.univ g.1).erase g,
        closSum n (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) j V := fun i ↦
    continuous_finsetSum _ fun j _ ↦ hc i j
  have hmono : wmean w Φ (fun V ↦ 15 * linkPP (Function.update P g (sP 2)) V) ≤
      wmean w Φ (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          closSum n (Function.update (Function.update P g X) i (derivative (P i)))
            (oth (far g) i) g.1 (farWalk g i) j V) :=
    wmean_mono hw hw0 hΦ hΦ0
      (continuous_const.mul (continuous_linkPP (Function.update P g (sP 2))))
      (continuous_finsetSum _ fun i _ ↦ hin i)
      (fun V ↦ linkPP_spin_one_le_sum_closSum_fifteen hloop P s hP g hB q R hq hR hsplit hx n
        hn V)
  have e0 : wmean w Φ (fun V ↦ 15 * linkPP (Function.update P g (sP 2)) V) =
      15 * wmean w Φ (fun V ↦ linkPP (Function.update P g (sP 2)) V) :=
    wmean_const_mul w Φ (fun V ↦ linkPP (Function.update P g (sP 2)) V) 15
  have e2 : wmean w Φ (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          closSum n (Function.update (Function.update P g X) i (derivative (P i)))
            (oth (far g) i) g.1 (farWalk g i) j V) =
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean w Φ (fun V ↦
          closSum n (Function.update (Function.update P g X) i (derivative (P i)))
            (oth (far g) i) g.1 (farWalk g i) j V) :=
    (wmean_sum hw hΦ ((atS Finset.univ (far g)).erase g)
      (fun i V ↦ ∑ j ∈ (atS Finset.univ g.1).erase g,
        closSum n (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) j V) hin).trans
      (Finset.sum_congr rfl fun i _ ↦
        wmean_sum hw hΦ ((atS Finset.univ g.1).erase g)
          (fun j V ↦ closSum n (Function.update (Function.update P g X) i (derivative (P i)))
            (oth (far g) i) g.1 (farWalk g i) j V) fun j ↦ hc i j)
  rw [e0, e2] at hmono
  exact hmono

/-! ## Section 6. The sea cut at the spin one, and the first rung -/

/-- For the weight cut at the spin one, `X` times the derivative less the linear term and twice
the term of the spin one is the constant `2 c₂`. -/
theorem x_derivative_h2P (β : ℝ) :
    X * derivative (h2P β) -
        (C (2 * spinLevel 1 β) * X + C (cJ β 2) * sP 2 + C (cJ β 2) * sP 2) =
      C (cJ β 2 + cJ β 2) := by
  rw [h2P_eq, sP_two_eq, C_add]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
    derivative_one]
  ring

set_option maxRecDepth 8000 in
/-- **The spin one at a link of the slice of side four in the sea cut at the spin one, by the
closing terms of the walks of its first strand, with the constant fifteen.** -/
theorem wmean_spin_one_sea_le_sum_closSum_fifteen {β : ℝ} (hβ : 0 ≤ β) (g : Link3D M4) :
    15 * wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (sP 2)) V) ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦
          closSum (seaDepth β)
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
              (derivative (h2P β)))
            (oth (far g) i) g.1 (farWalk g i) j V) := by
  have hloop : ∀ e : Link3D M4, far e ≠ e.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1) := by
    intro i hi
    have hat := Finset.mem_of_mem_erase hi
    unfold atS at hat
    exact no_double_link (Finset.ne_of_mem_erase hi) (Finset.mem_filter.mp hat).2
  have hn : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      famDeg (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
        (derivative (h2P β))) ≤ seaDepth β := by
    intro i _
    unfold seaDepth
    exact famDeg_start_le (fun _ : Link3D M4 ↦ h2P β) g i
  have hG : ∀ e : Link3D M4, Good ((fun _ : Link3D M4 ↦ h2P β) e)
      ((fun _ : Link3D M4 ↦ (1 : ℝ)) e) := fun _ ↦ good_h2P hβ
  have hc2 := cJ_nonneg 2 hβ
  have hx : SNN (X * derivative (h2P β) -
      (C (2 * spinLevel 1 β) * X + C (cJ β 2) * sP 2 + C (cJ β 2) * sP 2)) := by
    rw [x_derivative_h2P]
    exact SNN.const_mem (add_nonneg hc2 hc2)
  exact wmean_linkPP_spin_one_le_sum_closSum_fifteen hloop (fun p ↦ continuous_wilsonP β p)
    (fun p x ↦ (wilsonP_pos β p x).le) continuous_const (fun _ ↦ zero_le_one)
    (fun _ : Link3D M4 ↦ h2P β) (fun _ ↦ 1) hG g hB (fun _ ↦ 2 * spinLevel 1 β)
    (fun _ ↦ C (cJ β 2) * sP 2)
    (fun _ _ ↦ mul_nonneg zero_le_two (spinLevel_nonneg 1 hβ))
    (fun _ _ ↦ SNN.single hc2 2) (fun _ _ ↦ h2P_eq β) (fun _ _ ↦ hx) (seaDepth β) hn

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

/-- The spin one with its coefficient at a link of the sea, by the closing terms, with the
constant fifteen. -/
theorem integral_spin_one_sea_le_fifteen {β : ℝ} (hβ : 0 ≤ β) {S₂ : ℝ} (g : Link3D M4)
    (hS : cJ β 2 * ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦
            closSum (seaDepth β)
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
                (derivative (h2P β)))
              (oth (far g) i) g.1 (farWalk g i) j V) ≤
      S₂ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
    ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (s2P β)) V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      1 / 15 * S₂ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hc := cJ_nonneg 2 hβ
  have e2 : (fun V : Link3D M4 → SU2Group ↦
      linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (s2P β)) V) = fun V ↦
      cJ β 2 * linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (sP 2)) V := by
    funext V
    unfold linkPP s2P
    exact PP_update_smul _ (fun e : Link3D M4 ↦ e.1) far V (Finset.mem_univ g) (cJ β 2) (sP 2)
  have e1 : ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (s2P β)) V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) =
      cJ β 2 * wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (sP 2)) V) := by
    rw [← wmean_one_right (wilsonP χ β)
      (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (s2P β)) V), e2]
    exact wmean_const_mul (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (sP 2)) V) (cJ β 2)
  have h1 := wmean_spin_one_sea_le_sum_closSum_fifteen hβ g
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  rw [e1]
  nlinarith [h3, hS]

/-- **THE STATEMENT. The first rung of SU(2) from the closing terms of the walks of the spin one
in the sea cut at the spin one, with the constant fifteen.** -/
theorem su2_first_rung_from_tenth_of_closing_sums_fifteen {S₂ B₃ : ℝ}
    (hnum : (192 * (1 / 15 * S₂) + 1139 / 100000) / 2 + B₃ ≤ 373 / 10000)
    (hS : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 → ∀ g : Link3D M4,
      cJ β 2 * ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦
            closSum (seaDepth β)
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
                (derivative (h2P β)))
              (oth (far g) i) g.1 (farWalk g i) j V) ≤
        S₂ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4))
    (hB : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, (linkPP (fun _ : Link3D M4 ↦ wP β) V -
            linkPP (fun _ : Link3D M4 ↦ h2P β) V) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        B₃ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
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
  su2_first_rung_from_tenth_of_spin_one_sea hnum (fun β hβ1 hβ2 ↦ by
    have hβ : 0 ≤ β := by linarith
    have hsum : ∑ e : Link3D M4,
          ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (s2P β)) V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        ∑ _e : Link3D M4, 1 / 15 * S₂ *
          ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
      Finset.sum_le_sum fun e _ ↦ integral_spin_one_sea_le_fifteen hβ e (hS β hβ1 hβ2 e)
    have ecard : ∑ _e : Link3D M4, 1 / 15 * S₂ *
          ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) =
        192 * (1 / 15 * S₂) *
          ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
      rw [Finset.sum_const, Finset.card_univ, card_link_four, nsmul_eq_mul]
      push_cast
      ring
    rw [ecard] at hsum
    exact hsum) hB

end Rung

end

end Aperanton.SpinOneWithTheConstantFifteen4D
