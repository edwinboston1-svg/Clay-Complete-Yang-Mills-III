/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RulesOfABondThroughTheLinksOfASliceOfSU2AgainstTheWeightOfTheSlice4D
import Aperanton.NetArrivalOfABondOfSU2WithTheWholeTermOfXAtEveryStepOfItsWalk4D

/-!
# The net arrival of a bond through the links of a slice of SU(2), against the weight of the slice

Namespace `Aperanton.NetArrivalThroughTheLinks4D`.

The links of the slice carry sums `P e` of the polynomials of the spins with coefficients that
are not negative; `linkPP P V` and `linkTP P a c p V` are the two integrals over the gauge
members at the field `V` of the slice (root 2165), the bond along the walk `p`.

* `linkArrX P a c p s i V`: the net arrival with the whole term of `X` (root 2199) of the bond
  through the link `i` from the site `c`: twice `linkTP` with `(P i)'` at `i` and the walk gone
  on along `i`, less `linkTP` with `X (P i)' − (P i − s i)` at `i` and the walk `p`.
  `netArrX_link`: it is `netArrX` for the family of the links.
* `linkTP_open_le_arrX`, `linkTP_closed_le_arrX`: the rule of a bond at a site, at a field `V`.
* `linkArrX_le_open`, `linkArrX_le_closed`: the net arrival by the next step, at a field `V`.
* `wmean_linkTP_open_le_arrX`, `wmean_linkTP_closed_le_arrX`, `wmean_linkArrX_le_open`,
  `wmean_linkArrX_le_closed`: the four rules under the mean over the slice with the weight `w`
  of the squares and a factor `Φ V` that is continuous and not negative.
  `wmean_le_half_sum_add`, `wmean_le_add_half_sum_add`: the mean of a bound of that form.

Root 2165 holds the rules with the terms of the step of root 2112, at the factor one.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.NetArrivalThroughTheLinks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.NetArrivalWithTheWholeTermOfX4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The net arrival through a link, at a field of the slice -/

/-- The net arrival with the whole term of `X` of a bond through the link `i` from the site `c`,
for the links of the slice at the field `V`. -/
def linkArrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X]) (a c : Site3D M)
    (p : List (Step M)) (s : Link3D M → ℝ) (i : Link3D M) (V : Link3D M → SU2Group) : ℝ :=
  2 * linkTP (Function.update P i (derivative (P i))) a (oth c i) (p ++ [(i, stB c i)]) V -
    linkTP (Function.update P i (X * derivative (P i) - (P i - C (s i)))) a c p V

theorem netArrX_link {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (a c : Site3D M) (p : List (Step M)) (s : Link3D M → ℝ) (i : Link3D M)
    (V : Link3D M → SU2Group) :
    netArrX P (fun e : Link3D M ↦ e.1) far V Finset.univ a c (walkVal p V) s i =
      linkArrX P a c p s i V := by
  unfold netArrX linkArrX linkTP
  rw [walkVal_step]
  rfl

theorem continuous_linkArrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (a c : Site3D M) (p : List (Step M)) (s : Link3D M → ℝ) (i : Link3D M) :
    Continuous fun V : Link3D M → SU2Group ↦ linkArrX P a c p s i V := by
  unfold linkArrX
  exact (continuous_const.mul (continuous_linkTP _ _ _ _)).sub (continuous_linkTP _ _ _ _)

/-- **The rule of a bond at a site that is not its first site.** -/
theorem linkTP_open_le_arrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    {a c : Site3D M} (hca : c ≠ a) (p : List (Step M)) (s : Link3D M → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hq : ∀ i ∈ atS Finset.univ c, SNN (P i - C (s i)))
    (V : Link3D M → SU2Group) :
    4 * linkTP P a c p V ≤ ∑ i ∈ atS Finset.univ c, linkArrX P a c p s i V := by
  have h := four_TP_le_sum_netArrX P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) hca (walkVal p V) s hs hq
  have e : ∑ i ∈ atS Finset.univ c, linkArrX P a c p s i V =
      ∑ i ∈ atS Finset.univ c,
        netArrX P (fun e : Link3D M ↦ e.1) far V Finset.univ a c (walkVal p V) s i :=
    Finset.sum_congr rfl fun i _ ↦ (netArrX_link P a c p s i V).symm
  rw [e]
  exact h

/-- **The rule of a bond at its first site.** -/
theorem linkTP_closed_le_arrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (a : Site3D M) (p : List (Step M)) (s : Link3D M → ℝ)
    (hq : ∀ i ∈ atS Finset.univ a, SNN (P i - C (s i))) (V : Link3D M → SU2Group) :
    4 * linkTP P a a p V ≤
      2 * (χ (walkVal p V) ^ 2 * linkPP P V) +
        ∑ i ∈ atS Finset.univ a, linkArrX P a a p s i V := by
  have h := four_TP_closed_le_sum_netArrX P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) a (walkVal p V) s hq
  have e : ∑ i ∈ atS Finset.univ a, linkArrX P a a p s i V =
      ∑ i ∈ atS Finset.univ a,
        netArrX P (fun e : Link3D M ↦ e.1) far V Finset.univ a a (walkVal p V) s i :=
    Finset.sum_congr rfl fun i _ ↦ (netArrX_link P a a p s i V).symm
  have e2 : 2 * (χ (walkVal p V) ^ 2 * linkPP P V) =
      2 * χ (walkVal p V) ^ 2 * PP P (fun e : Link3D M ↦ e.1) far V Finset.univ := by
    unfold linkPP
    ring
  rw [e, e2]
  exact h

/-- **The net arrival by the next step, at a site that is not the first site of the bond.** -/
theorem linkArrX_le_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    {a c : Site3D M} (p : List (Step M)) {i : Link3D M} (hi : i ∈ atS Finset.univ c)
    (hua : oth c i ≠ a) (s s' : Link3D M → ℝ) (hs' : ∀ k, 0 ≤ s' k)
    (hq' : ∀ k ∈ atS Finset.univ (oth c i),
      SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (hx' : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i))))))
    (V : Link3D M → SU2Group) :
    linkArrX P a c p s i V ≤
      1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          linkArrX (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) s' k V +
        linkTP (Function.update P i Bi) a c p V := by
  have h := netArrX_le_open P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (walkVal p V) hi hua s s' hs' hq' hx' Bi hB
  have e : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        linkArrX (Function.update P i (derivative (P i))) a (oth c i)
          (p ++ [(i, stB c i)]) s' k V =
      ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        netArrX (Function.update P i (derivative (P i))) (fun e : Link3D M ↦ e.1) far V
          Finset.univ a (oth c i) (walkVal p V * holL V c i) s' k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← netArrX_link, walkVal_step]
  rw [← netArrX_link, e]
  exact h

/-- **The net arrival by the next step, at the first site of the bond.** -/
theorem linkArrX_le_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    {a c : Site3D M} (p : List (Step M)) {i : Link3D M} (hi : i ∈ atS Finset.univ c)
    (hua : oth c i = a) (s s' : Link3D M → ℝ)
    (hq' : ∀ k ∈ atS Finset.univ a, SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (hx' : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i))))))
    (V : Link3D M → SU2Group) :
    linkArrX P a c p s i V ≤
      χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
          linkPP (Function.update P i (derivative (P i))) V +
        1 / 2 * ∑ k ∈ (atS Finset.univ a).erase i,
          linkArrX (Function.update P i (derivative (P i))) a a (p ++ [(i, stB c i)]) s' k V +
        linkTP (Function.update P i Bi) a c p V := by
  have h := netArrX_le_closed P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (walkVal p V) hi hua s s' hq' hx' Bi hB
  have e : ∑ k ∈ (atS Finset.univ a).erase i,
        linkArrX (Function.update P i (derivative (P i))) a a (p ++ [(i, stB c i)]) s' k V =
      ∑ k ∈ (atS Finset.univ a).erase i,
        netArrX (Function.update P i (derivative (P i))) (fun e : Link3D M ↦ e.1) far V
          Finset.univ a a (walkVal p V * holL V c i) s' k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← netArrX_link, walkVal_step]
  rw [← netArrX_link, e, walkVal_step]
  exact h

/-! ## Section 2. The four rules under the mean over the slice -/

/-- The mean of a function that is at most half a sum plus a term. -/
theorem wmean_le_half_sum_add {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    {F T : (Link3D M → SU2Group) → ℝ} (hF : Continuous F) (hT : Continuous T) {κ : Type*}
    (S : Finset κ) (L : κ → (Link3D M → SU2Group) → ℝ) (hL : ∀ k, Continuous (L k))
    (h : ∀ V, F V ≤ 1 / 2 * ∑ k ∈ S, L k V + T V) :
    wmean w Φ F ≤ 1 / 2 * ∑ k ∈ S, wmean w Φ (L k) + wmean w Φ T := by
  have cS : Continuous fun V : Link3D M → SU2Group ↦ ∑ k ∈ S, L k V :=
    continuous_finsetSum S fun k _ ↦ hL k
  have cA : Continuous fun V : Link3D M → SU2Group ↦ 1 / 2 * ∑ k ∈ S, L k V :=
    continuous_const.mul cS
  have hmono : wmean w Φ F ≤ wmean w Φ (fun V ↦ 1 / 2 * ∑ k ∈ S, L k V + T V) :=
    wmean_mono hw hw0 hΦ hΦ0 hF (cA.add hT) h
  have e1 : wmean w Φ (fun V ↦ 1 / 2 * ∑ k ∈ S, L k V + T V) =
      wmean w Φ (fun V ↦ 1 / 2 * ∑ k ∈ S, L k V) + wmean w Φ T := wmean_add hw hΦ cA hT
  have e2 : wmean w Φ (fun V ↦ 1 / 2 * ∑ k ∈ S, L k V) =
      1 / 2 * wmean w Φ (fun V ↦ ∑ k ∈ S, L k V) :=
    wmean_const_mul w Φ (fun V ↦ ∑ k ∈ S, L k V) (1 / 2)
  have e3 : wmean w Φ (fun V ↦ ∑ k ∈ S, L k V) = ∑ k ∈ S, wmean w Φ (L k) :=
    wmean_sum hw hΦ S L hL
  rw [e1, e2, e3] at hmono
  exact hmono

/-- The mean of a function that is at most a term plus half a sum plus a term. -/
theorem wmean_le_add_half_sum_add {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    {F C T : (Link3D M → SU2Group) → ℝ} (hF : Continuous F) (hC : Continuous C)
    (hT : Continuous T) {κ : Type*} (S : Finset κ) (L : κ → (Link3D M → SU2Group) → ℝ)
    (hL : ∀ k, Continuous (L k)) (h : ∀ V, F V ≤ C V + 1 / 2 * ∑ k ∈ S, L k V + T V) :
    wmean w Φ F ≤ wmean w Φ C + 1 / 2 * ∑ k ∈ S, wmean w Φ (L k) + wmean w Φ T := by
  have cS : Continuous fun V : Link3D M → SU2Group ↦ ∑ k ∈ S, L k V :=
    continuous_finsetSum S fun k _ ↦ hL k
  have cA : Continuous fun V : Link3D M → SU2Group ↦ 1 / 2 * ∑ k ∈ S, L k V :=
    continuous_const.mul cS
  have hmono : wmean w Φ F ≤ wmean w Φ (fun V ↦ C V + 1 / 2 * ∑ k ∈ S, L k V + T V) :=
    wmean_mono hw hw0 hΦ hΦ0 hF ((hC.add cA).add hT) h
  have e0 : wmean w Φ (fun V ↦ C V + 1 / 2 * ∑ k ∈ S, L k V + T V) =
      wmean w Φ (fun V ↦ C V + 1 / 2 * ∑ k ∈ S, L k V) + wmean w Φ T :=
    wmean_add hw hΦ (hC.add cA) hT
  have e1 : wmean w Φ (fun V ↦ C V + 1 / 2 * ∑ k ∈ S, L k V) =
      wmean w Φ C + wmean w Φ (fun V ↦ 1 / 2 * ∑ k ∈ S, L k V) := wmean_add hw hΦ hC cA
  have e2 : wmean w Φ (fun V ↦ 1 / 2 * ∑ k ∈ S, L k V) =
      1 / 2 * wmean w Φ (fun V ↦ ∑ k ∈ S, L k V) :=
    wmean_const_mul w Φ (fun V ↦ ∑ k ∈ S, L k V) (1 / 2)
  have e3 : wmean w Φ (fun V ↦ ∑ k ∈ S, L k V) = ∑ k ∈ S, wmean w Φ (L k) :=
    wmean_sum hw hΦ S L hL
  rw [e0, e1, e2, e3] at hmono
  exact hmono

/-- **The rule of a bond at a site that is not its first site, under the mean.** -/
theorem wmean_linkTP_open_le_arrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e)) {a c : Site3D M} (hca : c ≠ a)
    (p : List (Step M)) (s : Link3D M → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ atS Finset.univ c, SNN (P i - C (s i))) :
    4 * wmean w Φ (fun V ↦ linkTP P a c p V) ≤
      ∑ i ∈ atS Finset.univ c, wmean w Φ (fun V ↦ linkArrX P a c p s i V) := by
  have hmono : wmean w Φ (fun V ↦ 4 * linkTP P a c p V) ≤
      wmean w Φ (fun V ↦ ∑ i ∈ atS Finset.univ c, linkArrX P a c p s i V) :=
    wmean_mono hw hw0 hΦ hΦ0 (continuous_const.mul (continuous_linkTP P a c p))
      (continuous_finsetSum (atS Finset.univ c) fun i _ ↦ continuous_linkArrX P a c p s i)
      (fun V ↦ linkTP_open_le_arrX hloop P hP hca p s hs hq V)
  calc 4 * wmean w Φ (fun V ↦ linkTP P a c p V)
      = wmean w Φ (fun V ↦ 4 * linkTP P a c p V) :=
        (wmean_const_mul w Φ (fun V ↦ linkTP P a c p V) 4).symm
    _ ≤ wmean w Φ (fun V ↦ ∑ i ∈ atS Finset.univ c, linkArrX P a c p s i V) := hmono
    _ = ∑ i ∈ atS Finset.univ c, wmean w Φ (fun V ↦ linkArrX P a c p s i V) :=
        wmean_sum hw hΦ (atS Finset.univ c) (fun i V ↦ linkArrX P a c p s i V)
          fun i ↦ continuous_linkArrX P a c p s i

/-- **The rule of a bond at its first site, under the mean.** -/
theorem wmean_linkTP_closed_le_arrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e)) (a : Site3D M) (p : List (Step M))
    (s : Link3D M → ℝ) (hq : ∀ i ∈ atS Finset.univ a, SNN (P i - C (s i))) :
    4 * wmean w Φ (fun V ↦ linkTP P a a p V) ≤
      2 * wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) +
        ∑ i ∈ atS Finset.univ a, wmean w Φ (fun V ↦ linkArrX P a a p s i V) := by
  have cA : Continuous fun V : Link3D M → SU2Group ↦
      2 * (χ (walkVal p V) ^ 2 * linkPP P V) := continuous_const.mul (continuous_sq_linkPP P p)
  have cB : Continuous fun V : Link3D M → SU2Group ↦
      ∑ i ∈ atS Finset.univ a, linkArrX P a a p s i V :=
    continuous_finsetSum (atS Finset.univ a) fun i _ ↦ continuous_linkArrX P a a p s i
  have hmono : wmean w Φ (fun V ↦ 4 * linkTP P a a p V) ≤
      wmean w Φ (fun V ↦ 2 * (χ (walkVal p V) ^ 2 * linkPP P V) +
        ∑ i ∈ atS Finset.univ a, linkArrX P a a p s i V) :=
    wmean_mono hw hw0 hΦ hΦ0 (continuous_const.mul (continuous_linkTP P a a p)) (cA.add cB)
      (fun V ↦ linkTP_closed_le_arrX hloop P hP a p s hq V)
  have e0 : wmean w Φ (fun V ↦ 4 * linkTP P a a p V) =
      4 * wmean w Φ (fun V ↦ linkTP P a a p V) :=
    wmean_const_mul w Φ (fun V ↦ linkTP P a a p V) 4
  have e1 : wmean w Φ (fun V ↦ 2 * (χ (walkVal p V) ^ 2 * linkPP P V) +
        ∑ i ∈ atS Finset.univ a, linkArrX P a a p s i V) =
      wmean w Φ (fun V ↦ 2 * (χ (walkVal p V) ^ 2 * linkPP P V)) +
        wmean w Φ (fun V ↦ ∑ i ∈ atS Finset.univ a, linkArrX P a a p s i V) :=
    wmean_add hw hΦ cA cB
  have e2 : wmean w Φ (fun V ↦ 2 * (χ (walkVal p V) ^ 2 * linkPP P V)) =
      2 * wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) :=
    wmean_const_mul w Φ (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) 2
  have e3 : wmean w Φ (fun V ↦ ∑ i ∈ atS Finset.univ a, linkArrX P a a p s i V) =
      ∑ i ∈ atS Finset.univ a, wmean w Φ (fun V ↦ linkArrX P a a p s i V) :=
    wmean_sum hw hΦ (atS Finset.univ a) (fun i V ↦ linkArrX P a a p s i V)
      fun i ↦ continuous_linkArrX P a a p s i
  rw [e0, e1, e2, e3] at hmono
  exact hmono

/-- **The net arrival by the next step under the mean, at a site that is not the first site of
the bond.** -/
theorem wmean_linkArrX_le_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e)) {a c : Site3D M} (p : List (Step M))
    {i : Link3D M} (hi : i ∈ atS Finset.univ c) (hua : oth c i ≠ a)
    (s s' : Link3D M → ℝ) (hs' : ∀ k, 0 ≤ s' k)
    (hq' : ∀ k ∈ atS Finset.univ (oth c i),
      SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (hx' : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i)))))) :
    wmean w Φ (fun V ↦ linkArrX P a c p s i V) ≤
      1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          wmean w Φ (fun V ↦ linkArrX (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) s' k V) +
        wmean w Φ (fun V ↦ linkTP (Function.update P i Bi) a c p V) := by
  exact wmean_le_half_sum_add hw hw0 hΦ hΦ0 (continuous_linkArrX P a c p s i)
    (continuous_linkTP (Function.update P i Bi) a c p) ((atS Finset.univ (oth c i)).erase i)
    (fun k V ↦ linkArrX (Function.update P i (derivative (P i))) a (oth c i)
      (p ++ [(i, stB c i)]) s' k V)
    (fun k ↦ continuous_linkArrX _ _ _ _ _ k)
    (fun V ↦ linkArrX_le_open hloop P hP p hi hua s s' hs' hq' hx' Bi hB V)

/-- **The net arrival by the next step under the mean, at the first site of the bond.** -/
theorem wmean_linkArrX_le_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e)) {a c : Site3D M} (p : List (Step M))
    {i : Link3D M} (hi : i ∈ atS Finset.univ c) (hua : oth c i = a)
    (s s' : Link3D M → ℝ)
    (hq' : ∀ k ∈ atS Finset.univ a, SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (hx' : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i)))))) :
    wmean w Φ (fun V ↦ linkArrX P a c p s i V) ≤
      wmean w Φ (fun V ↦ χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
          linkPP (Function.update P i (derivative (P i))) V) +
        1 / 2 * ∑ k ∈ (atS Finset.univ a).erase i,
          wmean w Φ (fun V ↦ linkArrX (Function.update P i (derivative (P i))) a a
            (p ++ [(i, stB c i)]) s' k V) +
        wmean w Φ (fun V ↦ linkTP (Function.update P i Bi) a c p V) := by
  exact wmean_le_add_half_sum_add hw hw0 hΦ hΦ0 (continuous_linkArrX P a c p s i)
    (continuous_sq_linkPP (Function.update P i (derivative (P i))) (p ++ [(i, stB c i)]))
    (continuous_linkTP (Function.update P i Bi) a c p) ((atS Finset.univ a).erase i)
    (fun k V ↦ linkArrX (Function.update P i (derivative (P i))) a a
      (p ++ [(i, stB c i)]) s' k V)
    (fun k ↦ continuous_linkArrX _ _ _ _ _ k)
    (fun V ↦ linkArrX_le_closed hloop P hP p hi hua s s' hq' hx' Bi hB V)

end

end Aperanton.NetArrivalThroughTheLinks4D
