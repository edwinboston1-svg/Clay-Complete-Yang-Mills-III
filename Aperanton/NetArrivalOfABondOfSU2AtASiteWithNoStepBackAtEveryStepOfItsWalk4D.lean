/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RuleOfABondOfSU2ThroughASeaOfSumsOfSpinCharactersWithNoStepBack4D

/-!
# The net arrival of a bond of SU(2) at a site, with no step back at every step of its walk

Namespace `Aperanton.NetArrivalOfABond4D`.

A family of bonds carries at every index `i` a polynomial `P i` that is a sum of the polynomials
of the spins with coefficients that are not negative; `TP` is the integral over the gauge
members of a bond times the factors of the family (roots 2100, 2112).

* `netArr P src dst W B a c W0 σ i`: THE NET ARRIVAL of the bond through the index `i` from the
  site `c`: twice `TP` with `(P i)'` at `i` and the bond gone on along `i`, less `σ` times `TP`
  with `1` at `i` and the bond before the step.
* `four_TP_le_sum_netArr`, `four_TP_closed_le_sum_netArr`: THE RULE OF A BOND AT A SITE.
  `4 · TP B a c W0` is at most the sum over the indices `i` at `c` of the net arrivals through
  `i` (plus `2 χ(W0)² · PP` where the bond ends at its first site), with constants `s i ≥ 0`,
  `σ i` such that `P i − s i` and `X (P i)' − (P i − s i) − σ i` are in the cone.
* `netArr_le_open`, `netArr_le_closed`: THE NET ARRIVAL BY THE NEXT STEP. The net arrival
  through `i` at the site `u` is at most half the sum over the indices `k ≠ i` at `u` of the net
  arrivals through `k` of the family with `(P i)'` at `i` (plus `χ² · PP` where `u` is the first
  site of the bond), plus `TP` with `(P i)'' − σ` at `i` and the bond back before the step. The
  step straight back along `i` holds `(P i)'' − σ` only: for `P i = X² − 1` and `σ = 2` it is
  zero, for `P i = 1 + c X` it is zero.

The rule of root 2112 (`TP_open_le2`) takes the step back out of one step; here the next step of
every arrival is again a sum over the indices other than the one just passed.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.NetArrivalOfABond4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BondThroughASeaOfSpinCharacters4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The net arrival and the rule of a bond at a site -/

/-- **The net arrival** of a bond through the index `i` from the site `c`: twice the integral
with `(P i)'` at `i` and the bond gone on along `i`, less `σ` times the integral with `1` at `i`
and the bond before the step. -/
def netArr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a c : Site3D M)
    (W0 : SU2Group) (σ : ℝ) (i : ι) : ℝ :=
  2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) -
    σ * TP (Function.update P i 1) src dst W B a c W0

/-- **The rule of a bond at a site that is not its first site.** -/
theorem four_TP_le_sum_netArr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M} (hca : c ≠ a)
    (W0 : SU2Group) (s σ : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ atF src dst B c, SNN (P i - C (s i)))
    (hρ : ∀ i ∈ atF src dst B c,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    4 * TP P src dst W B a c W0 ≤
      ∑ i ∈ atF src dst B c, netArr P src dst W B a c W0 (σ i) i := by
  have h := TP_open P src dst W hne hca W0
  have hF := TP_le_sum_parts P src dst W hne hP hca W0 s hs hq
  have hA : ∑ i ∈ atF src dst B c,
      (TP (Function.update P i (P i - C (s i))) src dst W B a c W0 +
        σ i * TP (Function.update P i 1) src dst W B a c W0) ≤
      ∑ i ∈ atF src dst B c,
        TP (Function.update P i (X * derivative (P i))) src dst W B a c W0 :=
    Finset.sum_le_sum fun i hi ↦
      TP_X_derivative_ge P src dst W hP a c W0 s σ (Finset.mem_filter.mp hi).1 (hρ i hi)
  unfold netArr
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib] at hA
  linarith

/-- **The rule of a bond at its first site.** -/
theorem four_TP_closed_le_sum_netArr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) (a : Site3D M)
    (W0 : SU2Group) (s σ : ι → ℝ)
    (hq : ∀ i ∈ atF src dst B a, SNN (P i - C (s i)))
    (hρ : ∀ i ∈ atF src dst B a,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    4 * TP P src dst W B a a W0 ≤
      2 * χ W0 ^ 2 * PP P src dst W B +
        ∑ i ∈ atF src dst B a, netArr P src dst W B a a W0 (σ i) i := by
  have h := TP_closed P src dst W hne a W0
  have hA : ∑ i ∈ atF src dst B a,
      (TP (Function.update P i (P i - C (s i))) src dst W B a a W0 +
        σ i * TP (Function.update P i 1) src dst W B a a W0) ≤
      ∑ i ∈ atF src dst B a,
        TP (Function.update P i (X * derivative (P i))) src dst W B a a W0 :=
    Finset.sum_le_sum fun i hi ↦
      TP_X_derivative_ge P src dst W hP a a W0 s σ (Finset.mem_filter.mp hi).1 (hρ i hi)
  have hC : 0 ≤ ∑ i ∈ atF src dst B a,
      TP (Function.update P i (P i - C (s i))) src dst W B a a W0 :=
    Finset.sum_nonneg fun i hi ↦
      TP_nonneg_snn _ src dst W B (snn_update hP i (hq i hi)) a a W0
  unfold netArr
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib] at hA
  linarith

/-! ## Section 2. The net arrival by the next step -/

/-- The integral with the second derivative at `i` is the integral with the second derivative
less `σ` plus `σ` times the integral with `1`. -/
theorem TP_second_derivative_split {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    {i : ι} (hiB : i ∈ B) (σ : ℝ) (a c : Site3D M) (W0 : SU2Group) :
    TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 =
      TP (Function.update P i (derivative (derivative (P i)) - C σ)) src dst W B a c W0 +
        σ * TP (Function.update P i 1) src dst W B a c W0 := by
  have e : derivative (derivative (P i)) =
      (derivative (derivative (P i)) - C σ) + C σ * 1 := by ring
  have h1 := TP_update_add P src dst W hiB (derivative (derivative (P i)) - C σ) (C σ * 1)
    a c W0
  have h2 := TP_update_smul P src dst W hiB σ 1 a c W0
  rw [← e] at h1
  rw [h1, h2]

/-- **The net arrival by the next step, at a site that is not the first site of the bond.** -/
theorem netArr_le_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M}
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (hua : othF src dst c i ≠ a)
    (σi : ℝ) (s' σ' : ι → ℝ) (hs' : ∀ k, 0 ≤ s' k) (hσi' : 0 ≤ σ' i)
    (hq' : ∀ k ∈ atF src dst B (othF src dst c i),
      SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (hρ' : ∀ k ∈ atF src dst B (othF src dst c i),
      SNN (X * derivative (Function.update P i (derivative (P i)) k) -
        (Function.update P i (derivative (P i)) k - C (s' k)) - C (σ' k))) :
    netArr P src dst W B a c W0 σi i ≤
      1 / 2 * ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
          netArr (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
            (W0 * holF src W c i) (σ' k) k +
        TP (Function.update P i (derivative (derivative (P i)) - C σi)) src dst W B a c W0 := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hat : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
  have hneI : src i ≠ dst i := hne i hiB
  have hiu : i ∈ atF src dst B (othF src dst c i) := mem_atF_othF src dst hi
  have hP' : ∀ k ∈ B, SNN ((Function.update P i (derivative (P i))) k) :=
    snn_update hP i (hP i hiB).deriv_mem
  have hA := four_TP_le_sum_netArr (Function.update P i (derivative (P i))) src dst W hne hP'
    hua (W0 * holF src W c i) s' σ' hs' hq' hρ'
  rw [← Finset.add_sum_erase _ _ hiu] at hA
  have hI : netArr (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) (σ' i) i =
      2 * TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 -
        σ' i * TP (Function.update P i 1) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) := by
    unfold netArr
    rw [Function.update_self, Function.update_idem, Function.update_idem,
      othF_othF src dst hneI hat, holF_othF src dst W hneI, mul_inv_cancel_right]
  have h1 : 0 ≤ TP (Function.update P i 1) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) :=
    TP_nonneg_snn _ src dst W B (snn_update hP i SNN.one_mem) a _ _
  have hsplit := TP_second_derivative_split P src dst W hiB σi a c W0
  have hN : netArr P src dst W B a c W0 σi i =
      2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) -
        σi * TP (Function.update P i 1) src dst W B a c W0 := rfl
  rw [hI] at hA
  rw [hN]
  nlinarith [mul_nonneg hσi' h1]

/-- **The net arrival by the next step, at the first site of the bond.** -/
theorem netArr_le_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M}
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (hua : othF src dst c i = a)
    (σi : ℝ) (s' σ' : ι → ℝ) (hσi' : 0 ≤ σ' i)
    (hq' : ∀ k ∈ atF src dst B a, SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (hρ' : ∀ k ∈ atF src dst B a,
      SNN (X * derivative (Function.update P i (derivative (P i)) k) -
        (Function.update P i (derivative (P i)) k - C (s' k)) - C (σ' k))) :
    netArr P src dst W B a c W0 σi i ≤
      χ (W0 * holF src W c i) ^ 2 *
          PP (Function.update P i (derivative (P i))) src dst W B +
        1 / 2 * ∑ k ∈ (atF src dst B a).erase i,
          netArr (Function.update P i (derivative (P i))) src dst W B a a
            (W0 * holF src W c i) (σ' k) k +
        TP (Function.update P i (derivative (derivative (P i)) - C σi)) src dst W B a c W0 := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hat : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
  have hneI : src i ≠ dst i := hne i hiB
  have hiu : i ∈ atF src dst B a := by
    have h := mem_atF_othF src dst hi
    rw [hua] at h
    exact h
  have ho : othF src dst a i = c := by
    have h := othF_othF src dst hneI hat
    rw [hua] at h
    exact h
  have hh : holF src W a i = (holF src W c i)⁻¹ := by
    have h := holF_othF src dst W (c := c) hneI
    rw [hua] at h
    exact h
  have hP' : ∀ k ∈ B, SNN ((Function.update P i (derivative (P i))) k) :=
    snn_update hP i (hP i hiB).deriv_mem
  have hA := four_TP_closed_le_sum_netArr (Function.update P i (derivative (P i))) src dst W
    hne hP' a (W0 * holF src W c i) s' σ' hq' hρ'
  rw [← Finset.add_sum_erase _ _ hiu] at hA
  have hI : netArr (Function.update P i (derivative (P i))) src dst W B a a
      (W0 * holF src W c i) (σ' i) i =
      2 * TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 -
        σ' i * TP (Function.update P i 1) src dst W B a a (W0 * holF src W c i) := by
    unfold netArr
    rw [Function.update_self, Function.update_idem, Function.update_idem, ho, hh,
      mul_inv_cancel_right]
  have h1 : 0 ≤ TP (Function.update P i 1) src dst W B a a (W0 * holF src W c i) :=
    TP_nonneg_snn _ src dst W B (snn_update hP i SNN.one_mem) a _ _
  have hsplit := TP_second_derivative_split P src dst W hiB σi a c W0
  have hN : netArr P src dst W B a c W0 σi i =
      2 * TP (Function.update P i (derivative (P i))) src dst W B a a
          (W0 * holF src W c i) -
        σi * TP (Function.update P i 1) src dst W B a c W0 := by
    unfold netArr
    rw [hua]
  rw [hI] at hA
  rw [hN]
  nlinarith [mul_nonneg hσi' h1]

end

end Aperanton.NetArrivalOfABond4D
