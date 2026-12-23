/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RuleOfABondOfSU2ThroughASeaOfSumsOfSpinCharactersWithNoStepBack4D

/-!
# The net arrival of a bond of SU(2) with the whole term of `X`, at every step of its walk

Namespace `Aperanton.NetArrivalWithTheWholeTermOfX4D`.

A family of bonds carries at every index `i` a polynomial `P i` that is a sum of the polynomials
of the spins with coefficients that are not negative; `TP` is the integral over the gauge
members of a bond times the factors of the family (roots 2100, 2112).

* `TP_update_sub`: `TP` with a difference at one index is the difference of the two integrals.
* `netArrX P src dst W B a c W0 s i`: THE NET ARRIVAL WITH THE WHOLE TERM OF `X`, of the bond
  through the index `i` from the site `c`: twice `TP` with `(P i)'` at `i` and the bond gone on
  along `i`, less `TP` with `X (P i)' − (P i − s i)` at `i` and the bond before the step.
* `four_TP_le_sum_netArrX`, `four_TP_closed_le_sum_netArrX`: THE RULE OF A BOND AT A SITE.
  `4 · TP B a c W0` is at most the sum over the indices `i` at `c` of the net arrivals through
  `i` (plus `2 χ(W0)² · PP` where the bond ends at its first site), with constants `s i ≥ 0`
  such that `P i − s i` is in the cone.
* `netArrX_le_open`, `netArrX_le_closed`: THE NET ARRIVAL BY THE NEXT STEP. The net arrival
  through `i` at the site `u` is at most half the sum over the indices `k ≠ i` at `u` of the net
  arrivals through `k` of the family with `(P i)'` at `i` (plus `χ² · PP` where `u` is the first
  site of the bond), plus `TP` with `B` at `i` and the bond back before the step, for every `B`
  such that `B − ((P i)'' − X (P i)' + (P i − s i))` is in the cone.

Root 2172 holds the net arrival with a constant `σ` in the place of `X (P i)' − (P i − s i)`;
there the step straight back holds `(P i)'' − σ`. Here it holds `(P i)'' − X (P i)' + P i − s i`:
for `P i = S₂` it is `−S₂`, for `P i = S₃` it is `2 X − 2 S₃`, for `P i = S₄` it is
`4 + 6 S₂ − 3 S₄`.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.NetArrivalWithTheWholeTermOfX4D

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

/-- `TP` with a difference at one index is the difference of the two integrals. -/
theorem TP_update_sub {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (Q₁ Q₂ : ℝ[X]) (a c : Site3D M) (W0 : SU2Group) :
    TP (Function.update P i (Q₁ - Q₂)) src dst W B a c W0 =
      TP (Function.update P i Q₁) src dst W B a c W0 -
        TP (Function.update P i Q₂) src dst W B a c W0 := by
  have e : Q₁ - Q₂ + Q₂ = Q₁ := by ring
  have h := TP_update_add P src dst W hi (Q₁ - Q₂) Q₂ a c W0
  rw [e] at h
  linarith

/-- **The net arrival with the whole term of `X`** of a bond through the index `i` from the site
`c`: twice the integral with `(P i)'` at `i` and the bond gone on along `i`, less the integral
with `X (P i)' − (P i − s i)` at `i` and the bond before the step. -/
def netArrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a c : Site3D M)
    (W0 : SU2Group) (s : ι → ℝ) (i : ι) : ℝ :=
  2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) -
    TP (Function.update P i (X * derivative (P i) - (P i - C (s i)))) src dst W B a c W0

/-- The term with `X (P i)' − (P i − s i)` at an index is a difference of two integrals. -/
theorem TP_whole_term {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (a c : Site3D M) (W0 : SU2Group) (s : ι → ℝ) (S : Finset ι) (hS : S ⊆ B) :
    ∑ i ∈ S, TP (Function.update P i (X * derivative (P i) - (P i - C (s i)))) src dst W B a c
        W0 =
      ∑ i ∈ S, TP (Function.update P i (X * derivative (P i))) src dst W B a c W0 -
        ∑ i ∈ S, TP (Function.update P i (P i - C (s i))) src dst W B a c W0 := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ TP_update_sub P src dst W (hS hi) _ _ a c W0

/-- **The rule of a bond at a site that is not its first site.** -/
theorem four_TP_le_sum_netArrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M} (hca : c ≠ a)
    (W0 : SU2Group) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ atF src dst B c, SNN (P i - C (s i))) :
    4 * TP P src dst W B a c W0 ≤
      ∑ i ∈ atF src dst B c, netArrX P src dst W B a c W0 s i := by
  have h := TP_open P src dst W hne hca W0
  have hF := TP_le_sum_parts P src dst W hne hP hca W0 s hs hq
  have hw := TP_whole_term P src dst W a c W0 s (atF src dst B c)
    (fun i hi ↦ (Finset.mem_filter.mp hi).1)
  unfold netArrX
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  linarith

/-- **The rule of a bond at its first site.** -/
theorem four_TP_closed_le_sum_netArrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) (a : Site3D M)
    (W0 : SU2Group) (s : ι → ℝ)
    (hq : ∀ i ∈ atF src dst B a, SNN (P i - C (s i))) :
    4 * TP P src dst W B a a W0 ≤
      2 * χ W0 ^ 2 * PP P src dst W B +
        ∑ i ∈ atF src dst B a, netArrX P src dst W B a a W0 s i := by
  have h := TP_closed P src dst W hne a W0
  have hw := TP_whole_term P src dst W a a W0 s (atF src dst B a)
    (fun i hi ↦ (Finset.mem_filter.mp hi).1)
  have hC : 0 ≤ ∑ i ∈ atF src dst B a,
      TP (Function.update P i (P i - C (s i))) src dst W B a a W0 :=
    Finset.sum_nonneg fun i hi ↦
      TP_nonneg_snn _ src dst W B (snn_update hP i (hq i hi)) a a W0
  unfold netArrX
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  linarith

/-! ## Section 2. The net arrival by the next step -/

/-- **The net arrival by the next step, at a site that is not the first site of the bond.** -/
theorem netArrX_le_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M}
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (hua : othF src dst c i ≠ a)
    (s s' : ι → ℝ) (hs' : ∀ k, 0 ≤ s' k)
    (hq' : ∀ k ∈ atF src dst B (othF src dst c i),
      SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (hx' : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i)))))) :
    netArrX P src dst W B a c W0 s i ≤
      1 / 2 * ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
          netArrX (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
            (W0 * holF src W c i) s' k +
        TP (Function.update P i Bi) src dst W B a c W0 := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hat : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
  have hneI : src i ≠ dst i := hne i hiB
  have hiu : i ∈ atF src dst B (othF src dst c i) := mem_atF_othF src dst hi
  have hP' : ∀ k ∈ B, SNN ((Function.update P i (derivative (P i))) k) :=
    snn_update hP i (hP i hiB).deriv_mem
  have hA := four_TP_le_sum_netArrX (Function.update P i (derivative (P i))) src dst W hne hP'
    hua (W0 * holF src W c i) s' hs' hq'
  rw [← Finset.add_sum_erase _ _ hiu] at hA
  have hI : netArrX (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) s' i =
      2 * TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 -
        TP (Function.update P i
            (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
          src dst W B a (othF src dst c i) (W0 * holF src W c i) := by
    unfold netArrX
    rw [Function.update_self, Function.update_idem, Function.update_idem,
      othF_othF src dst hneI hat, holF_othF src dst W hneI, mul_inv_cancel_right]
  have hD : 0 ≤ TP (Function.update P i
      (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
      src dst W B a (othF src dst c i) (W0 * holF src W c i) :=
    TP_nonneg_snn _ src dst W B (snn_update hP i hx') a _ _
  have hsub := TP_update_sub P src dst W hiB (derivative (derivative (P i)))
    (X * derivative (P i) - (P i - C (s i))) a c W0
  have hmono := TP_update_mono P src dst W hP hiB hB a c W0
  have hN : netArrX P src dst W B a c W0 s i =
      2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) -
        TP (Function.update P i (X * derivative (P i) - (P i - C (s i)))) src dst W B a c
          W0 := rfl
  rw [hI] at hA
  rw [hN]
  linarith

/-- **The net arrival by the next step, at the first site of the bond.** -/
theorem netArrX_le_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M}
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (hua : othF src dst c i = a)
    (s s' : ι → ℝ)
    (hq' : ∀ k ∈ atF src dst B a, SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (hx' : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i)))))) :
    netArrX P src dst W B a c W0 s i ≤
      χ (W0 * holF src W c i) ^ 2 *
          PP (Function.update P i (derivative (P i))) src dst W B +
        1 / 2 * ∑ k ∈ (atF src dst B a).erase i,
          netArrX (Function.update P i (derivative (P i))) src dst W B a a
            (W0 * holF src W c i) s' k +
        TP (Function.update P i Bi) src dst W B a c W0 := by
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
  have hA := four_TP_closed_le_sum_netArrX (Function.update P i (derivative (P i))) src dst W
    hne hP' a (W0 * holF src W c i) s' hq'
  rw [← Finset.add_sum_erase _ _ hiu] at hA
  have hI : netArrX (Function.update P i (derivative (P i))) src dst W B a a
      (W0 * holF src W c i) s' i =
      2 * TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 -
        TP (Function.update P i
            (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
          src dst W B a a (W0 * holF src W c i) := by
    unfold netArrX
    rw [Function.update_self, Function.update_idem, Function.update_idem, ho, hh,
      mul_inv_cancel_right]
  have hD : 0 ≤ TP (Function.update P i
      (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
      src dst W B a a (W0 * holF src W c i) :=
    TP_nonneg_snn _ src dst W B (snn_update hP i hx') a _ _
  have hsub := TP_update_sub P src dst W hiB (derivative (derivative (P i)))
    (X * derivative (P i) - (P i - C (s i))) a c W0
  have hmono := TP_update_mono P src dst W hP hiB hB a c W0
  have hN : netArrX P src dst W B a c W0 s i =
      2 * TP (Function.update P i (derivative (P i))) src dst W B a a
          (W0 * holF src W c i) -
        TP (Function.update P i (X * derivative (P i) - (P i - C (s i)))) src dst W B a c
          W0 := by
    unfold netArrX
    rw [hua]
  rw [hI] at hA
  rw [hN]
  linarith

end

end Aperanton.NetArrivalWithTheWholeTermOfX4D
