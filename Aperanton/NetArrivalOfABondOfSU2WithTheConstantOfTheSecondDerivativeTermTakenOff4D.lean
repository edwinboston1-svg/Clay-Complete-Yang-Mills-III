/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NetArrivalOfABondThroughTheLinksOfASliceOfSU2AgainstTheWeightOfTheSlice4D

/-!
# The net arrival of a bond of SU(2), with the constant of the term of the second derivative
taken off the member that goes on

Namespace `Aperanton.NetArrivalWithTheConstantTakenOff4D`.

A family of bonds carries at every index a polynomial that is a sum of the polynomials of the
spins with coefficients that are not negative; `TP` is the integral over the gauge members of
the factors of the family with one more bond, and `netArrX P … a c W0 s i` the net arrival of
the bond through the index `i` from the site `c` (root 2199). Root 2199 holds
`netArrX_le_open`, `netArrX_le_closed`: the net arrival is at most half the sum of the net
arrivals of the next step, in the family with `(P i)'` at `i`, plus the bond before the step
with a member `B i ≥ (P i)'' − (X (P i)' − (P i − s i))` at `i`. Their proofs drop the
integral with `X (P i)'' − ((P i)' − s' i)` at `i` and the bond gone on.

* `sum_netArrX_open_eq`, `sum_netArrX_closed_eq`: the sum over the indices at a site of the net
  arrivals, exactly: `3 TP + Σ TP[(P i − s i) at i]` at a site that is not the first site of
  the bond, `4 TP − 2 χ(W0)² PP + Σ TP[(P i − s i) at i]` at its first site.
* `TP_update_split`, `netArrX_update_split`, `PP_update_split`: the member of an index other
  than the one of the step, as `(m − r) + r · 1`.
* `netArrX_le_open_low`, `netArrX_le_closed_low`: THE STATEMENTS FOR A FAMILY. If
  `X (P i)'' − ((P i)' − s' i) − d0` is in the cone, `ρ ≤ s' i` and `4 ρ ≤ d0`, the net
  arrival through `i` is at most half the sum of the net arrivals of the next step in the
  family with `(P i)' − ρ` at `i` (at the first site of the bond: plus `χ² PP` of that family),
  plus the bond before the step with `B i` at `i`. With `ρ = 0` these are the statements of
  root 2199.
* `linkArrX_le_open_low`, `linkArrX_le_closed_low`: the same for the links of the slice at a
  field (`linkArrX` of root 2204).

For the weight cut at the spin three, `W = Σ c_m S_m`: `X W'' − (W' − q_0)` has the constant
`6 c_3 + 16 c_5`, so the member that goes on may be taken as `W' − ρ` for every
`ρ ≤ (6 c_3 + 16 c_5) / 4`; the constant of `W'` is `c_1 + c_3 + c_5`.

The field it works towards: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278), in the form by sources of
`su2_first_rung_from_tenth_of_spin_one_sea_sources` (root 2225): there the links other than the
source carry the weight cut at the spin three, whose members are not members with no term of
the step straight back (root 2254).

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.NetArrivalWithTheConstantTakenOff4D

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
open Aperanton.StartOfTheLinesOfALink4D (PP_update_add PP_update_smul)
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.NetArrivalWithTheWholeTermOfX4D
open Aperanton.NetArrivalThroughTheLinks4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The sum of the net arrivals at a site, exactly -/

/-- **The sum of the net arrivals at a site that is not the first site of the bond.** -/
theorem sum_netArrX_open_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {a c : Site3D M} (hca : c ≠ a) (W0 : SU2Group)
    (s : ι → ℝ) :
    ∑ i ∈ atF src dst B c, netArrX P src dst W B a c W0 s i =
      3 * TP P src dst W B a c W0 +
        ∑ i ∈ atF src dst B c,
          TP (Function.update P i (P i - C (s i))) src dst W B a c W0 := by
  have h := TP_open P src dst W hne hca W0
  have hw := TP_whole_term P src dst W a c W0 s (atF src dst B c)
    (fun i hi ↦ (Finset.mem_filter.mp hi).1)
  unfold netArrX
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  linarith

/-- **The sum of the net arrivals at the first site of the bond.** -/
theorem sum_netArrX_closed_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (a : Site3D M) (W0 : SU2Group) (s : ι → ℝ) :
    ∑ i ∈ atF src dst B a, netArrX P src dst W B a a W0 s i =
      4 * TP P src dst W B a a W0 - 2 * χ W0 ^ 2 * PP P src dst W B +
        ∑ i ∈ atF src dst B a,
          TP (Function.update P i (P i - C (s i))) src dst W B a a W0 := by
  have h := TP_closed P src dst W hne a W0
  have hw := TP_whole_term P src dst W a a W0 s (atF src dst B a)
    (fun i hi ↦ (Finset.mem_filter.mp hi).1)
  unfold netArrX
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  linarith

/-! ## Section 2. The member of another index as a sum -/

/-- `TP` with the member `m` at `i` and `R` at another index `k`: the member `m − r` and `r`
times the member `1`. -/
theorem TP_update_split {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i k : ι}
    (hiB : i ∈ B) (hki : k ≠ i) (m R : ℝ[X]) (r : ℝ) (a c : Site3D M) (W0 : SU2Group) :
    TP (Function.update (Function.update P i m) k R) src dst W B a c W0 =
      TP (Function.update (Function.update P i (m - C r)) k R) src dst W B a c W0 +
        r * TP (Function.update (Function.update P i 1) k R) src dst W B a c W0 := by
  have hik : i ≠ k := fun h ↦ hki h.symm
  have e : m - C r + C r * 1 = m := by ring
  have h1 := TP_update_add (Function.update P k R) src dst W hiB (m - C r) (C r * 1) a c W0
  have h2 := TP_update_smul (Function.update P k R) src dst W hiB r 1 a c W0
  rw [e] at h1
  rw [Function.update_comm hik, Function.update_comm hik, Function.update_comm hik]
  linarith

/-- The net arrival through `k` with the member `m` at another index `i`. -/
theorem netArrX_update_split {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i k : ι}
    (hiB : i ∈ B) (hki : k ≠ i) (m : ℝ[X]) (r : ℝ) (a c : Site3D M) (W0 : SU2Group)
    (s : ι → ℝ) :
    netArrX (Function.update P i m) src dst W B a c W0 s k =
      netArrX (Function.update P i (m - C r)) src dst W B a c W0 s k +
        r * netArrX (Function.update P i 1) src dst W B a c W0 s k := by
  unfold netArrX
  rw [Function.update_of_ne hki, Function.update_of_ne hki, Function.update_of_ne hki,
    TP_update_split P src dst W hiB hki m (derivative (P k)) r,
    TP_update_split P src dst W hiB hki m (X * derivative (P k) - (P k - C (s k))) r]
  ring

/-- `PP` with the member `m` at `i`: the member `m − r` and `r` times the member `1`. -/
theorem PP_update_split {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hiB : i ∈ B) (m : ℝ[X]) (r : ℝ) :
    PP (Function.update P i m) src dst W B =
      PP (Function.update P i (m - C r)) src dst W B +
        r * PP (Function.update P i 1) src dst W B := by
  have e : m - C r + C r * 1 = m := by ring
  have h1 := PP_update_add P src dst W hiB (m - C r) (C r * 1)
  have h2 := PP_update_smul P src dst W hiB r 1
  rw [e] at h1
  linarith

/-- The net arrival through an index that carries `1`, with the constant `1`, is zero. -/
theorem netArrX_one_self {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hiB : i ∈ B) (hPi : P i = 1) (s : ι → ℝ) (hsi : s i = 1) (a c : Site3D M)
    (W0 : SU2Group) : netArrX P src dst W B a c W0 s i = 0 := by
  unfold netArrX
  rw [hPi, hsi, derivative_one, mul_zero, C_1, sub_self, sub_self,
    TP_update_zero P src dst W hiB, TP_update_zero P src dst W hiB]
  ring

/-- The net arrival through `k` reads the constants at `k` only. -/
theorem netArrX_congr_s {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι)
    (a c : Site3D M) (W0 : SU2Group) {s t : ι → ℝ} {k : ι} (h : s k = t k) :
    netArrX P src dst W B a c W0 s k = netArrX P src dst W B a c W0 t k := by
  unfold netArrX
  rw [h]

/-! ## Section 3. The net arrival by the next step, with the constant taken off -/

/-- **The net arrival by the next step, at a site that is not the first site of the bond, with
the constant `ρ` taken off the member that goes on.** -/
theorem netArrX_le_open_low {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M}
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (hua : othF src dst c i ≠ a)
    (s s' : ι → ℝ) (hs' : ∀ k, 0 ≤ s' k)
    (hq' : ∀ k ∈ atF src dst B (othF src dst c i),
      SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i))))))
    (ρ d0 : ℝ) (hρq : ρ ≤ s' i) (hρd : 4 * ρ ≤ d0)
    (hD0 : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0)) :
    netArrX P src dst W B a c W0 s i ≤
      1 / 2 * ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
          netArrX (Function.update P i (derivative (P i) - C ρ)) src dst W B a
            (othF src dst c i) (W0 * holF src W c i) s' k +
        TP (Function.update P i Bi) src dst W B a c W0 := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hat : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
  have hneI : src i ≠ dst i := hne i hiB
  have hiu : i ∈ atF src dst B (othF src dst c i) := mem_atF_othF src dst hi
  have hSB : (atF src dst B (othF src dst c i)).erase i ⊆ B := fun k hk ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).1
  have hFk : ∀ k ∈ (atF src dst B (othF src dst c i)).erase i,
      (Function.update P i (derivative (P i))) k = P k := fun k hk ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  have hqk : ∀ k ∈ (atF src dst B (othF src dst c i)).erase i, SNN (P k - C (s' k)) := by
    intro k hk
    have h := hq' k (Finset.mem_of_mem_erase hk)
    rw [hFk k hk] at h
    exact h
  have hqi : SNN (derivative (P i) - C (s' i)) := by
    have h := hq' i hiu
    rw [Function.update_self] at h
    exact h
  -- the rule at the next site, exactly, for the family with `(P i)'` at `i`
  have hS := sum_netArrX_open_eq (Function.update P i (derivative (P i))) src dst W hne hua
    (W0 * holF src W c i) s'
  rw [← Finset.add_sum_erase _ _ hiu, ← Finset.add_sum_erase _ _ hiu] at hS
  have hI : netArrX (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) s' i =
      2 * TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 -
        TP (Function.update P i
            (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
          src dst W B a (othF src dst c i) (W0 * holF src W c i) := by
    unfold netArrX
    rw [Function.update_self, Function.update_idem, Function.update_idem,
      othF_othF src dst hneI hat, holF_othF src dst W hneI, mul_inv_cancel_right]
  have hTq : TP (Function.update (Function.update P i (derivative (P i))) i
        ((Function.update P i (derivative (P i))) i - C (s' i))) src dst W B a
        (othF src dst c i) (W0 * holF src W c i) =
      TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) -
        s' i * TP (Function.update P i 1) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) := by
    have h1 := TP_update_sub P src dst W hiB (derivative (P i)) (C (s' i) * 1) a
      (othF src dst c i) (W0 * holF src W c i)
    have h2 := TP_update_smul P src dst W hiB (s' i) 1 a (othF src dst c i)
      (W0 * holF src W c i)
    have e : derivative (P i) - C (s' i) = derivative (P i) - C (s' i) * 1 := by
      rw [mul_one]
    rw [Function.update_self, Function.update_idem, e]
    linarith
  -- the rule at the next site, exactly, for the family with `1` at `i`
  have hF1snn : ∀ k ∈ B, SNN ((Function.update P i 1) k) := snn_update hP i SNN.one_mem
  have hF1i : (Function.update P i (1 : ℝ[X])) i = 1 := Function.update_self i _ P
  have hs1i : (Function.update s' i 1) i = 1 := Function.update_self i _ s'
  have hS1 := sum_netArrX_open_eq (Function.update P i 1) src dst W hne hua
    (W0 * holF src W c i) (Function.update s' i 1)
  rw [← Finset.add_sum_erase _ _ hiu, ← Finset.add_sum_erase _ _ hiu,
    netArrX_one_self (Function.update P i 1) src dst W hiB hF1i _ hs1i, hF1i, hs1i, C_1,
    sub_self, Function.update_idem, TP_update_zero P src dst W hiB, zero_add, zero_add] at hS1
  have hS1a : ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        netArrX (Function.update P i 1) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) (Function.update s' i 1) k =
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        netArrX (Function.update P i 1) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) s' k :=
    Finset.sum_congr rfl fun k hk ↦ netArrX_congr_s _ src dst W B a _ _
      (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
  have hS1b : ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k
          ((Function.update P i 1) k - C ((Function.update s' i 1) k))) src dst W B a
          (othF src dst c i) (W0 * holF src W c i) =
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a
          (othF src dst c i) (W0 * holF src W c i) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hS1a, hS1b] at hS1
  -- the members of the other indices of the family with `(P i)'` at `i`
  have hSFk : ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i (derivative (P i))) k
          ((Function.update P i (derivative (P i))) k - C (s' k))) src dst W B a
          (othF src dst c i) (W0 * holF src W c i) =
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
          TP (Function.update (Function.update P i (derivative (P i) - C (s' i))) k
            (P k - C (s' k))) src dst W B a (othF src dst c i) (W0 * holF src W c i) +
        s' i * ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
          TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a
            (othF src dst c i) (W0 * holF src W c i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hFk k hk]
    exact TP_update_split P src dst W hiB (Finset.ne_of_mem_erase hk) _ _ _ _ _ _
  have hSFa : ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        netArrX (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) s' k =
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
          netArrX (Function.update P i (derivative (P i) - C ρ)) src dst W B a
            (othF src dst c i) (W0 * holF src W c i) s' k +
        ρ * ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
          netArrX (Function.update P i 1) src dst W B a (othF src dst c i)
            (W0 * holF src W c i) s' k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦
      netArrX_update_split P src dst W hiB (Finset.ne_of_mem_erase hk) _ _ _ _ _ _
  -- the signs
  have hExq0 : 0 ≤ ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
      TP (Function.update (Function.update P i (derivative (P i) - C (s' i))) k
        (P k - C (s' k))) src dst W B a (othF src dst c i) (W0 * holF src W c i) :=
    Finset.sum_nonneg fun k hk ↦ TP_nonneg_snn _ src dst W B
      (snn_update (snn_update hP i hqi) k (hqk k hk)) _ _ _
  have hT0 : 0 ≤ TP (Function.update P i 1) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) := TP_nonneg_snn _ src dst W B hF1snn _ _ _
  have hs1 : ∀ k, 0 ≤ (Function.update s' i 1) k := by
    intro k
    by_cases hk : k = i
    · rw [hk, Function.update_self]
      exact zero_le_one
    · rw [Function.update_of_ne hk]
      exact hs' k
  have hq1 : ∀ k ∈ atF src dst B (othF src dst c i),
      SNN ((Function.update P i 1) k - C ((Function.update s' i 1) k)) := by
    intro k hk
    by_cases hki : k = i
    · rw [hki, Function.update_self, Function.update_self, C_1, sub_self]
      exact SNN.zero
    · rw [Function.update_of_ne hki, Function.update_of_ne hki]
      exact hqk k (Finset.mem_erase.mpr ⟨hki, hk⟩)
  have hδ := TP_le_sum_parts (Function.update P i 1) src dst W hne hF1snn hua
    (W0 * holF src W c i) (Function.update s' i 1) hs1 hq1
  rw [← Finset.add_sum_erase _ _ hiu, hF1i, hs1i, C_1, sub_self, Function.update_idem,
    TP_update_zero P src dst W hiB, zero_add, hS1b] at hδ
  have hβ : d0 * TP (Function.update P i 1) src dst W B a (othF src dst c i)
        (W0 * holF src W c i) ≤
      TP (Function.update P i
          (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
        src dst W B a (othF src dst c i) (W0 * holF src W c i) := by
    have h1 := TP_update_sub P src dst W hiB
      (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))) (C d0 * 1) a
      (othF src dst c i) (W0 * holF src W c i)
    have h2 := TP_update_smul P src dst W hiB d0 1 a (othF src dst c i)
      (W0 * holF src W c i)
    have h3 : 0 ≤ TP (Function.update P i
        (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0 * 1))
        src dst W B a (othF src dst c i) (W0 * holF src W c i) := by
      rw [mul_one]
      exact TP_nonneg_snn _ src dst W B (snn_update hP i hD0) _ _ _
    linarith
  have hsub := TP_update_sub P src dst W hiB (derivative (derivative (P i)))
    (X * derivative (P i) - (P i - C (s i))) a c W0
  have hmono := TP_update_mono P src dst W hP hiB hB a c W0
  have hN : netArrX P src dst W B a c W0 s i =
      2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) -
        TP (Function.update P i (X * derivative (P i) - (P i - C (s i)))) src dst W B a c
          W0 := rfl
  rw [hI, hTq, hSFk, hSFa] at hS
  -- the arithmetic
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = TP (Function.update P i 1) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) := ⟨_, rfl⟩
  obtain ⟨Ex1, hEx1⟩ : ∃ E : ℝ, E = ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
      TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a
        (othF src dst c i) (W0 * holF src W c i) := ⟨_, rfl⟩
  obtain ⟨S1, hS1v⟩ : ∃ S : ℝ, S = ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
      netArrX (Function.update P i 1) src dst W B a (othF src dst c i)
        (W0 * holF src W c i) s' k := ⟨_, rfl⟩
  rw [← hT, ← hEx1, ← hS1v] at hS
  rw [← hT, ← hEx1, ← hS1v] at hS1
  rw [← hT, ← hEx1] at hδ
  rw [← hT] at hβ hT0
  have hρS : ρ * S1 = 3 * (ρ * T) + ρ * Ex1 := by
    rw [hS1]
    ring
  have hp1 : 0 ≤ s' i * Ex1 - s' i * T - ρ * Ex1 + ρ * T := by
    have h := mul_nonneg (sub_nonneg.mpr hρq) (sub_nonneg.mpr hδ)
    nlinarith [h]
  have hp2 : 0 ≤ d0 * T - 4 * (ρ * T) := by
    have h := mul_nonneg (sub_nonneg.mpr hρd) hT0
    nlinarith [h]
  rw [hN]
  linarith [hS, hρS, hp1, hp2, hExq0, hβ, hsub, hmono]

/-- **The net arrival by the next step, at the first site of the bond, with the constant `ρ`
taken off the member that goes on.** -/
theorem netArrX_le_closed_low {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M}
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (hua : othF src dst c i = a)
    (s s' : ι → ℝ)
    (hq' : ∀ k ∈ atF src dst B a, SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i))))))
    (ρ d0 : ℝ) (hρq : ρ ≤ s' i) (hρd : 4 * ρ ≤ d0)
    (hD0 : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0)) :
    netArrX P src dst W B a c W0 s i ≤
      χ (W0 * holF src W c i) ^ 2 *
          PP (Function.update P i (derivative (P i) - C ρ)) src dst W B +
        1 / 2 * ∑ k ∈ (atF src dst B a).erase i,
          netArrX (Function.update P i (derivative (P i) - C ρ)) src dst W B a a
            (W0 * holF src W c i) s' k +
        TP (Function.update P i Bi) src dst W B a c W0 := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hat : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
  have hneI : src i ≠ dst i := hne i hiB
  have hiu : i ∈ atF src dst B a := by
    have h := mem_atF_othF src dst hi
    rwa [hua] at h
  have hFk : ∀ k ∈ (atF src dst B a).erase i,
      (Function.update P i (derivative (P i))) k = P k := fun k hk ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  have hqk : ∀ k ∈ (atF src dst B a).erase i, SNN (P k - C (s' k)) := by
    intro k hk
    have h := hq' k (Finset.mem_of_mem_erase hk)
    rw [hFk k hk] at h
    exact h
  have hqi : SNN (derivative (P i) - C (s' i)) := by
    have h := hq' i hiu
    rw [Function.update_self] at h
    exact h
  have hS := sum_netArrX_closed_eq (Function.update P i (derivative (P i))) src dst W hne a
    (W0 * holF src W c i) s'
  rw [← Finset.add_sum_erase _ _ hiu, ← Finset.add_sum_erase _ _ hiu] at hS
  have hI : netArrX (Function.update P i (derivative (P i))) src dst W B a a
      (W0 * holF src W c i) s' i =
      2 * TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 -
        TP (Function.update P i
            (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
          src dst W B a a (W0 * holF src W c i) := by
    have e : netArrX (Function.update P i (derivative (P i))) src dst W B a
        (othF src dst c i) (W0 * holF src W c i) s' i =
        2 * TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 -
          TP (Function.update P i
              (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
            src dst W B a (othF src dst c i) (W0 * holF src W c i) := by
      unfold netArrX
      rw [Function.update_self, Function.update_idem, Function.update_idem,
        othF_othF src dst hneI hat, holF_othF src dst W hneI, mul_inv_cancel_right]
    rw [hua] at e
    exact e
  have hTq : TP (Function.update (Function.update P i (derivative (P i))) i
        ((Function.update P i (derivative (P i))) i - C (s' i))) src dst W B a a
        (W0 * holF src W c i) =
      TP (Function.update P i (derivative (P i) - C (s' i))) src dst W B a a
        (W0 * holF src W c i) := by
    rw [Function.update_self, Function.update_idem]
  have hTq0 : 0 ≤ TP (Function.update P i (derivative (P i) - C (s' i))) src dst W B a a
      (W0 * holF src W c i) := TP_nonneg_snn _ src dst W B (snn_update hP i hqi) _ _ _
  have hF1snn : ∀ k ∈ B, SNN ((Function.update P i 1) k) := snn_update hP i SNN.one_mem
  have hF1i : (Function.update P i (1 : ℝ[X])) i = 1 := Function.update_self i _ P
  have hs1i : (Function.update s' i 1) i = 1 := Function.update_self i _ s'
  have hS1 := sum_netArrX_closed_eq (Function.update P i 1) src dst W hne a
    (W0 * holF src W c i) (Function.update s' i 1)
  rw [← Finset.add_sum_erase _ _ hiu, ← Finset.add_sum_erase _ _ hiu,
    netArrX_one_self (Function.update P i 1) src dst W hiB hF1i _ hs1i, hF1i, hs1i, C_1,
    sub_self, Function.update_idem, TP_update_zero P src dst W hiB, zero_add, zero_add]
    at hS1
  have hS1a : ∑ k ∈ (atF src dst B a).erase i,
        netArrX (Function.update P i 1) src dst W B a a (W0 * holF src W c i)
          (Function.update s' i 1) k =
      ∑ k ∈ (atF src dst B a).erase i,
        netArrX (Function.update P i 1) src dst W B a a (W0 * holF src W c i) s' k :=
    Finset.sum_congr rfl fun k hk ↦ netArrX_congr_s _ src dst W B a _ _
      (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
  have hS1b : ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i 1) k
          ((Function.update P i 1) k - C ((Function.update s' i 1) k))) src dst W B a a
          (W0 * holF src W c i) =
      ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a a
          (W0 * holF src W c i) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hS1a, hS1b] at hS1
  have hSFk : ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i (derivative (P i))) k
          ((Function.update P i (derivative (P i))) k - C (s' k))) src dst W B a a
          (W0 * holF src W c i) =
      ∑ k ∈ (atF src dst B a).erase i,
          TP (Function.update (Function.update P i (derivative (P i) - C (s' i))) k
            (P k - C (s' k))) src dst W B a a (W0 * holF src W c i) +
        s' i * ∑ k ∈ (atF src dst B a).erase i,
          TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a a
            (W0 * holF src W c i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hFk k hk]
    exact TP_update_split P src dst W hiB (Finset.ne_of_mem_erase hk) _ _ _ _ _ _
  have hSFa : ∑ k ∈ (atF src dst B a).erase i,
        netArrX (Function.update P i (derivative (P i))) src dst W B a a
          (W0 * holF src W c i) s' k =
      ∑ k ∈ (atF src dst B a).erase i,
          netArrX (Function.update P i (derivative (P i) - C ρ)) src dst W B a a
            (W0 * holF src W c i) s' k +
        ρ * ∑ k ∈ (atF src dst B a).erase i,
          netArrX (Function.update P i 1) src dst W B a a (W0 * holF src W c i) s' k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦
      netArrX_update_split P src dst W hiB (Finset.ne_of_mem_erase hk) _ _ _ _ _ _
  have hPP := PP_update_split P src dst W hiB (derivative (P i)) ρ
  have hExq0 : 0 ≤ ∑ k ∈ (atF src dst B a).erase i,
      TP (Function.update (Function.update P i (derivative (P i) - C (s' i))) k
        (P k - C (s' k))) src dst W B a a (W0 * holF src W c i) :=
    Finset.sum_nonneg fun k hk ↦ TP_nonneg_snn _ src dst W B
      (snn_update (snn_update hP i hqi) k (hqk k hk)) _ _ _
  have hEx10 : 0 ≤ ∑ k ∈ (atF src dst B a).erase i,
      TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a a
        (W0 * holF src W c i) :=
    Finset.sum_nonneg fun k hk ↦ TP_nonneg_snn _ src dst W B
      (snn_update hF1snn k (hqk k hk)) _ _ _
  have hT0 : 0 ≤ TP (Function.update P i 1) src dst W B a a (W0 * holF src W c i) :=
    TP_nonneg_snn _ src dst W B hF1snn _ _ _
  have hβ : d0 * TP (Function.update P i 1) src dst W B a a (W0 * holF src W c i) ≤
      TP (Function.update P i
          (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
        src dst W B a a (W0 * holF src W c i) := by
    have h1 := TP_update_sub P src dst W hiB
      (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))) (C d0 * 1) a a
      (W0 * holF src W c i)
    have h2 := TP_update_smul P src dst W hiB d0 1 a a (W0 * holF src W c i)
    have h3 : 0 ≤ TP (Function.update P i
        (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0 * 1))
        src dst W B a a (W0 * holF src W c i) := by
      rw [mul_one]
      exact TP_nonneg_snn _ src dst W B (snn_update hP i hD0) _ _ _
    linarith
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
  rw [hI, hTq, hSFk, hSFa, hPP] at hS
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = TP (Function.update P i 1) src dst W B a a
      (W0 * holF src W c i) := ⟨_, rfl⟩
  obtain ⟨Ex1, hEx1⟩ : ∃ E : ℝ, E = ∑ k ∈ (atF src dst B a).erase i,
      TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a a
        (W0 * holF src W c i) := ⟨_, rfl⟩
  obtain ⟨S1, hS1v⟩ : ∃ S : ℝ, S = ∑ k ∈ (atF src dst B a).erase i,
      netArrX (Function.update P i 1) src dst W B a a (W0 * holF src W c i) s' k :=
    ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K : ℝ, K = χ (W0 * holF src W c i) ^ 2 *
      PP (Function.update P i 1) src dst W B := ⟨_, rfl⟩
  have hS1' : S1 = 4 * T - 2 * K1 + Ex1 := by
    rw [hS1v, hT, hEx1, hK1]
    linarith
  rw [← hEx1, ← hS1v] at hS
  rw [← hEx1] at hEx10
  rw [← hT] at hβ hT0
  have hρS : ρ * S1 = 4 * (ρ * T) - 2 * (ρ * K1) + ρ * Ex1 := by
    rw [hS1']
    ring
  have hK : χ (W0 * holF src W c i) ^ 2 * (ρ * PP (Function.update P i 1) src dst W B) =
      ρ * K1 := by
    rw [hK1]
    ring
  have hp1 : 0 ≤ s' i * Ex1 - ρ * Ex1 := by
    have h := mul_nonneg (sub_nonneg.mpr hρq) hEx10
    nlinarith [h]
  have hp2 : 0 ≤ d0 * T - 4 * (ρ * T) := by
    have h := mul_nonneg (sub_nonneg.mpr hρd) hT0
    nlinarith [h]
  rw [hN]
  linarith [hS, hρS, hK, hp1, hp2, hExq0, hTq0, hβ, hsub, hmono]

/-! ## Section 4. The links of the slice -/

/-- **The net arrival by the next step, for the links of the slice, at a site that is not the
first site of the bond, with the constant `ρ` taken off the member that goes on.** -/
theorem linkArrX_le_open_low {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    {a c : Site3D M} (p : List (Step M)) {i : Link3D M} (hi : i ∈ atS Finset.univ c)
    (hua : oth c i ≠ a) (s s' : Link3D M → ℝ) (hs' : ∀ k, 0 ≤ s' k)
    (hq' : ∀ k ∈ atS Finset.univ (oth c i),
      SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i))))))
    (ρ d0 : ℝ) (hρq : ρ ≤ s' i) (hρd : 4 * ρ ≤ d0)
    (hD0 : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0))
    (V : Link3D M → SU2Group) :
    linkArrX P a c p s i V ≤
      1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          linkArrX (Function.update P i (derivative (P i) - C ρ)) a (oth c i)
            (p ++ [(i, stB c i)]) s' k V +
        linkTP (Function.update P i Bi) a c p V := by
  have h := netArrX_le_open_low P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (walkVal p V) hi hua s s' hs' hq' Bi hB
    ρ d0 hρq hρd hD0
  have e : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        linkArrX (Function.update P i (derivative (P i) - C ρ)) a (oth c i)
          (p ++ [(i, stB c i)]) s' k V =
      ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        netArrX (Function.update P i (derivative (P i) - C ρ)) (fun e : Link3D M ↦ e.1) far V
          Finset.univ a (oth c i) (walkVal p V * holL V c i) s' k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← netArrX_link, walkVal_step]
  rw [← netArrX_link, e]
  exact h

/-- **The net arrival by the next step, for the links of the slice, at the first site of the
bond, with the constant `ρ` taken off the member that goes on.** -/
theorem linkArrX_le_closed_low {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    {a c : Site3D M} (p : List (Step M)) {i : Link3D M} (hi : i ∈ atS Finset.univ c)
    (hua : oth c i = a) (s s' : Link3D M → ℝ)
    (hq' : ∀ k ∈ atS Finset.univ a, SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i))))))
    (ρ d0 : ℝ) (hρq : ρ ≤ s' i) (hρd : 4 * ρ ≤ d0)
    (hD0 : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0))
    (V : Link3D M → SU2Group) :
    linkArrX P a c p s i V ≤
      χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
          linkPP (Function.update P i (derivative (P i) - C ρ)) V +
        1 / 2 * ∑ k ∈ (atS Finset.univ a).erase i,
          linkArrX (Function.update P i (derivative (P i) - C ρ)) a a
            (p ++ [(i, stB c i)]) s' k V +
        linkTP (Function.update P i Bi) a c p V := by
  have h := netArrX_le_closed_low P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (walkVal p V) hi hua s s' hq' Bi hB
    ρ d0 hρq hρd hD0
  have e : ∑ k ∈ (atS Finset.univ a).erase i,
        linkArrX (Function.update P i (derivative (P i) - C ρ)) a a
          (p ++ [(i, stB c i)]) s' k V =
      ∑ k ∈ (atS Finset.univ a).erase i,
        netArrX (Function.update P i (derivative (P i) - C ρ)) (fun e : Link3D M ↦ e.1) far V
          Finset.univ a a (walkVal p V * holL V c i) s' k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← netArrX_link, walkVal_step]
  rw [← netArrX_link, e, walkVal_step]
  exact h

end

end Aperanton.NetArrivalWithTheConstantTakenOff4D
