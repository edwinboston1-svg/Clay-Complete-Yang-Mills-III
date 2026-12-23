/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpinOneAtAnIndexOfAFamilyOfSU2ByTheBondsFromItsTwoEndsWithNoTermOfTheFirstOrder4D
import Aperanton.NetArrivalOfABondOfSU2WithTheWholeTermOfXAtEveryStepOfItsWalk4D

/-!
# The spin one of a family of SU(2), by the net arrivals at its base of the bonds from its far site

Namespace `Aperanton.SpinOneByTheNetArrivalsAtItsBase4D`.

A family of bonds carries at every index a member of the cone of the sums of the polynomials of
the spins. An index `g` has the base `src g` and the far site `dst g`.

* `bond_at_base_parts`: for a family `H` with `X` at `g` and a bond from a site `u` to the base
  of `g`: `TP` is at most half `TP` with `1` at `g` and the bond gone on to the far site of `g`,
  plus the sum over the other indices `j` at the base of `TP` with `H j − s j` at `j`.
* `five_bond_at_base_le_sum_netArrX`: `5 · TP` is at most `5/2` times `TP` with `1` at `g` and
  the bond gone on to the far site, plus the sum over the other indices `j` at the base of the
  net arrivals through `j` (root 2199).
* `five_farT_le_sum_netArrX`: for the bond `farT g i` of root 2197:
  `5 · farT g i ≤ 5/2 · PP[1 at g, X (P i)' at i] + Σ_j netArrX(X at g, (P i)' at i; through j)`.
* `PP_spinOne_le_sum_netArrX`: THE STATEMENT.
  `25 · PP[S₂ at g] ≤ 2 · Σ_i Σ_j netArrX(X at g, (P i)' at i; the bond from the other site of i
  to the base of g; through j)`.

The net arrival through `j` is at most twice the bond `twoT g i j` of root 2197, so the statement
holds the bound `25 · PP[S₂ at g] ≤ 4 · Σ Σ twoT` of that root; in this form the walk from the
base of `g` goes on by `netArrX_le_open` and `netArrX_le_closed` of root 2199, with no step back
from its first step.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.SpinOneByTheNetArrivalsAtItsBase4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.StartOfTheLinesOfALink4D (TP_le_const_add_sum_parts TP_mono_fam)
open Aperanton.SpinOfALinkAtBothItsEnds4D (TP_symm TP_back othF_not_at)
open Aperanton.SpinOneByTheBondsFromItsTwoEnds4D
open Aperanton.NetArrivalWithTheWholeTermOfX4D

noncomputable section

/-! ## Section 1. A bond at the base of an index that carries `X` -/

/-- **The parts at the base.** For a family `H` with `X` at `g` and a bond from `u` to the base
of `g`: the integral is at most half the integral with `1` at `g` and the bond gone on to the far
site of `g`, plus the sum over the other indices `j` at the base of the integrals with
`H j − s j` at `j`. -/
theorem bond_at_base_parts {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (H : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hH : ∀ k ∈ B, SNN (H k)) {g : ι} (hg : g ∈ B)
    (hHg : H g = X) {u : Site3D M} (hu : src g ≠ u) (Y : SU2Group) (s : ι → ℝ)
    (hs : ∀ j, 0 ≤ s j)
    (hq : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (H j - C (s j))) :
    TP H src dst W B u (src g) Y ≤
      1 / 2 * TP (Function.update H g 1) src dst W B u (dst g) (Y * W g) +
        ∑ j ∈ (atF src dst B (src g)).erase g,
          TP (Function.update H j (H j - C (s j))) src dst W B u (src g) Y := by
  have hSB : (atF src dst B (src g)).erase g ⊆ B := fun j hj ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
  have hgS : g ∉ (atF src dst B (src g)).erase g := Finset.notMem_erase g _
  have hL := TP_le_const_add_sum_parts src dst W u (src g) Y s hs
    ((atF src dst B (src g)).erase g) hSB H hH hq
  obtain ⟨Hc, hHc⟩ : ∃ Hc : ι → ℝ[X], Hc = fun k ↦
      if k ∈ (atF src dst B (src g)).erase g then C (s k) else H k := ⟨_, rfl⟩
  rw [← hHc] at hL
  have hHcS : ∀ j ∈ (atF src dst B (src g)).erase g, Hc j = C (s j) := by
    intro j hj
    rw [hHc]
    exact ite_eq_left hj
  have hHcN : ∀ k : ι, k ∉ (atF src dst B (src g)).erase g → Hc k = H k := by
    intro k hk
    rw [hHc]
    exact ite_eq_right hk
  have hHcg : Hc g = X := by
    rw [hHcN g hgS, hHg]
  have hHcsnn : ∀ k ∈ B, SNN (Hc k) := by
    intro k hk
    by_cases hkS : k ∈ (atF src dst B (src g)).erase g
    · rw [hHcS k hkS]
      exact SNN.const_mem (hs k)
    · rw [hHcN k hkS]
      exact hH k hk
  have hrule := bond_rule_at_base Hc src dst W hne hg hHcg hu Y
  have e1 : ∀ j ∈ (atF src dst B (src g)).erase g,
      TP (Function.update Hc j (X * derivative (Hc j))) src dst W B u (src g) Y = 0 := by
    intro j hj
    rw [hHcS j hj, derivative_C, mul_zero]
    exact TP_update_zero Hc src dst W (hSB hj) _ _ _
  have e2 : ∀ j ∈ (atF src dst B (src g)).erase g,
      TP (Function.update Hc j (derivative (Hc j))) src dst W B u (othF src dst (src g) j)
        (Y * holF src W (src g) j) = 0 := by
    intro j hj
    rw [hHcS j hj, derivative_C]
    exact TP_update_zero Hc src dst W (hSB hj) _ _ _
  rw [Finset.sum_eq_zero e1, Finset.sum_eq_zero e2] at hrule
  have hcmp : TP (Function.update Hc g 1) src dst W B u (dst g) (Y * W g) ≤
      TP (Function.update H g 1) src dst W B u (dst g) (Y * W g) := by
    refine TP_mono_fam src dst W (snn_update hHcsnn g SNN.one_mem)
      (snn_update hH g SNN.one_mem) ?_ _ _ _
    intro k hk
    by_cases hkg : k = g
    · rw [hkg, Function.update_self, Function.update_self, sub_self]
      exact SNN.zero
    · rw [Function.update_of_ne hkg, Function.update_of_ne hkg]
      by_cases hkS : k ∈ (atF src dst B (src g)).erase g
      · rw [hHcS k hkS]
        exact hq k hkS
      · rw [hHcN k hkS, sub_self]
        exact SNN.zero
  linarith

/-- **Five times a bond at the base by the net arrivals.** -/
theorem five_bond_at_base_le_sum_netArrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (H : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hH : ∀ k ∈ B, SNN (H k)) {g : ι} (hg : g ∈ B)
    (hHg : H g = X) {u : Site3D M} (hu : src g ≠ u) (Y : SU2Group) (s : ι → ℝ)
    (hs : ∀ j, 0 ≤ s j)
    (hq : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (H j - C (s j))) :
    5 * TP H src dst W B u (src g) Y ≤
      5 / 2 * TP (Function.update H g 1) src dst W B u (dst g) (Y * W g) +
        ∑ j ∈ (atF src dst B (src g)).erase g, netArrX H src dst W B u (src g) Y s j := by
  have hSB : (atF src dst B (src g)).erase g ⊆ B := fun j hj ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
  have hr := bond_rule_at_base H src dst W hne hg hHg hu Y
  have hp := bond_at_base_parts H src dst W hne hH hg hHg hu Y s hs hq
  have hw := TP_whole_term H src dst W u (src g) Y s ((atF src dst B (src g)).erase g) hSB
  unfold netArrX
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  linarith

/-! ## Section 2. The spin one -/

/-- **Five times the bond that has left the far site along `i`, by the net arrivals at the
base.** -/
theorem five_farT_le_sum_netArrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B) {i : ι}
    (hi : i ∈ (atF src dst B (dst g)).erase g) (hia : ¬(src i = src g ∨ dst i = src g))
    (s : ι → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hq : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j))) :
    5 * farT P src dst W B g i ≤
      5 / 2 * PP (Function.update (Function.update P g 1) i (X * derivative (P i)))
          src dst W B +
        ∑ j ∈ (atF src dst B (src g)).erase g,
          netArrX (Function.update (Function.update P g X) i (derivative (P i))) src dst W B
            (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ s j := by
  have hig : i ≠ g := Finset.ne_of_mem_erase hi
  have hgi : g ≠ i := fun h ↦ hig h.symm
  have hiat : i ∈ atF src dst B (dst g) := Finset.mem_of_mem_erase hi
  have hiB : i ∈ B := (Finset.mem_filter.mp hiat).1
  have hat : src i = dst g ∨ dst i = dst g := (Finset.mem_filter.mp hiat).2
  have hu : src g ≠ othF src dst (dst g) i := othF_not_at src dst hia
  have hH : ∀ k ∈ B,
      SNN ((Function.update (Function.update P g X) i (derivative (P i))) k) :=
    snn_update (snn_update hP g SNN.X_mem) i (hP i hiB).deriv_mem
  have hHg : (Function.update (Function.update P g X) i (derivative (P i))) g = X := by
    rw [Function.update_of_ne hgi, Function.update_self]
  have hq' : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN ((Function.update (Function.update P g X) i (derivative (P i))) j - C (s j)) := by
    intro j hj
    have hjg : j ≠ g := Finset.ne_of_mem_erase hj
    have hji : j ≠ i := by
      intro h
      rw [h] at hj
      exact hia (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    rw [Function.update_of_ne hji, Function.update_of_ne hjg]
    exact hq j hj
  have h := five_bond_at_base_le_sum_netArrX
    (Function.update (Function.update P g X) i (derivative (P i))) src dst W hne hH hg hHg hu
    ((W g * holF src W (dst g) i)⁻¹) s hs hq'
  have e1 : Function.update (Function.update (Function.update P g X) i (derivative (P i))) g 1 =
      Function.update (Function.update P g 1) i (derivative (P i)) := by
    rw [Function.update_comm hig, Function.update_idem]
  have eh : (W g * holF src W (dst g) i)⁻¹ * W g = (holF src W (dst g) i)⁻¹ := by
    rw [mul_inv_rev, inv_mul_cancel_right]
  have hA := TP_back (Function.update P g 1) src dst W hiB hat (derivative (P i))
  have hsym : farT P src dst W B g i =
      TP (Function.update (Function.update P g X) i (derivative (P i))) src dst W B
        (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
    unfold farT
    exact TP_symm _ src dst W B _ _ _
  rw [e1, eh, hA, ← hsym] at h
  exact h

/-- **THE STATEMENT. Twenty-five times the integral with the spin one at `g` is at most twice
the sum of the net arrivals at the base of `g` of the bonds from its far site.** -/
theorem PP_spinOne_le_sum_netArrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g))
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i))))
    (hqa : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j))) :
    25 * PP (Function.update P g (sP 2)) src dst W B ≤
      2 * ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
        netArrX (Function.update (Function.update P g X) i (derivative (P i))) src dst W B
          (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ s j := by
  have h1 := spinOne_far_end P src dst W hne hg
  have ha := PP_spinOne_le_sum_far P src dst W hne hP hg s hs hq hx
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

end

end Aperanton.SpinOneByTheNetArrivalsAtItsBase4D
