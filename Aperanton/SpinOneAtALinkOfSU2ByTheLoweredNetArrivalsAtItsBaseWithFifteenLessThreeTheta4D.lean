/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpinOneOfAFamilyOfSU2ByTheNetArrivalsWithTheConstantFifteenAndTheFirstRungFromIt4D
import Aperanton.NetArrivalOfABondOfSU2LoweredByTheBondWithXAtItsLink4D

/-!
# The spin one at a link of SU(2), by the lowered net arrivals at its base, with the constant
fifteen less three theta

Namespace `Aperanton.SpinOneByTheLoweredNetArrivals4D`.

A family of bonds carries at every index a member of the cone of the sums of the polynomials of
the spins. An index `g` has the base `src g` and the far site `dst g`. `lowArr` is the lowered
net arrival of root 2370: the net arrival of root 2199 through an index `j` less `μ j` times the
bond before the step with the single character `X` at `j`.

* `sum_mul_TP_X_le`: if `θ (H j − s j) − μ j X` is in the cone at the indices of a set, the sum
  over the set of `μ j` times the bond with `X` at `j` is at most `θ` times the sum of the bonds
  with `H j − s j` at `j`.
* `five_sub_bond_at_base_le_sum_lowArr`: for a family `H` with `X` at `g`, a bond from a site
  `u` to the base of `g` and `θ ≤ 1`: `(5 − θ) · TP` is at most `(5 − θ) / 2` times `TP` with `1`
  at `g` and the bond gone on to the far site, plus the sum over the other indices `j` at the
  base of the lowered net arrivals through `j`.
* `five_sub_farT_le_sum_lowArr`: the same for the bond `farT g i` of root 2197.
* `fifteen_sub_PP_spinOne_le_sum_lowArr`: THE STATEMENT.
  `(15 − 3 θ) · PP[S₂ at g] ≤ Σ_i Σ_j lowArr(X at g, (P i)' at i; the bond from the other site
  of i to the base of g; through j)`, the indices `i ≠ g` at the far site of `g` and `j ≠ g` at
  its base. The hypotheses at the far site are those of root 2278 (every member is
  `s i + q i X + R i` with `R i` in the cone and `X (P i)' − (q i X + 2 R i)` in the cone); at
  the base `P j − s j` and `θ (P j − s j) − μ j X` are in the cone.
* `linkPP_spin_one_le_sum_low_fifteen`: the same for the links of the slice, at every field,
  with `linkLow` and the walk `farWalk g i`.

THE ROW: root 2278 holds `15 · PP[S₂ at g] ≤ Σ_i Σ_j netArrX`. A sum over the walks with the
branch (the rule of root 2370) bounds the lowered net arrival, which is the net arrival less
`μ j` times the bond with `X` at `j`. At the base of `g` the sum of the net arrivals through the
indices other than `g` is `4 T − 2 G + A`, with `T` the bond, `G` the bond gone on through `g`
and `A` the sum of the bonds with `H j − s j` at `j`; the terms taken off are at most `θ A`, and
`A ≥ T − G / 2`, so the sum of the lowered net arrivals is at least
`(5 − θ) T − (5 − θ) G / 2`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: at `θ = 1 / 25` the constant is `372 / 25`,
the number `372`, `25` of the statement `full_starts` of root 2369; at `θ = 0` and `μ = 0` it
is the `15` of root 2278.

THE CONTROLS: with `μ = 0` the lowered net arrival is the net arrival and the hypothesis at
the base holds at `θ = 0`; for `θ > 1` the factor `1 − θ` of the step `A ≥ T − G / 2` is
negative and the statement asks `θ ≤ 1`.

THE FIELD IT WORKS TOWARDS: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359): the density of the spin one at a
link of the weight cut at the spin three, the number `fD2` of root 2369, by the sums over the
walks with the branch of the bonds of this start.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.SpinOneByTheLoweredNetArrivals4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.SpinOfALinkAtBothItsEnds4D (TP_symm TP_back othF_not_at)
open Aperanton.SpinOneByTheBondsFromItsTwoEnds4D
open Aperanton.NetArrivalWithTheWholeTermOfX4D
open Aperanton.NetArrivalThroughTheLinks4D
open Aperanton.SpinOneByTheNetArrivalsAtItsBase4D
open Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D (farWalk walkVal_farWalk)
open Aperanton.SpinOneWithTheConstantFifteen4D
open Aperanton.LoweredNetArrival4D

noncomputable section

local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol

/-! ## Section 1. A bond at the base of an index that carries `X` -/

/-- **The terms taken off the net arrivals.** If `θ (H j − s j) − μ j X` is in the cone at the
indices of a set, the sum of `μ j` times the bond with `X` at `j` is at most `θ` times the sum
of the bonds with `H j − s j` at `j`. -/
theorem sum_mul_TP_X_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (H : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hH : ∀ k ∈ B, SNN (H k)) (u c : Site3D M) (Y : SU2Group) (s μ : ι → ℝ) {S : Finset ι}
    (hSB : S ⊆ B) {θ : ℝ} (hθ : ∀ j ∈ S, SNN (C θ * (H j - C (s j)) - C (μ j) * X)) :
    ∑ j ∈ S, μ j * TP (Function.update H j X) src dst W B u c Y ≤
      θ * ∑ j ∈ S, TP (Function.update H j (H j - C (s j))) src dst W B u c Y := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have h := lowered_part_le H src dst W hH (hSB hj) (H j - C (s j)) (μ j) (hθ j hj) u c Y
  rw [TP_update_low H src dst W (hSB hj) (H j - C (s j)) (μ j) u c Y] at h
  linarith [h]

/-- **`5 − θ` times a bond at the base by the lowered net arrivals.** -/
theorem five_sub_bond_at_base_le_sum_lowArr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (H : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hH : ∀ k ∈ B, SNN (H k)) {g : ι} (hg : g ∈ B)
    (hHg : H g = X) {u : Site3D M} (hu : src g ≠ u) (Y : SU2Group) (s μ : ι → ℝ)
    (hs : ∀ j, 0 ≤ s j)
    (hq : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (H j - C (s j))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (C θ * (H j - C (s j)) - C (μ j) * X)) :
    (5 - θ) * TP H src dst W B u (src g) Y ≤
      (5 - θ) / 2 * TP (Function.update H g 1) src dst W B u (dst g) (Y * W g) +
        ∑ j ∈ (atF src dst B (src g)).erase g, lowArr H src dst W B u (src g) Y s μ j := by
  have hSB : (atF src dst B (src g)).erase g ⊆ B := fun j hj ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
  have hr := bond_rule_at_base H src dst W hne hg hHg hu Y
  have hp := bond_at_base_parts H src dst W hne hH hg hHg hu Y s hs hq
  have hw := TP_whole_term H src dst W u (src g) Y s ((atF src dst B (src g)).erase g) hSB
  have hlow := sum_mul_TP_X_le H src dst W hH u (src g) Y s μ hSB hθ
  have eN : ∑ j ∈ (atF src dst B (src g)).erase g, netArrX H src dst W B u (src g) Y s j =
      2 * ∑ j ∈ (atF src dst B (src g)).erase g,
          TP (Function.update H j (derivative (H j))) src dst W B u
            (othF src dst (src g) j) (Y * holF src W (src g) j) -
        (∑ j ∈ (atF src dst B (src g)).erase g,
            TP (Function.update H j (X * derivative (H j))) src dst W B u (src g) Y -
          ∑ j ∈ (atF src dst B (src g)).erase g,
            TP (Function.update H j (H j - C (s j))) src dst W B u (src g) Y) := by
    unfold netArrX
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  have eL : ∑ j ∈ (atF src dst B (src g)).erase g, lowArr H src dst W B u (src g) Y s μ j =
      ∑ j ∈ (atF src dst B (src g)).erase g, netArrX H src dst W B u (src g) Y s j -
        ∑ j ∈ (atF src dst B (src g)).erase g,
          μ j * TP (Function.update H j X) src dst W B u (src g) Y := by
    unfold lowArr
    rw [Finset.sum_sub_distrib]
  have h1θ : (0 : ℝ) ≤ 1 - θ := by linarith [hθ1]
  have hm := mul_le_mul_of_nonneg_left hp h1θ
  rw [eL, eN]
  linarith [hr, hlow, hm]

/-! ## Section 2. The spin one -/

/-- **`5 − θ` times the bond that has left the far site along `i`, by the lowered net arrivals
at the base.** -/
theorem five_sub_farT_le_sum_lowArr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B) {i : ι}
    (hi : i ∈ (atF src dst B (dst g)).erase g) (hia : ¬(src i = src g ∨ dst i = src g))
    (s μ : ι → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hq : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (C θ * (P j - C (s j)) - C (μ j) * X)) :
    (5 - θ) * farT P src dst W B g i ≤
      (5 - θ) / 2 * PP (Function.update (Function.update P g 1) i (X * derivative (P i)))
          src dst W B +
        ∑ j ∈ (atF src dst B (src g)).erase g,
          lowArr (Function.update (Function.update P g X) i (derivative (P i))) src dst W B
            (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ s μ j := by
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
  have hmem : ∀ j ∈ (atF src dst B (src g)).erase g,
      (Function.update (Function.update P g X) i (derivative (P i))) j = P j := by
    intro j hj
    have hjg : j ≠ g := Finset.ne_of_mem_erase hj
    have hji : j ≠ i := by
      intro h
      rw [h] at hj
      exact hia (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    rw [Function.update_of_ne hji, Function.update_of_ne hjg]
  have hq' : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN ((Function.update (Function.update P g X) i (derivative (P i))) j - C (s j)) := by
    intro j hj
    rw [hmem j hj]
    exact hq j hj
  have hθ' : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (C θ * ((Function.update (Function.update P g X) i (derivative (P i))) j - C (s j)) -
        C (μ j) * X) := by
    intro j hj
    rw [hmem j hj]
    exact hθ j hj
  have h := five_sub_bond_at_base_le_sum_lowArr
    (Function.update (Function.update P g X) i (derivative (P i))) src dst W hne hH hg hHg hu
    ((W g * holF src W (dst g) i)⁻¹) s μ hs hq' hθ1 hθ'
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

/-- **THE STATEMENT. `15 − 3 θ` times the integral with the spin one at `g` is at most the sum
of the lowered net arrivals at the base of `g` of the bonds from its far site.** -/
theorem fifteen_sub_PP_spinOne_le_sum_lowArr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g))
    (s q μ : ι → ℝ) (R : ι → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, 0 ≤ q i)
    (hR : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (R i))
    (hsplit : ∀ i ∈ (atF src dst B (dst g)).erase g, P i = C (s i) + C (q i) * X + R i)
    (hx : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (C (q i) * X + R i + R i)))
    (hqa : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (C θ * (P j - C (s j)) - C (μ j) * X)) :
    (15 - 3 * θ) * PP (Function.update P g (sP 2)) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
        lowArr (Function.update (Function.update P g X) i (derivative (P i))) src dst W B
          (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ s μ j := by
  have h1 := spinOne_far_end P src dst W hne hg
  have ha := two_PP_spinOne_le_sum_far P src dst W hne hP hg s q R hs hq hR hsplit hx
  have hb : (5 - θ) * ∑ i ∈ (atF src dst B (dst g)).erase g, farT P src dst W B g i ≤
      (5 - θ) / 2 * ∑ i ∈ (atF src dst B (dst g)).erase g,
          PP (Function.update (Function.update P g 1) i (X * derivative (P i))) src dst W B +
        ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
          lowArr (Function.update (Function.update P g X) i (derivative (P i))) src dst W B
            (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ s μ j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦
      five_sub_farT_le_sum_lowArr P src dst W hne hP hg hi (hB i hi) s μ hs hqa hθ1 hθ
  rw [Finset.sum_add_distrib] at h1
  have h3 : 3 * PP (Function.update P g (sP 2)) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g, farT P src dst W B g i -
        1 / 2 * ∑ i ∈ (atF src dst B (dst g)).erase g,
          PP (Function.update (Function.update P g 1) i (X * derivative (P i)))
            src dst W B := by
    linarith [h1, ha]
  have h5 : (0 : ℝ) ≤ 5 - θ := by linarith [hθ1]
  have hm := mul_le_mul_of_nonneg_left h3 h5
  linarith [hb, hm]

/-! ## Section 3. The links of the slice -/

/-- **The spin one at a link by the lowered net arrivals at its base, at a field of the slice,
with the constant `15 − 3 θ`.** -/
theorem linkPP_spin_one_le_sum_low_fifteen {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (g : Link3D M)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
    (s q μ : Link3D M → ℝ) (R : Link3D M → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, 0 ≤ q i)
    (hR : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (R i))
    (hsplit : ∀ i ∈ (atS Finset.univ (far g)).erase g, P i = C (s i) + C (q i) * X + R i)
    (hx : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (C (q i) * X + R i + R i)))
    (hqa : ∀ j ∈ (atS Finset.univ g.1).erase g, SNN (P j - C (s j))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ j ∈ (atS Finset.univ g.1).erase g, SNN (C θ * (P j - C (s j)) - C (μ j) * X))
    (V : Link3D M → SU2Group) :
    (15 - 3 * θ) * linkPP (Function.update P g (sP 2)) V ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        linkLow (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) s μ j V := by
  have h := fifteen_sub_PP_spinOne_le_sum_lowArr P (fun e : Link3D M ↦ e.1) far V
    (B := Finset.univ) (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (Finset.mem_univ g) hB
    s q μ R hs hq hR hsplit hx hqa hθ1 hθ
  have e : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        linkLow (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) s μ j V =
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        lowArr (Function.update (Function.update P g X) i (derivative (P i)))
          (fun e : Link3D M ↦ e.1) far V Finset.univ (oth (far g) i) g.1
          (V g * holL V (far g) i)⁻¹ s μ j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← lowArr_link, walkVal_farWalk]
  unfold linkPP
  rw [e]
  exact h

end

end Aperanton.SpinOneByTheLoweredNetArrivals4D
