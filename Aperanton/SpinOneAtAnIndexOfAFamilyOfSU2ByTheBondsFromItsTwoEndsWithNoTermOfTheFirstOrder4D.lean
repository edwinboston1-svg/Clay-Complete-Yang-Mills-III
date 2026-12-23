/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RecursionOfTheSpinCharacterOfALinkOfSU2AtBothItsEndsInAFamilyOfBonds4D
import Aperanton.StartOfTheLinesOfALinkAtASpinOfSU2InASeaOfSumsOfSpinCharacters4D

/-!
# The spin one at an index of a family of SU(2), by the bonds from its two ends

Namespace `Aperanton.SpinOneByTheBondsFromItsTwoEnds4D`.

A family of bonds carries at every index `i` a polynomial `P i` that is a sum of the polynomials
of the spins with coefficients that are not negative; `PP` is the integral over the gauge members
of the factors of the family and `TP` the same with one more bond (roots 2100, 2112). An index
`g` has the base `src g` and the far site `dst g`, and no other index at the far site of `g` has
an end at its base.

* `farT P … g i`: the bond from the base of `g` through `g` and an index `i` at the far site, to
  the other site of `i`, with `X` at `g` and `(P i)'` at `i`. `twoT P … g i j`: the bond from the
  other site of `i` through `i`, `g` and an index `j` at the base, to the other site of `j`, with
  `X` at `g`, `(P i)'` at `i` and `(P j)'` at `j`.
* `bond_rule_at_base`: the rule of a bond that ends at the base of an index that carries `X`.
* `spinOne_far_end`, `spinOne_base_end`: the rules at the two ends of `g`.
* `spinOne_two_ends`: THE IDENTITY OF THE TWO ENDS.
  `4 · PP[S₂ at g] + Σ_i PP[S₂ at g, X (P i)' at i] + ½ Σ_i Σ_j TP[X at g, (P i)' at i,
  X (P j)' at j] = Σ_i Σ_j twoT g i j`, the sums over the indices `i ≠ g` at the far site and
  `j ≠ g` at the base. Every term is an integral of members of the cone: no term stands with a
  minus sign, and the right side holds a bond with one end walked from each end of `g`.
* `four_PP_spinOne_le`: `4 · PP[S₂ at g] ≤ Σ Σ twoT`.
* `PP_spinOne_le_sum_far`: with constants `s i ≥ 0` such that `P i − s i` and
  `X (P i)' − (P i − s i)` are in the cone at the indices at the far site,
  `PP[S₂ at g] ≤ Σ_i PP[S₂ at g, X (P i)' at i]`; `five_PP_spinOne_le`:
  `5 · PP[S₂ at g] ≤ Σ Σ twoT`.
* `farT_le`: with the same at the indices at the base,
  `farT g i ≤ ½ PP[1 at g, X (P i)' at i] + Σ_j TP[X at g, (P i)' at i, X (P j)' at j]`.
* `PP_spinOne_le_two_ends`: THE STATEMENT. `25 · PP[S₂ at g] ≤ 4 · Σ_i Σ_j twoT g i j`.

Root 2125 holds the rule of the two ends for families whose other indices at the two ends carry
single factors `X` (`rule_both`, `spin_step`); root 2119 holds the start from one end in a sea of
sums of spin characters (`spin_one_start`). Here the other indices carry any members of the cone.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.SpinOneByTheBondsFromItsTwoEnds4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.StartOfTheLinesOfALink4D (PP_update_add PP_update_mono PP_update_X_mul
  TP_self_one TP_le_const_add_sum_parts TP_mono_fam PP_eq_zero_of_alone)
open Aperanton.SpinOfALinkAtBothItsEnds4D (TP_symm TP_back othF_not_at)

noncomputable section

/-! ## Section 1. The square of `X`, the zero at an index, and a bond at the base of an index -/

/-- `X · X` is the polynomial of the spin one plus one. -/
theorem X_mul_X_eq : (X : ℝ[X]) * X = sP 2 + 1 := by
  have h : (X : ℝ[X]) * sP 1 = sP 2 + sP 0 := X_mul_sP_succ 0
  rw [sP_one, sP_zero] at h
  exact h

/-- With the zero polynomial at one index of the set, `PP` is zero. -/
theorem PP_update_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) : PP (Function.update P i 0) src dst W B = 0 := by
  have h := TP_update_zero P src dst W hi (src i) (src i) 1
  rw [TP_self_one] at h
  linarith

/-- **The rule of a bond that ends at the base of an index that carries `X`.** The term of the
index itself on the left is the integral again, and on the right it is the bond gone on to the
far site of the index, with `1` at the index. -/
theorem bond_rule_at_base {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (H : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) (hHg : H g = X) {u : Site3D M}
    (hu : src g ≠ u) (Y : SU2Group) :
    4 * TP H src dst W B u (src g) Y +
        ∑ j ∈ (atF src dst B (src g)).erase g,
          TP (Function.update H j (X * derivative (H j))) src dst W B u (src g) Y =
      2 * TP (Function.update H g 1) src dst W B u (dst g) (Y * W g) +
        2 * ∑ j ∈ (atF src dst B (src g)).erase g,
          TP (Function.update H j (derivative (H j))) src dst W B u
            (othF src dst (src g) j) (Y * holF src W (src g) j) := by
  have hgat : g ∈ atF src dst B (src g) := Finset.mem_filter.mpr ⟨hg, Or.inl rfl⟩
  have h := TP_open H src dst W hne hu Y
  rw [← Finset.add_sum_erase _ _ hgat, ← Finset.add_sum_erase _ _ hgat] at h
  have eg1 : Function.update H g (X * derivative (H g)) = H := by
    rw [hHg, derivative_X, mul_one]
    have e := Function.update_eq_self g H
    rw [hHg] at e
    exact e
  have eo : othF src dst (src g) g = dst g := othF_base src dst rfl
  have eh : holF src W (src g) g = W g := holF_base src W rfl
  rw [eg1, eo, eh, hHg, derivative_X] at h
  linarith

/-! ## Section 2. The rules at the two ends and the identity -/

/-- The bond from the base of `g` through `g` and `i` to the other site of `i`, with `X` at `g`
and `(P i)'` at `i`. -/
def farT {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (g i : ι) : ℝ :=
  TP (Function.update (Function.update P g X) i (derivative (P i))) src dst W B (src g)
    (othF src dst (dst g) i) (W g * holF src W (dst g) i)

/-- The bond from the other site of `i` through `i`, `g` and `j` to the other site of `j`, with
`X` at `g`, `(P i)'` at `i` and `(P j)'` at `j`. -/
def twoT {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (g i j : ι) : ℝ :=
  TP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
      (derivative (P j))) src dst W B (othF src dst (dst g) i) (othF src dst (src g) j)
    ((W g * holF src W (dst g) i)⁻¹ * holF src W (src g) j)

/-- **The rule at the far site of `g`.** -/
theorem spinOne_far_end {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) :
    4 * PP (Function.update P g (sP 2)) src dst W B +
        ∑ i ∈ (atF src dst B (dst g)).erase g,
          (PP (Function.update (Function.update P g (sP 2)) i (X * derivative (P i)))
              src dst W B +
            PP (Function.update (Function.update P g 1) i (X * derivative (P i)))
              src dst W B) =
      2 * ∑ i ∈ (atF src dst B (dst g)).erase g, farT P src dst W B g i := by
  have hsd : src g ≠ dst g := hne g hg
  have hds : dst g ≠ src g := fun h ↦ hsd h.symm
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have h := TP_open (Function.update P g X) src dst W hne hds (W g)
  rw [← Finset.add_sum_erase _ _ hgat, ← Finset.add_sum_erase _ _ hgat] at h
  have eg1 : Function.update (Function.update P g X) g
      (X * derivative ((Function.update P g X) g)) = Function.update P g X := by
    rw [Function.update_self, derivative_X, mul_one, Function.update_idem]
  have eg2 : Function.update (Function.update P g X) g
      (derivative ((Function.update P g X) g)) = Function.update P g 1 := by
    rw [Function.update_self, derivative_X, Function.update_idem]
  have eo : othF src dst (dst g) g = src g := othF_far src dst hsd
  have eh : W g * holF src W (dst g) g = 1 := by
    rw [holF_far src W hsd]
    exact mul_inv_cancel (W g)
  rw [eg1, eg2, eo, eh, TP_self_one] at h
  have hT0 : TP (Function.update P g X) src dst W B (src g) (dst g) (W g) =
      PP (Function.update P g (sP 2)) src dst W B + PP (Function.update P g 1) src dst W B := by
    rw [← PP_update_X_mul P src dst W hg X, X_mul_X_eq, PP_update_add P src dst W hg]
  have hL : ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g X) i
          (X * derivative ((Function.update P g X) i))) src dst W B (src g) (dst g) (W g) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        (PP (Function.update (Function.update P g (sP 2)) i (X * derivative (P i)))
            src dst W B +
          PP (Function.update (Function.update P g 1) i (X * derivative (P i)))
            src dst W B) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
    have hgi : g ≠ i := fun h ↦ hig h.symm
    rw [Function.update_of_ne hig, Function.update_comm hgi,
      ← PP_update_X_mul (Function.update P i (X * derivative (P i))) src dst W hg X, X_mul_X_eq,
      PP_update_add _ src dst W hg, Function.update_comm hig, Function.update_comm hig]
  have hR : ∑ i ∈ (atF src dst B (dst g)).erase g,
        TP (Function.update (Function.update P g X) i
          (derivative ((Function.update P g X) i))) src dst W B (src g)
          (othF src dst (dst g) i) (W g * holF src W (dst g) i) =
      ∑ i ∈ (atF src dst B (dst g)).erase g, farT P src dst W B g i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    unfold farT
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hT0, hL, hR] at h
  linarith

/-- **The rule at the base of `g`**, for the bond that has left the far site along `i`. -/
theorem spinOne_base_end {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B) {i : ι}
    (hi : i ∈ (atF src dst B (dst g)).erase g) (hia : ¬(src i = src g ∨ dst i = src g)) :
    4 * farT P src dst W B g i +
        ∑ j ∈ (atF src dst B (src g)).erase g,
          TP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
              (X * derivative (P j))) src dst W B (othF src dst (dst g) i) (src g)
            (W g * holF src W (dst g) i)⁻¹ =
      2 * PP (Function.update (Function.update P g 1) i (X * derivative (P i))) src dst W B +
        2 * ∑ j ∈ (atF src dst B (src g)).erase g, twoT P src dst W B g i j := by
  have hig : i ≠ g := Finset.ne_of_mem_erase hi
  have hgi : g ≠ i := fun h ↦ hig h.symm
  have hiat : i ∈ atF src dst B (dst g) := Finset.mem_of_mem_erase hi
  have hiB : i ∈ B := (Finset.mem_filter.mp hiat).1
  have hat : src i = dst g ∨ dst i = dst g := (Finset.mem_filter.mp hiat).2
  have hu : src g ≠ othF src dst (dst g) i := othF_not_at src dst hia
  have hjne : ∀ j ∈ (atF src dst B (src g)).erase g, j ≠ i := by
    intro j hj h
    rw [h] at hj
    exact hia (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
  have hFg : (Function.update (Function.update P g X) i (derivative (P i))) g = X := by
    rw [Function.update_of_ne hgi, Function.update_self]
  have h := bond_rule_at_base (Function.update (Function.update P g X) i (derivative (P i)))
    src dst W hne hg hFg hu ((W g * holF src W (dst g) i)⁻¹)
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
  have hL : ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
            (X * derivative
              ((Function.update (Function.update P g X) i (derivative (P i))) j)))
          src dst W B (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ =
      ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
            (X * derivative (P j))) src dst W B (othF src dst (dst g) i) (src g)
          (W g * holF src W (dst g) i)⁻¹ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (hjne j hj), Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hR : ∑ j ∈ (atF src dst B (src g)).erase g,
        TP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
            (derivative ((Function.update (Function.update P g X) i (derivative (P i))) j)))
          src dst W B (othF src dst (dst g) i) (othF src dst (src g) j)
          ((W g * holF src W (dst g) i)⁻¹ * holF src W (src g) j) =
      ∑ j ∈ (atF src dst B (src g)).erase g, twoT P src dst W B g i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    unfold twoT
    rw [Function.update_of_ne (hjne j hj), Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e1, eh, hA, hL, hR, ← hsym] at h
  exact h

/-- **The identity of the two ends.** -/
theorem spinOne_two_ends {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g)) :
    4 * PP (Function.update P g (sP 2)) src dst W B +
        ∑ i ∈ (atF src dst B (dst g)).erase g,
          PP (Function.update (Function.update P g (sP 2)) i (X * derivative (P i)))
            src dst W B +
        1 / 2 * ∑ i ∈ (atF src dst B (dst g)).erase g,
          ∑ j ∈ (atF src dst B (src g)).erase g,
            TP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
                (X * derivative (P j))) src dst W B (othF src dst (dst g) i) (src g)
              (W g * holF src W (dst g) i)⁻¹ =
      ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
        twoT P src dst W B g i j := by
  have h1 := spinOne_far_end P src dst W hne hg
  have h2 : ∑ i ∈ (atF src dst B (dst g)).erase g,
        (4 * farT P src dst W B g i +
          ∑ j ∈ (atF src dst B (src g)).erase g,
            TP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
                (X * derivative (P j))) src dst W B (othF src dst (dst g) i) (src g)
              (W g * holF src W (dst g) i)⁻¹) =
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        (2 * PP (Function.update (Function.update P g 1) i (X * derivative (P i)))
            src dst W B +
          2 * ∑ j ∈ (atF src dst B (src g)).erase g, twoT P src dst W B g i j) :=
    Finset.sum_congr rfl fun i hi ↦ spinOne_base_end P src dst W hne hg hi (hB i hi)
  rw [Finset.sum_add_distrib] at h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at h2
  linarith

/-! ## Section 3. The bounds -/

/-- The terms of the identity with `X (P i)'` at an index of the far site are not negative. -/
theorem sum_far_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hP : ∀ i ∈ B, SNN (P i)) (g : ι) :
    0 ≤ ∑ i ∈ (atF src dst B (dst g)).erase g,
      PP (Function.update (Function.update P g (sP 2)) i (X * derivative (P i)))
        src dst W B :=
  Finset.sum_nonneg fun i hi ↦ PP_nonneg_snn _ src dst W B
    (snn_update (snn_update hP g (SNN.sP_mem 2)) i
      (hP i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1).deriv_mem.X_mul_mem)

/-- The terms of the identity with `X (P j)'` at an index of the base are not negative. -/
theorem sum_base_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hP : ∀ i ∈ B, SNN (P i)) (g : ι) :
    0 ≤ ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
      TP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
          (X * derivative (P j))) src dst W B (othF src dst (dst g) i) (src g)
        (W g * holF src W (dst g) i)⁻¹ :=
  Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ TP_nonneg_snn _ src dst W B
    (snn_update (snn_update (snn_update hP g SNN.X_mem) i
        (hP i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1).deriv_mem) j
      (hP j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1).deriv_mem.X_mul_mem) _ _ _

/-- **Four times the integral with the spin one at `g` is at most the sum of the bonds through
`g` from its two ends.** -/
theorem four_PP_spinOne_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g)) :
    4 * PP (Function.update P g (sP 2)) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
        twoT P src dst W B g i j := by
  have h := spinOne_two_ends P src dst W hne hg hB
  have h1 := sum_far_nonneg P src dst W hP g
  have h2 := sum_base_nonneg P src dst W hP g
  linarith

/-- **The integral with the spin one at `g` is at most the sum of the integrals with `X (P i)'`
at an index of the far site.** -/
theorem PP_spinOne_le_sum_far {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i)))) :
    PP (Function.update P g (sP 2)) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        PP (Function.update (Function.update P g (sP 2)) i (X * derivative (P i)))
          src dst W B := by
  have hgat : g ∈ atF src dst B (dst g) := Finset.mem_filter.mpr ⟨hg, Or.inr rfl⟩
  have hSB : (atF src dst B (dst g)).erase g ⊆ B := fun i hi ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
  have hP2 : ∀ i ∈ B, SNN ((Function.update P g (sP 2)) i) := snn_update hP g (SNN.sP_mem 2)
  have hPi : ∀ i ∈ (atF src dst B (dst g)).erase g, (Function.update P g (sP 2)) i = P i :=
    fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hq2 : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN ((Function.update P g (sP 2)) i - C (s i)) := by
    intro i hi
    rw [hPi i hi]
    exact hq i hi
  have hL := TP_le_const_add_sum_parts src dst W (src g) (src g) 1 s hs
    ((atF src dst B (dst g)).erase g) hSB (Function.update P g (sP 2)) hP2 hq2
  simp only [TP_self_one] at hL
  have hzero : PP (fun i ↦ if i ∈ (atF src dst B (dst g)).erase g then C (s i)
      else (Function.update P g (sP 2)) i) src dst W B = 0 := by
    refine PP_eq_zero_of_alone _ src dst W hne hgat 1 ?_ ?_
    · have hgS : g ∉ (atF src dst B (dst g)).erase g := Finset.notMem_erase g _
      have e : (if g ∈ (atF src dst B (dst g)).erase g then C (s g)
          else (Function.update P g (sP 2)) g) = sP 2 := by
        rw [ite_eq_right hgS, Function.update_self]
      exact e
    · intro i hi
      exact ⟨s i, ite_eq_left hi⟩
  have hmono : ∀ i ∈ (atF src dst B (dst g)).erase g,
      PP (Function.update (Function.update P g (sP 2)) i
          ((Function.update P g (sP 2)) i - C (s i))) src dst W B ≤
        PP (Function.update (Function.update P g (sP 2)) i (X * derivative (P i)))
          src dst W B := by
    intro i hi
    rw [hPi i hi]
    exact PP_update_mono (Function.update P g (sP 2)) src dst W hP2 (hSB hi) (hx i hi)
  have hsum := Finset.sum_le_sum hmono
  rw [hzero, ← Finset.mul_sum] at hL
  linarith

/-- **Five times the integral with the spin one at `g` is at most the sum of the bonds through
`g` from its two ends**, with the constants at the far site alone. -/
theorem five_PP_spinOne_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g))
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i)))) :
    5 * PP (Function.update P g (sP 2)) src dst W B ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
        twoT P src dst W B g i j := by
  have h := spinOne_two_ends P src dst W hne hg hB
  have ha := PP_spinOne_le_sum_far P src dst W hne hP hg s hs hq hx
  have h2 := sum_base_nonneg P src dst W hP g
  linarith

/-- **The bond that has left the far site along `i`** is at most half the integral with `1` at
`g` and `X (P i)'` at `i`, plus the sum of the integrals with `X (P j)'` at an index of the
base. -/
theorem farT_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B) {i : ι}
    (hi : i ∈ (atF src dst B (dst g)).erase g) (hia : ¬(src i = src g ∨ dst i = src g))
    (s : ι → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hq : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j)))
    (hx : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (X * derivative (P j) - (P j - C (s j)))) :
    farT P src dst W B g i ≤
      1 / 2 * PP (Function.update (Function.update P g 1) i (X * derivative (P i)))
          src dst W B +
        ∑ j ∈ (atF src dst B (src g)).erase g,
          TP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
              (X * derivative (P j))) src dst W B (othF src dst (dst g) i) (src g)
            (W g * holF src W (dst g) i)⁻¹ := by
  have hig : i ≠ g := Finset.ne_of_mem_erase hi
  have hgi : g ≠ i := fun h ↦ hig h.symm
  have hiat : i ∈ atF src dst B (dst g) := Finset.mem_of_mem_erase hi
  have hiB : i ∈ B := (Finset.mem_filter.mp hiat).1
  have hat : src i = dst g ∨ dst i = dst g := (Finset.mem_filter.mp hiat).2
  have hu : src g ≠ othF src dst (dst g) i := othF_not_at src dst hia
  have hSB : (atF src dst B (src g)).erase g ⊆ B := fun j hj ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
  have hgS : g ∉ (atF src dst B (src g)).erase g := Finset.notMem_erase g _
  have hiS : i ∉ (atF src dst B (src g)).erase g := fun h ↦
    hia (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
  have hsymP : farT P src dst W B g i =
      TP (Function.update (Function.update P g X) i (derivative (P i))) src dst W B
        (othF src dst (dst g) i) (src g) (W g * holF src W (dst g) i)⁻¹ := by
    unfold farT
    exact TP_symm _ src dst W B _ _ _
  have hA := TP_back (Function.update P g 1) src dst W hiB hat (derivative (P i))
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ[X],
      F = Function.update (Function.update P g X) i (derivative (P i)) := ⟨_, rfl⟩
  rw [← hF] at hsymP
  have hFsnn : ∀ k ∈ B, SNN (F k) := by
    rw [hF]
    exact snn_update (snn_update hP g SNN.X_mem) i (hP i hiB).deriv_mem
  have hFg : F g = X := by
    rw [hF, Function.update_of_ne hgi, Function.update_self]
  have hFi : F i = derivative (P i) := by
    rw [hF, Function.update_self]
  have hFk : ∀ k : ι, k ≠ i → k ≠ g → F k = P k := by
    intro k hki hkg
    rw [hF, Function.update_of_ne hki, Function.update_of_ne hkg]
  have hjne : ∀ j ∈ (atF src dst B (src g)).erase g, j ≠ i := by
    intro j hj h
    rw [h] at hj
    exact hiS hj
  have hFj : ∀ j ∈ (atF src dst B (src g)).erase g, F j = P j := fun j hj ↦
    hFk j (hjne j hj) (Finset.ne_of_mem_erase hj)
  have hq' : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (F j - C (s j)) := by
    intro j hj
    rw [hFj j hj]
    exact hq j hj
  have hL := TP_le_const_add_sum_parts src dst W (othF src dst (dst g) i) (src g)
    ((W g * holF src W (dst g) i)⁻¹) s hs ((atF src dst B (src g)).erase g) hSB F hFsnn hq'
  obtain ⟨Fc, hFc⟩ : ∃ Fc : ι → ℝ[X], Fc = fun k ↦
      if k ∈ (atF src dst B (src g)).erase g then C (s k) else F k := ⟨_, rfl⟩
  rw [← hFc] at hL
  have hFcS : ∀ j ∈ (atF src dst B (src g)).erase g, Fc j = C (s j) := by
    intro j hj
    rw [hFc]
    exact ite_eq_left hj
  have hFcN : ∀ k : ι, k ∉ (atF src dst B (src g)).erase g → Fc k = F k := by
    intro k hk
    rw [hFc]
    exact ite_eq_right hk
  have hFcg : Fc g = X := by
    rw [hFcN g hgS, hFg]
  have hFcsnn : ∀ k ∈ B, SNN (Fc k) := by
    intro k hk
    by_cases hkS : k ∈ (atF src dst B (src g)).erase g
    · rw [hFcS k hkS]
      exact SNN.const_mem (hs k)
    · rw [hFcN k hkS]
      exact hFsnn k hk
  have hrule := bond_rule_at_base Fc src dst W hne hg hFcg hu ((W g * holF src W (dst g) i)⁻¹)
  have e1 : ∀ j ∈ (atF src dst B (src g)).erase g,
      TP (Function.update Fc j (X * derivative (Fc j))) src dst W B (othF src dst (dst g) i)
        (src g) (W g * holF src W (dst g) i)⁻¹ = 0 := by
    intro j hj
    rw [hFcS j hj, derivative_C, mul_zero]
    exact TP_update_zero Fc src dst W (hSB hj) _ _ _
  have e2 : ∀ j ∈ (atF src dst B (src g)).erase g,
      TP (Function.update Fc j (derivative (Fc j))) src dst W B (othF src dst (dst g) i)
        (othF src dst (src g) j) ((W g * holF src W (dst g) i)⁻¹ * holF src W (src g) j) =
        0 := by
    intro j hj
    rw [hFcS j hj, derivative_C]
    exact TP_update_zero Fc src dst W (hSB hj) _ _ _
  have eh : (W g * holF src W (dst g) i)⁻¹ * W g = (holF src W (dst g) i)⁻¹ := by
    rw [mul_inv_rev, inv_mul_cancel_right]
  rw [Finset.sum_eq_zero e1, Finset.sum_eq_zero e2, eh] at hrule
  have hcmp : TP (Function.update Fc g 1) src dst W B (othF src dst (dst g) i) (dst g)
      (holF src W (dst g) i)⁻¹ ≤
      TP (Function.update (Function.update P g 1) i (derivative (P i))) src dst W B
        (othF src dst (dst g) i) (dst g) (holF src W (dst g) i)⁻¹ := by
    refine TP_mono_fam src dst W (snn_update hFcsnn g SNN.one_mem)
      (snn_update (snn_update hP g SNN.one_mem) i (hP i hiB).deriv_mem) ?_ _ _ _
    intro k hk
    by_cases hkg : k = g
    · rw [hkg, Function.update_self, Function.update_of_ne hgi, Function.update_self, sub_self]
      exact SNN.zero
    · by_cases hki : k = i
      · rw [hki, Function.update_self, Function.update_of_ne hig, hFcN i hiS, hFi, sub_self]
        exact SNN.zero
      · rw [Function.update_of_ne hki, Function.update_of_ne hkg, Function.update_of_ne hkg]
        by_cases hkS : k ∈ (atF src dst B (src g)).erase g
        · rw [hFcS k hkS]
          exact hq k hkS
        · rw [hFcN k hkS, hFk k hki hkg, sub_self]
          exact SNN.zero
  have hmono : ∀ j ∈ (atF src dst B (src g)).erase g,
      TP (Function.update F j (F j - C (s j))) src dst W B (othF src dst (dst g) i) (src g)
          (W g * holF src W (dst g) i)⁻¹ ≤
        TP (Function.update F j (X * derivative (P j))) src dst W B (othF src dst (dst g) i)
          (src g) (W g * holF src W (dst g) i)⁻¹ := by
    intro j hj
    rw [hFj j hj]
    exact TP_update_mono F src dst W hFsnn (hSB hj) (hx j hj) _ _ _
  have hsum := Finset.sum_le_sum hmono
  rw [hsymP]
  subst hF
  linarith

/-- **THE STATEMENT. Twenty-five times the integral with the spin one at `g` is at most four
times the sum of the bonds through `g` from its two ends.** -/
theorem PP_spinOne_le_two_ends {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {g : ι} (hg : g ∈ B)
    (hB : ∀ i ∈ (atF src dst B (dst g)).erase g, ¬(src i = src g ∨ dst i = src g))
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atF src dst B (dst g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atF src dst B (dst g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i))))
    (hqa : ∀ j ∈ (atF src dst B (src g)).erase g, SNN (P j - C (s j)))
    (hxa : ∀ j ∈ (atF src dst B (src g)).erase g,
      SNN (X * derivative (P j) - (P j - C (s j)))) :
    25 * PP (Function.update P g (sP 2)) src dst W B ≤
      4 * ∑ i ∈ (atF src dst B (dst g)).erase g, ∑ j ∈ (atF src dst B (src g)).erase g,
        twoT P src dst W B g i j := by
  have hid := spinOne_two_ends P src dst W hne hg hB
  have h1 := spinOne_far_end P src dst W hne hg
  have ha := PP_spinOne_le_sum_far P src dst W hne hP hg s hs hq hx
  have hb : ∑ i ∈ (atF src dst B (dst g)).erase g, farT P src dst W B g i ≤
      ∑ i ∈ (atF src dst B (dst g)).erase g,
        (1 / 2 * PP (Function.update (Function.update P g 1) i (X * derivative (P i)))
            src dst W B +
          ∑ j ∈ (atF src dst B (src g)).erase g,
            TP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
                (X * derivative (P j))) src dst W B (othF src dst (dst g) i) (src g)
              (W g * holF src W (dst g) i)⁻¹) :=
    Finset.sum_le_sum fun i hi ↦
      farT_le P src dst W hne hP hg hi (hB i hi) s hs hqa hxa
  rw [Finset.sum_add_distrib] at h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  linarith

end

end Aperanton.SpinOneByTheBondsFromItsTwoEnds4D
