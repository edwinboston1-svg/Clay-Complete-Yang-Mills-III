/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RulesOfABondThroughTheLinksOfASliceOfSU2AgainstTheWeightOfTheSlice4D
import Aperanton.SpinOneAtAnIndexOfAFamilyOfSU2ByTheBondsFromItsTwoEndsWithNoTermOfTheFirstOrder4D

/-!
# The spin one at a link of the slice of SU(2), by the bonds through it from its two ends

Namespace `Aperanton.SpinOneAtALinkByItsTwoEnds4D`.

The links of the slice carry sums `P e` of the polynomials of the spins with coefficients that
are not negative; `linkPP P V` is the integral over the gauge members of the factors of the
links at the field `V` of the slice and `linkTP P a c p V` the same with a bond from `a` to `c`
along the walk `p` (root 2165). A link `g` carries the polynomial of the spin one, and no other
link at the far site of `g` has an end at its base.

* `thruWalk g i j`: the walk from the other site of `i` through `i`, back along `g` and through
  `j` to the other site of `j`; `walkVal_thruWalk`: its member of the group.
* `thruTP P g i j V`: the integral with `X` at `g`, `(P i)'` at `i`, `(P j)'` at `j` and the
  bond along `thruWalk g i j`; `twoT_link`: it is `twoT` of root 2197 for the family of the links.
* `linkPP_spin_one_two_ends`: at every field `V`,
  `25 · linkPP P V ≤ 4 · Σ_i Σ_j thruTP P g i j V`, the sums over the links `i ≠ g` at the far
  site of `g` and `j ≠ g` at its base, with constants `s e ≥ 0` such that `P e − s e` and
  `X (P e)' − (P e − s e)` are in the cone at those links.
* `wmean_linkPP_spin_one_two_ends_le`: THE STATEMENT, the same against the weight of the slice:
  `25 · wmean (linkPP P) ≤ 4 · Σ_i Σ_j wmean (thruTP P g i j)`.

Root 2165 holds the start from the far end alone (`wmean_linkPP_spin_one_le`).

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.SpinOneAtALinkByItsTwoEnds4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.SpinOneByTheBondsFromItsTwoEnds4D (twoT PP_spinOne_le_two_ends)

noncomputable section

local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The walk through a link from its two ends -/

/-- The walk from the other site of `i` through `i`, back along `g`, and through `j` to the other
site of `j`. -/
def thruWalk {M : Fin 3 → ℕ} (g i j : Link3D M) : List (Step M) :=
  revWalk ([(g, false)] ++ [(i, stB (far g) i)]) ++ [(j, stB g.1 j)]

theorem walkVal_thruWalk {M : Fin 3 → ℕ} (g i j : Link3D M) (V : Link3D M → SU2Group) :
    walkVal (thruWalk g i j) V = (V g * holL V (far g) i)⁻¹ * holL V g.1 j := by
  unfold thruWalk
  rw [walkVal_step, walkVal_revWalk_inv, walkVal_step, walkVal_single]

/-- The integral with `X` at `g`, `(P i)'` at `i`, `(P j)'` at `j` and the bond from the other
site of `i` to the other site of `j` through `i`, `g` and `j`. -/
def thruTP {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X]) (g i j : Link3D M)
    (V : Link3D M → SU2Group) : ℝ :=
  linkTP (Function.update (Function.update (Function.update P g X) i (derivative (P i))) j
    (derivative (P j))) (oth (far g) i) (oth g.1 j) (thruWalk g i j) V

theorem continuous_thruTP {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (g i j : Link3D M) : Continuous fun V : Link3D M → SU2Group ↦ thruTP P g i j V :=
  continuous_linkTP _ _ _ _

/-- The bond of root 2197 through an index from its two ends, for the family of the links. -/
theorem twoT_link {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (g i j : Link3D M) (V : Link3D M → SU2Group) :
    twoT P (fun e : Link3D M ↦ e.1) far V Finset.univ g i j = thruTP P g i j V := by
  unfold twoT thruTP linkTP
  rw [walkVal_thruWalk]
  rfl

/-! ## Section 2. The spin one at a link -/

/-- **The spin one at a link by the bonds through it from its two ends, at a field of the
slice.** -/
theorem linkPP_spin_one_two_ends {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (g : Link3D M) (hPg : P g = sP 2)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
    (s : Link3D M → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i))))
    (hqa : ∀ j ∈ (atS Finset.univ g.1).erase g, SNN (P j - C (s j)))
    (hxa : ∀ j ∈ (atS Finset.univ g.1).erase g,
      SNN (X * derivative (P j) - (P j - C (s j))))
    (V : Link3D M → SU2Group) :
    25 * linkPP P V ≤
      4 * ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        thruTP P g i j V := by
  have h := PP_spinOne_le_two_ends P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (Finset.mem_univ g) hB s hs hq hx hqa hxa
  have eP : Function.update P g (sP 2) = P := by
    rw [← hPg]
    exact Function.update_eq_self g P
  rw [eP] at h
  have e : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        thruTP P g i j V =
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        twoT P (fun e : Link3D M ↦ e.1) far V Finset.univ g i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (twoT_link P g i j V).symm
  unfold linkPP
  rw [e]
  exact h

/-- **THE STATEMENT. The spin one at a link by the bonds through it from its two ends, against
the weight of the slice.** -/
theorem wmean_linkPP_spin_one_two_ends_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) (P : Link3D M → ℝ[X])
    (hP : ∀ e, SNN (P e)) (g : Link3D M) (hPg : P g = sP 2)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
    (s : Link3D M → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i))))
    (hqa : ∀ j ∈ (atS Finset.univ g.1).erase g, SNN (P j - C (s j)))
    (hxa : ∀ j ∈ (atS Finset.univ g.1).erase g,
      SNN (X * derivative (P j) - (P j - C (s j)))) :
    25 * wmean w (fun _ ↦ 1) (fun V ↦ linkPP P V) ≤
      4 * ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean w (fun _ ↦ 1) (fun V ↦ thruTP P g i j V) := by
  have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  have hΦ0 : ∀ _ : Link3D M → SU2Group, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hin : ∀ i : Link3D M, Continuous fun V : Link3D M → SU2Group ↦
      ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP P g i j V := fun i ↦
    continuous_finsetSum _ fun j _ ↦ continuous_thruTP P g i j
  have hmono : wmean w (fun _ ↦ 1) (fun V ↦ 25 * linkPP P V) ≤
      wmean w (fun _ ↦ 1) (fun V ↦ 4 * ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP P g i j V) :=
    wmean_mono hw hw0 hΦc hΦ0
      (continuous_const.mul (continuous_linkPP P))
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hin i))
      (fun V ↦ linkPP_spin_one_two_ends hloop P hP g hPg hB s hs hq hx hqa hxa V)
  have e0 : wmean w (fun _ ↦ 1) (fun V ↦ 25 * linkPP P V) =
      25 * wmean w (fun _ ↦ 1) (fun V ↦ linkPP P V) :=
    wmean_const_mul w (fun _ ↦ 1) (fun V ↦ linkPP P V) 25
  have e1 : wmean w (fun _ ↦ 1) (fun V ↦ 4 * ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP P g i j V) =
      4 * wmean w (fun _ ↦ 1) (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP P g i j V) :=
    wmean_const_mul w (fun _ ↦ 1) (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
      ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP P g i j V) 4
  have e2 : wmean w (fun _ ↦ 1) (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP P g i j V) =
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean w (fun _ ↦ 1) (fun V ↦ thruTP P g i j V) :=
    (wmean_sum hw hΦc ((atS Finset.univ (far g)).erase g)
      (fun i V ↦ ∑ j ∈ (atS Finset.univ g.1).erase g, thruTP P g i j V) hin).trans
      (Finset.sum_congr rfl fun i _ ↦
        wmean_sum hw hΦc ((atS Finset.univ g.1).erase g) (fun j V ↦ thruTP P g i j V)
          fun j ↦ continuous_thruTP P g i j)
  rw [e0, e1, e2] at hmono
  exact hmono

end

end Aperanton.SpinOneAtALinkByItsTwoEnds4D
