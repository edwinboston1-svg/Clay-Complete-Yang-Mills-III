/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NetArrivalOfABondThroughTheLinksOfASliceOfSU2ByTheClosingTermsOfItsWalks4D
import Aperanton.SpinOneOfAFamilyOfSU2ByTheNetArrivalsAtItsBaseOfTheBondsFromItsFarSite4D

/-!
# The spin one at a link of the slice of SU(2), by the closing terms of the walks of its first
# strand

Namespace `Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D`.

The links of the slice carry members `P e` with no term of the step straight back
(`Good (P e) (s e)`, root 2254); `g` is a link of which no other link at the far site has an end
at the base.

* `farWalk g i`, `walkVal_farWalk`: the walk from the other site of a link `i` at the far site
  of `g`, through `i` and back along `g` to the base of `g`.
* `linkPP_spin_one_le_sum_arrX`: the statement of root 2202 for the links of the slice, at a
  field `V`: `25 · linkPP (P with S₂ at g) V` is at most twice the sum over the links `i ≠ g` at
  the far site and `j ≠ g` at the base of the net arrivals through `j` of the bond along
  `farWalk g i`, in the family with `X` at `g` and `(P i)'` at `i`.
* `good_derivative`: the derivative of a member with no term of the step straight back is
  such a member.
* `continuous_closSum`: the closing terms of root 2254 are continuous in the field.
* `linkPP_spin_one_le_sum_closSum`: THE STATEMENT AT A FIELD.

      25 · linkPP (P with S₂ at g) V ≤ 2 · Σ_i Σ_j closSum n (X at g, (P i)' at i)
                                          (the other site of i) (the base of g) (farWalk g i) j V

  for every `n` from the measures `famDeg` of the families with `X` at `g` and `(P i)'` at `i`
  on.
* `wmean_linkPP_spin_one_le_sum_closSum`: THE STATEMENT UNDER THE MEAN over the slice with the
  weight `w` of the squares and a factor `Φ V` that is continuous and not negative.

THE FIELD IT WORKS TOWARDS: the hypothesis (hA) of `su2_first_rung_from_tenth_of_spin_one_sea`
(root 2225): the mean of `linkPP` with the spin one at a link in the sea `1 + c₁ X + c₂ S₂` is
at most `2/25` of the sum over the 25 pairs of links at the two ends of the closing terms of the
walks of the first strand; the closing terms hold the square of the character of the closed
walk and `linkPP` of the family that the walk leaves.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D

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
open Aperanton.NetArrivalWithTheWholeTermOfX4D
open Aperanton.NetArrivalThroughTheLinks4D
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.SpinOneByTheNetArrivalsAtItsBase4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The start of root 2202 for the links of the slice -/

/-- The walk from the other site of `i` through `i` and back along `g` to the base of `g`. -/
def farWalk {M : Fin 3 → ℕ} (g i : Link3D M) : List (Step M) :=
  revWalk ([(g, false)] ++ [(i, stB (far g) i)])

theorem walkVal_farWalk {M : Fin 3 → ℕ} (g i : Link3D M) (V : Link3D M → SU2Group) :
    walkVal (farWalk g i) V = (V g * holL V (far g) i)⁻¹ := by
  unfold farWalk
  rw [walkVal_revWalk_inv, walkVal_step, walkVal_single]

/-- **The spin one at a link by the net arrivals at its base of the bonds from its far site, at
a field of the slice** (root 2202 for the links). -/
theorem linkPP_spin_one_le_sum_arrX {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (g : Link3D M)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1))
    (s : Link3D M → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (P i - C (s i)))
    (hx : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i))))
    (hqa : ∀ j ∈ (atS Finset.univ g.1).erase g, SNN (P j - C (s j)))
    (V : Link3D M → SU2Group) :
    25 * linkPP (Function.update P g (sP 2)) V ≤
      2 * ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        linkArrX (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) s j V := by
  have h := PP_spinOne_le_sum_netArrX P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (Finset.mem_univ g) hB s hs hq hx hqa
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

/-! ## Section 2. The closing terms: the derivative of a member, and continuity -/

/-- The derivative of a member with no term of the step straight back is such a member. -/
theorem good_derivative {Q : ℝ[X]} {s : ℝ} (h : Good Q s) :
    ∃ s' : ℝ, Good (derivative Q) s' := by
  cases h with
  | const k hk =>
    have e : (0 : ℝ[X]) = C 0 := C_0.symm
    refine ⟨0, ?_⟩
    rw [derivative_C, e]
    exact Good.const 0 le_rfl
  | step Q s s' _ _ _ _ _ h' => exact ⟨s', h'⟩

/-- The closing terms of the walks are continuous in the field of the slice. -/
theorem continuous_closSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] :
    ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (a c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Continuous fun V : Link3D M → SU2Group ↦ closSum n P a c p i V := by
  intro n
  induction n with
  | zero =>
    intro P a c p i
    have e : (fun V : Link3D M → SU2Group ↦ closSum 0 P a c p i V) = fun _ ↦ (0 : ℝ) := by
      funext V
      rw [closSum]
    rw [e]
    exact continuous_const
  | succ m ih =>
    intro P a c p i
    have hs : Continuous fun V : Link3D M → SU2Group ↦
        ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          closSum m (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) k V :=
      continuous_finsetSum _ fun k _ ↦ ih _ a (oth c i) _ k
    by_cases hua : oth c i = a
    · have e : (fun V : Link3D M → SU2Group ↦ closSum (m + 1) P a c p i V) = fun V ↦
          χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
              linkPP (Function.update P i (derivative (P i))) V +
            1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update P i (derivative (P i))) a (oth c i)
                (p ++ [(i, stB c i)]) k V := by
        funext V
        rw [closSum, ite_eq_left hua]
      rw [e]
      exact (continuous_sq_linkPP _ _).add (continuous_const.mul hs)
    · have e : (fun V : Link3D M → SU2Group ↦ closSum (m + 1) P a c p i V) = fun V ↦
          0 + 1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update P i (derivative (P i))) a (oth c i)
                (p ++ [(i, stB c i)]) k V := by
        funext V
        rw [closSum, ite_eq_right hua]
      rw [e]
      exact continuous_const.add (continuous_const.mul hs)

/-! ## Section 3. The spin one at a link by the closing terms of its first strand -/

/-- **THE STATEMENT AT A FIELD. The spin one at a link is at most `2/25` of the closing terms of
the walks of its first strand.** -/
theorem linkPP_spin_one_le_sum_closSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (s : Link3D M → ℝ)
    (hP : ∀ e, Good (P e) (s e)) (g : Link3D M)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1)) (n : ℕ)
    (hn : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      famDeg (Function.update (Function.update P g X) i (derivative (P i))) ≤ n)
    (V : Link3D M → SU2Group) :
    25 * linkPP (Function.update P g (sP 2)) V ≤
      2 * ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        closSum n (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) j V := by
  have h := linkPP_spin_one_le_sum_arrX hloop P (fun e ↦ (hP e).snn) g hB s
    (fun i ↦ (hP i).nonneg) (fun i _ ↦ (hP i).sub_snn) (fun i _ ↦ (hP i).x_snn)
    (fun j _ ↦ (hP j).sub_snn) V
  have hle : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        linkArrX (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) s j V ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        closSum n (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) j V := by
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨si, hsi⟩ := good_derivative (hP i)
    have hig : i ≠ g := Finset.ne_of_mem_erase hi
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

/-- **THE STATEMENT UNDER THE MEAN.** With the weight `w` of the squares and a factor `Φ` that is
continuous and not negative. -/
theorem wmean_linkPP_spin_one_le_sum_closSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (P : Link3D M → ℝ[X]) (s : Link3D M → ℝ) (hP : ∀ e, Good (P e) (s e)) (g : Link3D M)
    (hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1)) (n : ℕ)
    (hn : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      famDeg (Function.update (Function.update P g X) i (derivative (P i))) ≤ n) :
    25 * wmean w Φ (fun V ↦ linkPP (Function.update P g (sP 2)) V) ≤
      2 * ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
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
  have hmono : wmean w Φ (fun V ↦ 25 * linkPP (Function.update P g (sP 2)) V) ≤
      wmean w Φ (fun V ↦ 2 * ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          closSum n (Function.update (Function.update P g X) i (derivative (P i)))
            (oth (far g) i) g.1 (farWalk g i) j V) :=
    wmean_mono hw hw0 hΦ hΦ0
      (continuous_const.mul (continuous_linkPP (Function.update P g (sP 2))))
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hin i))
      (fun V ↦ linkPP_spin_one_le_sum_closSum hloop P s hP g hB n hn V)
  have e0 : wmean w Φ (fun V ↦ 25 * linkPP (Function.update P g (sP 2)) V) =
      25 * wmean w Φ (fun V ↦ linkPP (Function.update P g (sP 2)) V) :=
    wmean_const_mul w Φ (fun V ↦ linkPP (Function.update P g (sP 2)) V) 25
  have e1 : wmean w Φ (fun V ↦ 2 * ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          closSum n (Function.update (Function.update P g X) i (derivative (P i)))
            (oth (far g) i) g.1 (farWalk g i) j V) =
      2 * wmean w Φ (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          closSum n (Function.update (Function.update P g X) i (derivative (P i)))
            (oth (far g) i) g.1 (farWalk g i) j V) :=
    wmean_const_mul w Φ (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
      ∑ j ∈ (atS Finset.univ g.1).erase g,
        closSum n (Function.update (Function.update P g X) i (derivative (P i)))
          (oth (far g) i) g.1 (farWalk g i) j V) 2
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
  rw [e0, e1, e2] at hmono
  exact hmono

end

end Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D
