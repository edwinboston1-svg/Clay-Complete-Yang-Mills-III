/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpinOneAtALinkOfTheSliceOfSU2ByTheClosingTermsOfTheWalksOfItsFirstStrand4D

/-!
# The closing terms of the walks of a bond of SU(2) under the mean, by a potential of numbers

Namespace `Aperanton.ClosingTermsUnderTheMeanByAPotential4D`.

`closSum n P a c p i V` is the sum of the closing terms of the walks of a bond that leaves the
site `c` through the link `i` (root 2254): at every arrival at the first site `a`, the square of
the character of the closed walk times `linkPP` of the family with the derivatives taken along
the walk, one half for every step after the first.

* `potSum n κ P a c p i`: THE POTENTIAL OF NUMBERS. The same sum with a number `κ P' p'` in the
  place of every closing term, for the family `P'` and the closed walk `p'` of the closing.
* `wmean_closSum_le_potSum`: THE CLOSING TERMS UNDER THE MEAN. For a property `Inv P c p` of the
  family, the end of the walk and the walk that every step keeps, and numbers `κ` with
  `wmean w Φ (χ(p)² · linkPP P) ≤ κ P p` at every state with the property whose walk ends at
  `a`: `wmean w Φ (closSum n P a c p i) ≤ potSum n κ P a c p i`.
* `potSum_le_of_superSolution`: THE COMPARISON. If a function `G` of the state is not negative
  and, at every state with the property, is at least the closing number of the step through `i`
  plus one half of the sum of its values after that step over the other links, then
  `potSum n κ P a c p i ≤ G P c p i` at every depth `n`.
* `linkPP_X_le_quarter_sum_closSum`, `wmean_linkPP_X_le_quarter_sum_closSum`: THE SECOND STRAND.
  A family with the single character `X` at a link `g` is a bond along `g` in the family with
  `1` at `g`: four times `linkPP` is at most the sum over the links `k` at the far site of `g`
  of the closing terms of the walks of that bond; the same under the mean with a factor `Φ`.
* `wmean_mul_factor`: a factor of the function under the mean is a factor of the weight.

THE FIELD IT WORKS TOWARDS: the hypothesis (hA) of `su2_first_rung_from_tenth_of_spin_one_sea`
(root 2225). With root 2258 the spin one at a link is at most `2/25` of the means of the closing
terms of the first strand; by `wmean_closSum_le_potSum` those are at most a potential of
numbers, where the number of a closing of the first strand that has left `X` at `g` is one
quarter of the potentials of the second strand under the factor of the first closed walk
(`wmean_linkPP_X_le_quarter_sum_closSum`, `wmean_mul_factor`), and the number of a last closing
is the split sum of root 2262. What is then left of (hA) is a function `G` for
`potSum_le_of_superSolution`: the numbers of the walks.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.ClosingTermsUnderTheMeanByAPotential4D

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
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The potential of numbers -/

/-- **The potential of numbers**: the sum of the closing terms of the walks with a number
`κ P' p'` in the place of every closing term. -/
def potSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] :
    ℕ → ((Link3D M → ℝ[X]) → List (Step M) → ℝ) → (Link3D M → ℝ[X]) → Site3D M → Site3D M →
      List (Step M) → Link3D M → ℝ
  | 0, _, _, _, _, _, _ => 0
  | n + 1, κ, P, a, c, p, i =>
    (if oth c i = a then
        κ (Function.update P i (derivative (P i))) (p ++ [(i, stB c i)])
      else 0) +
      1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        potSum n κ (Function.update P i (derivative (P i))) a (oth c i)
          (p ++ [(i, stB c i)]) k

/-- **The closing terms under the mean are at most the potential of numbers.** -/
theorem wmean_closSum_le_potSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q))
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (a : Site3D M)
    (κ : (Link3D M → ℝ[X]) → List (Step M) → ℝ)
    (Inv : (Link3D M → ℝ[X]) → Site3D M → List (Step M) → Prop)
    (hstep : ∀ (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c →
        Inv (Function.update P i (derivative (P i))) (oth c i) (p ++ [(i, stB c i)]))
    (hclose : ∀ (P : Link3D M → ℝ[X]) (p : List (Step M)), Inv P a p →
      wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) ≤ κ P p) :
    ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c →
        wmean w Φ (fun V ↦ closSum n P a c p i V) ≤ potSum n κ P a c p i := by
  intro n
  induction n with
  | zero =>
    intro P c p i _ _
    have e : (fun V : Link3D M → SU2Group ↦ closSum 0 P a c p i V) = fun _ ↦ (0 : ℝ) := by
      funext V
      rw [closSum]
    rw [e, potSum]
    unfold wmean
    simp
  | succ m ih =>
    intro P c p i hI hi
    have hI' := hstep P c p i hI hi
    have hc : ∀ k : Link3D M, Continuous fun V : Link3D M → SU2Group ↦
        closSum m (Function.update P i (derivative (P i))) a (oth c i)
          (p ++ [(i, stB c i)]) k V := fun k ↦
      continuous_closSum m _ a (oth c i) _ k
    have hs : Continuous fun V : Link3D M → SU2Group ↦
        ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          closSum m (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) k V :=
      continuous_finsetSum _ fun k _ ↦ hc k
    have e1 : wmean w Φ (fun V ↦ ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          closSum m (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) k V) =
        ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          wmean w Φ (fun V ↦ closSum m (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) k V) :=
      wmean_sum hw hΦ ((atS Finset.univ (oth c i)).erase i)
        (fun k V ↦ closSum m (Function.update P i (derivative (P i))) a (oth c i)
          (p ++ [(i, stB c i)]) k V) hc
    have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          wmean w Φ (fun V ↦ closSum m (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) k V) ≤
        ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          potSum m κ (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) k :=
      Finset.sum_le_sum fun k hk ↦ ih _ (oth c i) _ k hI' (Finset.mem_of_mem_erase hk)
    have e3 : wmean w Φ (fun V ↦ 1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          closSum m (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) k V) =
        1 / 2 * wmean w Φ (fun V ↦ ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          closSum m (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) k V) :=
      wmean_const_mul w Φ (fun V ↦ ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        closSum m (Function.update P i (derivative (P i))) a (oth c i)
          (p ++ [(i, stB c i)]) k V) (1 / 2)
    by_cases hua : oth c i = a
    · have e : (fun V : Link3D M → SU2Group ↦ closSum (m + 1) P a c p i V) = fun V ↦
          χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
              linkPP (Function.update P i (derivative (P i))) V +
            1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update P i (derivative (P i))) a (oth c i)
                (p ++ [(i, stB c i)]) k V := by
        funext V
        rw [closSum, ite_eq_left hua]
      have hIa : Inv (Function.update P i (derivative (P i))) a (p ++ [(i, stB c i)]) := by
        rw [← hua]
        exact hI'
      have hcl := hclose _ _ hIa
      have e2 : wmean w Φ (fun V ↦ χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
              linkPP (Function.update P i (derivative (P i))) V +
            1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update P i (derivative (P i))) a (oth c i)
                (p ++ [(i, stB c i)]) k V) =
          wmean w Φ (fun V ↦ χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
              linkPP (Function.update P i (derivative (P i))) V) +
            wmean w Φ (fun V ↦ 1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update P i (derivative (P i))) a (oth c i)
                (p ++ [(i, stB c i)]) k V) :=
        wmean_add hw hΦ (continuous_sq_linkPP _ _) (continuous_const.mul hs)
      rw [e, e2, e3, e1, potSum, ite_eq_left hua]
      linarith
    · have e : (fun V : Link3D M → SU2Group ↦ closSum (m + 1) P a c p i V) = fun V ↦
          1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
            closSum m (Function.update P i (derivative (P i))) a (oth c i)
              (p ++ [(i, stB c i)]) k V := by
        funext V
        rw [closSum, ite_eq_right hua, zero_add]
      rw [e, e3, e1, potSum, ite_eq_right hua, zero_add]
      linarith

/-- **The comparison of the potential of numbers with a function that dominates its steps.** -/
theorem potSum_le_of_superSolution {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (a : Site3D M)
    (κ : (Link3D M → ℝ[X]) → List (Step M) → ℝ)
    (Inv : (Link3D M → ℝ[X]) → Site3D M → List (Step M) → Prop)
    (hstep : ∀ (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c →
        Inv (Function.update P i (derivative (P i))) (oth c i) (p ++ [(i, stB c i)]))
    (G : (Link3D M → ℝ[X]) → Site3D M → List (Step M) → Link3D M → ℝ)
    (hG0 : ∀ (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      0 ≤ G P c p i)
    (hG : ∀ (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c →
        (if oth c i = a then
            κ (Function.update P i (derivative (P i))) (p ++ [(i, stB c i)])
          else 0) +
          1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
            G (Function.update P i (derivative (P i))) (oth c i) (p ++ [(i, stB c i)]) k ≤
        G P c p i) :
    ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Inv P c p → i ∈ atS Finset.univ c → potSum n κ P a c p i ≤ G P c p i := by
  intro n
  induction n with
  | zero =>
    intro P c p i _ _
    rw [potSum]
    exact hG0 P c p i
  | succ m ih =>
    intro P c p i hI hi
    have hI' := hstep P c p i hI hi
    have h1 := hG P c p i hI hi
    have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          potSum m κ (Function.update P i (derivative (P i))) a (oth c i)
            (p ++ [(i, stB c i)]) k ≤
        ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          G (Function.update P i (derivative (P i))) (oth c i) (p ++ [(i, stB c i)]) k :=
      Finset.sum_le_sum fun k hk ↦ ih _ (oth c i) _ k hI' (Finset.mem_of_mem_erase hk)
    rw [potSum]
    linarith

/-! ## Section 2. The second strand: the bond along a link that carries `X` -/

/-- **A family with `X` at a link by the closing terms of the bond along the link, at a field of
the slice.** -/
theorem linkPP_X_le_quarter_sum_closSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (V : Link3D M → SU2Group) (n : ℕ)
    (P : Link3D M → ℝ[X]) (s : Link3D M → ℝ) (g : Link3D M) (hPg : P g = X)
    (hP : ∀ e, Good (Function.update P g 1 e) (s e))
    (hn : famDeg (Function.update P g 1) ≤ n) :
    4 * linkPP P V ≤
      ∑ k ∈ atS Finset.univ (far g),
        closSum n (Function.update P g 1) g.1 (far g) [(g, false)] k V := by
  rw [linkPP_eq_linkTP_of_X P g hPg V]
  exact four_linkTP_le_closSum_open hloop V n _ s hP hn (hloop g) [(g, false)]

/-- **The same under the mean**, with a factor `Φ` that is continuous and not negative. -/
theorem wmean_linkPP_X_le_quarter_sum_closSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V) (n : ℕ)
    (P : Link3D M → ℝ[X]) (s : Link3D M → ℝ) (g : Link3D M) (hPg : P g = X)
    (hP : ∀ e, Good (Function.update P g 1 e) (s e))
    (hn : famDeg (Function.update P g 1) ≤ n) :
    4 * wmean w Φ (fun V ↦ linkPP P V) ≤
      ∑ k ∈ atS Finset.univ (far g),
        wmean w Φ (fun V ↦ closSum n (Function.update P g 1) g.1 (far g) [(g, false)] k V) := by
  have hc : ∀ k : Link3D M, Continuous fun V : Link3D M → SU2Group ↦
      closSum n (Function.update P g 1) g.1 (far g) [(g, false)] k V := fun k ↦
    continuous_closSum n _ _ _ _ k
  have hmono : wmean w Φ (fun V ↦ 4 * linkPP P V) ≤
      wmean w Φ (fun V ↦ ∑ k ∈ atS Finset.univ (far g),
        closSum n (Function.update P g 1) g.1 (far g) [(g, false)] k V) :=
    wmean_mono hw hw0 hΦ hΦ0 (continuous_const.mul (continuous_linkPP P))
      (continuous_finsetSum _ fun k _ ↦ hc k)
      (fun V ↦ linkPP_X_le_quarter_sum_closSum hloop V n P s g hPg hP hn)
  have e0 : wmean w Φ (fun V ↦ 4 * linkPP P V) = 4 * wmean w Φ (fun V ↦ linkPP P V) :=
    wmean_const_mul w Φ (fun V ↦ linkPP P V) 4
  have e1 : wmean w Φ (fun V ↦ ∑ k ∈ atS Finset.univ (far g),
        closSum n (Function.update P g 1) g.1 (far g) [(g, false)] k V) =
      ∑ k ∈ atS Finset.univ (far g),
        wmean w Φ (fun V ↦ closSum n (Function.update P g 1) g.1 (far g) [(g, false)] k V) :=
    wmean_sum hw hΦ (atS Finset.univ (far g))
      (fun k V ↦ closSum n (Function.update P g 1) g.1 (far g) [(g, false)] k V) hc
  rw [e0, e1] at hmono
  exact hmono

/-- A factor of the function under the mean is a factor of the weight. -/
theorem wmean_mul_factor {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (Φ θ F : (Link3D M → SU2Group) → ℝ) :
    wmean w Φ (fun V ↦ θ V * F V) = wmean w (fun V ↦ Φ V * θ V) F := by
  unfold wmean
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change θ V * F V * Φ V * spatW SU2Group w V = F V * (Φ V * θ V) * spatW SU2Group w V
  ring

end

end Aperanton.ClosingTermsUnderTheMeanByAPotential4D
