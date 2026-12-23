/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NetArrivalOfABondThroughTheLinksOfASliceOfSU2AgainstTheWeightOfTheSlice4D

/-!
# The net arrival of a bond through the links of a slice of SU(2), by the closing terms of its walks

Namespace `Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D`.

The links of the slice carry sums `P e` of the polynomials of the spins with coefficients that
are not negative; `linkArrX P a c p s i V` is the net arrival with the whole term of `X` of the
bond through the link `i` from the site `c` (root 2204), `a` the first site of the bond and `p`
the walk behind it.

* `Good Q s`: A MEMBER WITH NO TERM OF THE STEP STRAIGHT BACK. `Q` is the constant `s ≥ 0`, or:
  `Q`, `Q − s` and `X Q' − (Q − s)` are in the cone, `s ≥ 0`, the member
  `Q'' − (X Q' − (Q − s))` of the step straight back is the negative of a member of the cone,
  and `Q'` is again such a member with some constant.
  `good_const`, `good_linear` (`a + b X`), `good_quadratic` (`a + b X + c S₂`), `good_X`,
  `good_sP_two`: the members of the sea cut at the spin one, the single character and the spin
  one.
* `closSum n P a c p i V`: THE CLOSING TERMS OF THE WALKS. The bond leaves `c` through `i`; where
  the other site of `i` is the first site `a`, the square of the character of the closed walk
  times `linkPP` of the family with `(P i)'` at `i`; plus one half of the sum over the other
  links `k` at the other site of `i` of the same for the family with `(P i)'` at `i` and the walk
  gone on along `i`; `n` steps deep.
* `linkArrX_le_closSum`: THE STATEMENT. For a family of members `Good (P e) (s e)` and every
  `n` from the sum `famDeg P` of the measures of the members on (the degree plus one of a member
  that is not zero): `linkArrX P a c p s i V ≤ closSum n P a c p i V`, at every field `V`.
* `four_linkTP_le_closSum_open`, `four_linkTP_le_closSum_closed`: four times a bond is at most
  the sum over the links `i` at its end of the closing terms (plus twice the square of the
  character of its walk times `linkPP` where it ends at its first site).

The proof is the induction on `n` with the two rules `linkArrX_le_open`, `linkArrX_le_closed` of
root 2204 at the member `0` of the step straight back: every step replaces one member by its
derivative, which lowers `famDeg` by one where the derivative is not zero; where the derivative
of the member at `i` is zero the net arrival is not positive.

THE FIELD IT WORKS TOWARDS: the hypothesis (hA) of `su2_first_rung_from_tenth_of_spin_one_sea`
(root 2225): the sea `1 + c₁ X + c₂ S₂` of that statement is a family of members `Good`, so the
net arrivals of the start of root 2202 are at most the closing terms of the walks of the first
strand, with no term left of the walk.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D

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
open Aperanton.NetArrivalThroughTheLinks4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The members with no term of the step straight back -/

/-- **A member with no term of the step straight back.** `Good Q s`: `Q` is the constant
`s ≥ 0`, or `Q`, `Q − s` and `X Q' − (Q − s)` are in the cone, `s ≥ 0`, the member
`Q'' − (X Q' − (Q − s))` of the step straight back is the negative of a member of the cone, and
the derivative of `Q` is again such a member with some constant. -/
inductive Good : ℝ[X] → ℝ → Prop
  | const (k : ℝ) : 0 ≤ k → Good (C k) k
  | step (Q : ℝ[X]) (s s' : ℝ) : SNN Q → 0 ≤ s → SNN (Q - C s) →
      SNN (X * derivative Q - (Q - C s)) →
      SNN (0 - (derivative (derivative Q) - (X * derivative Q - (Q - C s)))) →
      Good (derivative Q) s' → Good Q s

theorem Good.snn {Q : ℝ[X]} {s : ℝ} (h : Good Q s) : SNN Q := by
  cases h with
  | const k hk => exact SNN.const_mem hk
  | step Q s s' hQ _ _ _ _ _ => exact hQ

theorem Good.nonneg {Q : ℝ[X]} {s : ℝ} (h : Good Q s) : 0 ≤ s := by
  cases h with
  | const k hk => exact hk
  | step Q s s' _ hs _ _ _ _ => exact hs

theorem Good.sub_snn {Q : ℝ[X]} {s : ℝ} (h : Good Q s) : SNN (Q - C s) := by
  cases h with
  | const k hk =>
    rw [sub_self]
    exact SNN.zero
  | step Q s s' _ _ hq _ _ _ => exact hq

theorem Good.x_snn {Q : ℝ[X]} {s : ℝ} (h : Good Q s) :
    SNN (X * derivative Q - (Q - C s)) := by
  cases h with
  | const k hk =>
    rw [derivative_C, mul_zero, sub_self, sub_zero]
    exact SNN.zero
  | step Q s s' _ _ _ hx _ _ => exact hx

/-- A member whose derivative is not zero: the member of the step straight back and the member
that follows. -/
theorem Good.step_data {Q : ℝ[X]} {s : ℝ} (h : Good Q s) (hd : derivative Q ≠ 0) :
    ∃ s' : ℝ, SNN (0 - (derivative (derivative Q) - (X * derivative Q - (Q - C s)))) ∧
      Good (derivative Q) s' := by
  cases h with
  | const k hk => exact absurd derivative_C hd
  | step Q s s' _ _ _ _ hB h' => exact ⟨s', hB, h'⟩

/-- A constant that is not negative. -/
theorem good_const {k : ℝ} (hk : 0 ≤ k) : Good (C k) k := Good.const k hk

/-- **A member `a + b X`** with coefficients that are not negative. -/
theorem good_linear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Good (C a + C b * X) a := by
  have hd : derivative (C a + C b * X : ℝ[X]) = C b := by
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X]
    ring
  have e1 : (C a + C b * X : ℝ[X]) - C a = C b * X := by ring
  have e2 : X * derivative (C a + C b * X : ℝ[X]) - (C a + C b * X - C a) = 0 := by
    rw [hd]
    ring
  have e3 : (0 : ℝ[X]) - (derivative (derivative (C a + C b * X : ℝ[X])) -
      (X * derivative (C a + C b * X : ℝ[X]) - (C a + C b * X - C a))) = 0 := by
    rw [e2, hd, derivative_C]
    ring
  refine Good.step _ a b ((SNN.const_mem ha).add' (SNN.X_mem.smul hb)) ha ?_ ?_ ?_ ?_
  · rw [e1]
    exact SNN.X_mem.smul hb
  · rw [e2]
    exact SNN.zero
  · rw [e3]
    exact SNN.zero
  · rw [hd]
    exact Good.const b hb

/-- The polynomial of the spin one. -/
theorem sP_two_eq : sP 2 = X * X - 1 := by
  have h : sP 2 = X * sP 1 - sP 0 := sP_add_two 0
  rw [h, sP_one, sP_zero]

/-- **A member `a + b X + c S₂`** with coefficients that are not negative. -/
theorem good_quadratic {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Good (C a + C b * X + C c * sP 2) a := by
  have hd : derivative (C a + C b * X + C c * sP 2 : ℝ[X]) = C b + C (c + c) * X := by
    rw [sP_two_eq, C_add]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_one]
    ring
  have hdd : derivative (derivative (C a + C b * X + C c * sP 2 : ℝ[X])) = C (c + c) := by
    rw [hd]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X]
    ring
  have e1 : (C a + C b * X + C c * sP 2 : ℝ[X]) - C a = C b * X + C c * sP 2 := by ring
  have e2 : X * derivative (C a + C b * X + C c * sP 2 : ℝ[X]) -
      (C a + C b * X + C c * sP 2 - C a) = C (c + c) + C c * sP 2 := by
    rw [hd, sP_two_eq, C_add]
    ring
  have e3 : (0 : ℝ[X]) - (derivative (derivative (C a + C b * X + C c * sP 2 : ℝ[X])) -
      (X * derivative (C a + C b * X + C c * sP 2 : ℝ[X]) -
        (C a + C b * X + C c * sP 2 - C a))) = C c * sP 2 := by
    rw [e2, hdd]
    ring
  refine Good.step _ a b
    (((SNN.const_mem ha).add' (SNN.X_mem.smul hb)).add' (SNN.single hc 2)) ha ?_ ?_ ?_ ?_
  · rw [e1]
    exact (SNN.X_mem.smul hb).add' (SNN.single hc 2)
  · rw [e2]
    exact (SNN.const_mem (add_nonneg hc hc)).add' (SNN.single hc 2)
  · rw [e3]
    exact SNN.single hc 2
  · rw [hd]
    exact good_linear hb (add_nonneg hc hc)

/-- The single character. -/
theorem good_X : Good (X : ℝ[X]) 0 := by
  have h := good_linear (a := 0) (b := 1) le_rfl zero_le_one
  have e : (C 0 + C 1 * X : ℝ[X]) = X := by
    rw [C_0, C_1, zero_add, one_mul]
  rwa [e] at h

/-- The spin one. -/
theorem good_sP_two : Good (sP 2) 0 := by
  have h := good_quadratic (a := 0) (b := 0) (c := 1) le_rfl le_rfl zero_le_one
  have e : (C 0 + C 0 * X + C 1 * sP 2 : ℝ[X]) = sP 2 := by
    rw [C_0, C_1, zero_mul, zero_add, zero_add, one_mul]
  rwa [e] at h

/-! ## Section 2. The measure of a family and the closing terms of the walks -/

/-- The measure of a member in the induction: zero for the zero polynomial, the degree plus one
otherwise. -/
def degP (Q : ℝ[X]) : ℕ := by
  classical
  exact if Q = 0 then 0 else Q.natDegree + 1

theorem degP_of_ne {Q : ℝ[X]} (h : Q ≠ 0) : degP Q = Q.natDegree + 1 := by
  unfold degP
  simp [h]

/-- The derivative of a member lowers the measure where it is not zero. -/
theorem degP_derivative_lt {Q : ℝ[X]} (h : derivative Q ≠ 0) :
    degP (derivative Q) < degP Q := by
  have hQ : Q ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact h rfl
  have hn : Q.natDegree ≠ 0 := by
    intro h0
    have e := eq_C_of_natDegree_eq_zero h0
    rw [e, derivative_C] at h
    exact h rfl
  rw [degP_of_ne h, degP_of_ne hQ]
  have h1 := natDegree_derivative_lt hn
  omega

/-- The sum of the measures of the members of the links. -/
def famDeg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X]) : ℕ :=
  ∑ e, degP (P e)

/-- The measure of the family with the derivative at one link. -/
theorem famDeg_update_derivative_lt {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (P : Link3D M → ℝ[X]) {i : Link3D M} (hd : derivative (P i) ≠ 0) :
    famDeg (Function.update P i (derivative (P i))) < famDeg P := by
  have h1 := degP_derivative_lt hd
  have e1 : famDeg (Function.update P i (derivative (P i))) =
      degP (derivative (P i)) + ∑ e ∈ Finset.univ.erase i, degP (P e) := by
    unfold famDeg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun e he ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have e2 : famDeg P = degP (P i) + ∑ e ∈ Finset.univ.erase i, degP (P e) := by
    unfold famDeg
    exact (Finset.add_sum_erase Finset.univ (fun e ↦ degP (P e)) (Finset.mem_univ i)).symm
  omega

/-- A family in the cone with one member changed to a member of the cone. -/
theorem snn_upd {M : Fin 3 → ℕ} {P : Link3D M → ℝ[X]} (hP : ∀ e, SNN (P e)) (i : Link3D M)
    {Q : ℝ[X]} (hQ : SNN Q) : ∀ e, SNN (Function.update P i Q e) := by
  intro e
  by_cases h : e = i
  · rw [h, Function.update_self]
    exact hQ
  · rw [Function.update_of_ne h]
    exact hP e

/-- A bond in a family with the zero polynomial at a link. -/
theorem linkTP_update_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (i : Link3D M) (a c : Site3D M) (p : List (Step M)) (V : Link3D M → SU2Group) :
    linkTP (Function.update P i 0) a c p V = 0 := by
  unfold linkTP TP
  have e : (fun τ : Site3D M → SU2Group ↦ bondF τ a c (walkVal p V) *
      polyF (Function.update P i 0) (fun e : Link3D M ↦ e.1) far V Finset.univ τ) =
      fun _ ↦ (0 : ℝ) := by
    funext τ
    have h0 : polyF (Function.update P i 0) (fun e : Link3D M ↦ e.1) far V Finset.univ τ =
        0 := by
      unfold polyF
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Function.update_self, eval_zero]
    rw [h0, mul_zero]
  rw [e, integral_zero]

/-- **The closing terms of the walks** of a bond that leaves the site `c` through the link `i`,
with the first site `a` and the walk `p` behind it: where the other site of `i` is `a`, the
square of the character of the closed walk times the integral of the family with `(P i)'` at
`i`; plus one half of the sum over the other links `k` at the other site of `i` of the closing
terms of the family with `(P i)'` at `i` and the walk gone on along `i`. -/
def closSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] :
    ℕ → (Link3D M → ℝ[X]) → Site3D M → Site3D M → List (Step M) → Link3D M →
      (Link3D M → SU2Group) → ℝ
  | 0, _, _, _, _, _, _ => 0
  | n + 1, P, a, c, p, i, V =>
    (if oth c i = a then
        χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
          linkPP (Function.update P i (derivative (P i))) V
      else 0) +
      1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        closSum n (Function.update P i (derivative (P i))) a (oth c i)
          (p ++ [(i, stB c i)]) k V

theorem closSum_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (V : Link3D M → SU2Group) :
    ∀ (n : ℕ) (P : Link3D M → ℝ[X]), (∀ e, SNN (P e)) → ∀ (a c : Site3D M)
      (p : List (Step M)) (i : Link3D M), 0 ≤ closSum n P a c p i V := by
  intro n
  induction n with
  | zero =>
    intro P _ a c p i
    rw [closSum]
  | succ m ih =>
    intro P hP a c p i
    have hP' : ∀ e, SNN (Function.update P i (derivative (P i)) e) :=
      snn_upd hP i (hP i).deriv_mem
    have h2 : 0 ≤ ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        closSum m (Function.update P i (derivative (P i))) a (oth c i)
          (p ++ [(i, stB c i)]) k V :=
      Finset.sum_nonneg fun k _ ↦ ih _ hP' a (oth c i) _ k
    have h3 : 0 ≤ χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
        linkPP (Function.update P i (derivative (P i))) V :=
      mul_nonneg (sq_nonneg _) (linkPP_nonneg _ hP' V)
    rw [closSum]
    by_cases hua : oth c i = a
    · rw [ite_eq_left hua]
      linarith
    · rw [ite_eq_right hua]
      linarith

/-! ## Section 3. The net arrival by the closing terms -/

/-- A member whose derivative is zero: the net arrival through its link is not positive. -/
theorem linkArrX_le_zero_of_derivative_eq_zero {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (P : Link3D M → ℝ[X]) (s : Link3D M → ℝ) (hP : ∀ e, Good (P e) (s e)) (a c : Site3D M)
    (p : List (Step M)) {i : Link3D M} (hd : derivative (P i) = 0)
    (V : Link3D M → SU2Group) : linkArrX P a c p s i V ≤ 0 := by
  have hx := (hP i).x_snn
  have h2 := linkTP_nonneg _ (snn_upd (fun e ↦ (hP e).snn) i hx) a c p V
  unfold linkArrX
  rw [hd] at h2 ⊢
  rw [linkTP_update_zero]
  linarith

/-- **The net arrival of a bond is at most the closing terms of its walks.** For a family of
members with no term of the step straight back and `n` from the measure of the family on. -/
theorem linkArrX_le_closSum {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (V : Link3D M → SU2Group) :
    ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (s : Link3D M → ℝ), (∀ e, Good (P e) (s e)) →
      famDeg P ≤ n → ∀ (a c : Site3D M) (p : List (Step M)) (i : Link3D M),
        i ∈ atS Finset.univ c → linkArrX P a c p s i V ≤ closSum n P a c p i V := by
  intro n
  induction n with
  | zero =>
    intro P s hP hn a c p i _
    have hsnn : ∀ e, SNN (P e) := fun e ↦ (hP e).snn
    by_cases hd : derivative (P i) = 0
    · exact le_trans (linkArrX_le_zero_of_derivative_eq_zero P s hP a c p hd V)
        (closSum_nonneg V 0 P hsnn a c p i)
    · exfalso
      have h1 := famDeg_update_derivative_lt P hd
      omega
  | succ m ih =>
    intro P s hP hn a c p i hi
    have hsnn : ∀ e, SNN (P e) := fun e ↦ (hP e).snn
    by_cases hd : derivative (P i) = 0
    · exact le_trans (linkArrX_le_zero_of_derivative_eq_zero P s hP a c p hd V)
        (closSum_nonneg V (m + 1) P hsnn a c p i)
    · obtain ⟨s1, hB, hG1⟩ := (hP i).step_data hd
      have hP' : ∀ e, Good (Function.update P i (derivative (P i)) e)
          (Function.update s i s1 e) := by
        intro e
        by_cases h : e = i
        · rw [h, Function.update_self, Function.update_self]
          exact hG1
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          exact hP e
      have hdeg : famDeg (Function.update P i (derivative (P i))) ≤ m := by
        have h1 := famDeg_update_derivative_lt P hd
        omega
      have hx' := (hP' i).x_snn
      rw [Function.update_self] at hx'
      by_cases hua : oth c i = a
      · have h := linkArrX_le_closed hloop P hsnn p hi hua s (Function.update s i s1)
          (fun k _ ↦ (hP' k).sub_snn) hx' 0 hB V
        rw [linkTP_update_zero, add_zero] at h
        have hsum : ∑ k ∈ (atS Finset.univ a).erase i,
            linkArrX (Function.update P i (derivative (P i))) a a (p ++ [(i, stB c i)])
              (Function.update s i s1) k V ≤
            ∑ k ∈ (atS Finset.univ a).erase i,
              closSum m (Function.update P i (derivative (P i))) a a
                (p ++ [(i, stB c i)]) k V :=
          Finset.sum_le_sum fun k hk ↦
            ih _ _ hP' hdeg a a _ k (Finset.mem_of_mem_erase hk)
        rw [closSum, ite_eq_left hua, hua]
        linarith
      · have h := linkArrX_le_open hloop P hsnn p hi hua s (Function.update s i s1)
          (fun k ↦ (hP' k).nonneg) (fun k _ ↦ (hP' k).sub_snn) hx' 0 hB V
        rw [linkTP_update_zero, add_zero] at h
        have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
            linkArrX (Function.update P i (derivative (P i))) a (oth c i)
              (p ++ [(i, stB c i)]) (Function.update s i s1) k V ≤
            ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update P i (derivative (P i))) a (oth c i)
                (p ++ [(i, stB c i)]) k V :=
          Finset.sum_le_sum fun k hk ↦
            ih _ _ hP' hdeg a (oth c i) _ k (Finset.mem_of_mem_erase hk)
        rw [closSum, ite_eq_right hua, zero_add]
        linarith

/-- **A bond at a site that is not its first site**: four times it is at most the sum over the
links at its end of the closing terms of the walks. -/
theorem four_linkTP_le_closSum_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (V : Link3D M → SU2Group) (n : ℕ)
    (P : Link3D M → ℝ[X]) (s : Link3D M → ℝ) (hP : ∀ e, Good (P e) (s e))
    (hn : famDeg P ≤ n) {a c : Site3D M} (hca : c ≠ a) (p : List (Step M)) :
    4 * linkTP P a c p V ≤ ∑ i ∈ atS Finset.univ c, closSum n P a c p i V := by
  have h := linkTP_open_le_arrX hloop P (fun e ↦ (hP e).snn) hca p s
    (fun i ↦ (hP i).nonneg) (fun i _ ↦ (hP i).sub_snn) V
  exact le_trans h (Finset.sum_le_sum fun i hi ↦
    linkArrX_le_closSum hloop V n P s hP hn a c p i hi)

/-- **A bond at its first site**: four times it is at most twice the square of the character of
its walk times the integral of the family, plus the sum over the links at the site of the
closing terms of the walks. -/
theorem four_linkTP_le_closSum_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (V : Link3D M → SU2Group) (n : ℕ)
    (P : Link3D M → ℝ[X]) (s : Link3D M → ℝ) (hP : ∀ e, Good (P e) (s e))
    (hn : famDeg P ≤ n) (a : Site3D M) (p : List (Step M)) :
    4 * linkTP P a a p V ≤
      2 * (χ (walkVal p V) ^ 2 * linkPP P V) +
        ∑ i ∈ atS Finset.univ a, closSum n P a a p i V := by
  have h := linkTP_closed_le_arrX hloop P (fun e ↦ (hP e).snn) a p s
    (fun i _ ↦ (hP i).sub_snn) V
  have h2 : ∑ i ∈ atS Finset.univ a, linkArrX P a a p s i V ≤
      ∑ i ∈ atS Finset.univ a, closSum n P a a p i V :=
    Finset.sum_le_sum fun i hi ↦ linkArrX_le_closSum hloop V n P s hP hn a a p i hi
  linarith

end

end Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
