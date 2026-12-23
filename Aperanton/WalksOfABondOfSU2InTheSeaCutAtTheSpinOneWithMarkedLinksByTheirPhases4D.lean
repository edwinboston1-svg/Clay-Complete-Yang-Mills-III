/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClosingTermsOfTheWalksWithMarkedLinksByTheSeriesOfThePlainWalks4D
import Aperanton.ClosingTermsOfTheWalksOfSU2ByOneSplitMemberAndTheMultipliersOfTheFamily4D

/-!
# The walks of a bond of SU(2) in the sea cut at the spin one, with marked links, by their phases

Namespace `Aperanton.WalksInTheSeaWithMarkedLinks4D`.

The closing terms `closSum` of the walks of a bond (root 2254) are bounded, under the mean
against the weight of the slice, by the value of a phase of root 2313, for a family of this
shape along the walk:

* at a special link `sp t` the member is `X` while the flag `σ t` is on, and `1` once the walk
  has passed it (a passage is the step `X ↦ X' = 1`);
* at a dead link (a set `Dd`) the member is `1`;
* at every other link (the sea) the member `Q` satisfies `b ^ c · h2P − Q` in the cone, `c` the
  number of the passages of the link by the walk, `h2P = 1 + c₁ X + c₂ S₂` the weight cut at
  the spin one;
* every member is a member with no term of the step straight back (`Good` of root 2254).

A step along a link of the sea keeps the shape and multiplies the multiplier
`seaMul = ∏ b ^ (passages)` by `b`; a step along a special link whose flag is on turns the flag
off; a step along a dead link, or along a special link whose flag is off, leaves the zero
polynomial at the link, and every closing term after it is zero.

* `seaMul`, `seaMul_nonneg`, `seaMul_append_of_mem`, `seaMul_append_of_notMem`: the multiplier.
* `Shape`, `Shape.snn`, `shape_sea`, `shape_exit`: the shape and its two steps.
* `Killed`, `killed_step`, `killed_of_dead_step`, `linkPP_eq_zero_of_killed`: a family with the
  zero polynomial at a link that is not of the sea.
* `flagsOf`, `seaPot`, `flagsOf_of_shape`, `not_killed_of_shape`, `seaPot_of_shape`,
  `seaPot_of_killed`, `potSum_killed`, `potSum_dead`: the potential of numbers of the sea: zero
  on the killed families, the multiplier times the closing number `Kc` of the phase read from
  the family otherwise.
* `wmean_closSum_le_flagVal`: THE STATEMENT. If, in every phase, the mean of the closing term
  of a walk is at most the multiplier times `Kc σ`, and the numbers `E` dominate the steps along
  the special links as in `potSum_le_flags`, then for a family of the shape
  `wmean w Φ (closSum n P a c p i) ≤ seaMul · flagVal σ n (i, ·)`.
* `seaFam`, `snn_seaFam`, `famMean_le_seaMul_mul`, `wmean_linkPP_le_ceil_of_shape`: THE CLOSING
  NUMBER BY A CEILING. The mean of a family of the shape is at most the multiplier times the
  mean of the family of the sea in the phase (`X` at the special links whose flag is on, `1` at
  the other links that are not of the sea, `h2P` at the sea); with a factor that has the ceiling
  `m ≤ cei` on a set of links at which the family is constant, the mean of the factor times
  `linkPP` is at most `cei` times that.

No constant enters. THE CONTROLS: with no special link and no dead link the shape is the
domination of the sea alone and `wmean_closSum_le_flagVal` is the bound of the closing terms of
a bond through the sea by the series of the walks that end at `a`; a family with `1` at a
special link whose flag is on is not of the shape (`flagsOf_of_shape` reads the flag from the
member).

THE FIELD IT WORKS TOWARDS: the hypothesis `hS` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278): the three families of the
first strand (the member at `i` split at the start, the member of the first step split in the
term with `X` at `i`) and the families of the second strand are of this shape.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.WalksInTheSeaWithMarkedLinks4D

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
open Aperanton.SpinOneByTheBondsFromItsTwoEnds4D (PP_update_zero)
open Aperanton.FirstRungFromTheSpinOneSea4D (h2P snn_h2P)
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D (good_derivative)
open Aperanton.MeanAgainstACeilingWithSplitMembers4D
open Aperanton.ClosingTermsByOneSplitMember4D (famMean_le_prod_mul dom_derivative)
open Aperanton.ClosingTermsUnderTheMeanByAPotential4D (potSum wmean_closSum_le_potSum)
open Aperanton.ClosingTermsWithMarkedLinks4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-! ## Section 1. The multiplier of the sea along a path -/

/-- **The multiplier of the sea along a path**: `b` for every passage of a link off `N`. -/
def seaMul (b : ℝ) (N : Finset (Link3D M)) (q : List (Step M)) : ℝ :=
  ∏ e : Link3D M, if e ∈ N then 1 else b ^ (q.map Prod.fst).count e

theorem seaMul_nonneg {b : ℝ} (hb : 0 ≤ b) (N : Finset (Link3D M)) (q : List (Step M)) :
    0 ≤ seaMul b N q := by
  unfold seaMul
  refine Finset.prod_nonneg fun e _ ↦ ?_
  by_cases he : e ∈ N
  · rw [ite_eq_left he]
    exact zero_le_one
  · rw [ite_eq_right he]
    exact pow_nonneg hb _

omit [∀ a, NeZero (M a)] in
/-- The passages of a link by a path with one more step. -/
theorem count_append_step (q : List (Step M)) (i e : Link3D M) (d : Bool) :
    ((q ++ [(i, d)]).map Prod.fst).count e =
      (q.map Prod.fst).count e + if e = i then 1 else 0 := by
  rw [List.map_append, List.count_append]
  congr 1
  by_cases h : e = i
  · rw [ite_eq_left h, h]
    simp
  · rw [ite_eq_right h]
    have h' : i ≠ e := fun h'' ↦ h h''.symm
    simp [h']

theorem seaMul_append_of_mem {b : ℝ} {N : Finset (Link3D M)} (q : List (Step M))
    {i : Link3D M} (hi : i ∈ N) (d : Bool) : seaMul b N (q ++ [(i, d)]) = seaMul b N q := by
  unfold seaMul
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ N
  · rw [ite_eq_left he, ite_eq_left he]
  · have hne : e ≠ i := by
      intro h
      rw [h] at he
      exact he hi
    rw [ite_eq_right he, ite_eq_right he, count_append_step, ite_eq_right hne, add_zero]

theorem seaMul_append_of_notMem {b : ℝ} {N : Finset (Link3D M)} (q : List (Step M))
    {i : Link3D M} (hi : i ∉ N) (d : Bool) :
    seaMul b N (q ++ [(i, d)]) = b * seaMul b N q := by
  unfold seaMul
  have h1 : ∀ e : Link3D M,
      (if e ∈ N then (1 : ℝ) else b ^ ((q ++ [(i, d)]).map Prod.fst).count e) =
        (if e = i then b else 1) * (if e ∈ N then 1 else b ^ (q.map Prod.fst).count e) := by
    intro e
    by_cases he : e ∈ N
    · have hne : e ≠ i := by
        intro h
        rw [h] at he
        exact hi he
      rw [ite_eq_left he, ite_eq_left he, ite_eq_right hne, one_mul]
    · rw [ite_eq_right he, ite_eq_right he, count_append_step]
      by_cases hei : e = i
      · rw [ite_eq_left hei, ite_eq_left hei, pow_succ']
      · rw [ite_eq_right hei, ite_eq_right hei, add_zero, one_mul]
  rw [Finset.prod_congr rfl fun e _ ↦ h1 e, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ i fun _ ↦ b, ite_eq_left (Finset.mem_univ i)]

/-! ## Section 2. The shape of a family along a walk -/

section Shapes

variable {ι : Type*} [Fintype ι]

/-- **The shape of a family along a walk**: `X` at the special links whose flag is on, `1` at
those whose flag is off and at the dead links, a member under `b ^ (passages) · h2P` at the
links of the sea, and every member with no term of the step straight back. -/
def Shape (β b : ℝ) (sp : ι → Link3D M) (Dd : Finset (Link3D M)) (σ : ι → Bool)
    (P : Link3D M → ℝ[X]) (q : List (Step M)) : Prop :=
  (∀ t, σ t = true → P (sp t) = X) ∧ (∀ t, σ t = false → P (sp t) = 1) ∧
    (∀ e ∈ Dd, P e = 1) ∧
    (∀ e, e ∉ nonSea sp Dd → SNN (C (b ^ (q.map Prod.fst).count e) * h2P β - P e)) ∧
    ∀ e, ∃ s : ℝ, Good (P e) s

omit [∀ a, NeZero (M a)] in
theorem Shape.snn {β b : ℝ} {sp : ι → Link3D M} {Dd : Finset (Link3D M)} {σ : ι → Bool}
    {P : Link3D M → ℝ[X]} {q : List (Step M)} (h : Shape β b sp Dd σ P q) (e : Link3D M) :
    SNN (P e) := by
  obtain ⟨s, hs⟩ := h.2.2.2.2 e
  exact hs.snn

omit [∀ a, NeZero (M a)] in
/-- **A step along a link of the sea keeps the shape.** -/
theorem shape_sea {β b : ℝ} (hb : 0 ≤ b) (hbH : SNN (C b * h2P β - derivative (h2P β)))
    {sp : ι → Link3D M} {Dd : Finset (Link3D M)} {σ : ι → Bool} {P : Link3D M → ℝ[X]}
    {q : List (Step M)} (h : Shape β b sp Dd σ P q) {i : Link3D M} (hi : i ∉ nonSea sp Dd)
    (d : Bool) :
    Shape β b sp Dd σ (Function.update P i (derivative (P i))) (q ++ [(i, d)]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hne : ∀ t, sp t ≠ i := by
    intro t ht
    rw [← ht] at hi
    exact hi (sp_mem_nonSea sp Dd t)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, fun e ↦ ?_⟩
  · rw [Function.update_of_ne (hne t)]
    exact h1 t ht
  · rw [Function.update_of_ne (hne t)]
    exact h2 t ht
  · have hei : e ≠ i := by
      intro h
      rw [h] at he
      exact hi (Finset.mem_union.mpr (Or.inr he))
    rw [Function.update_of_ne hei]
    exact h3 e he
  · rw [count_append_step]
    by_cases hei : e = i
    · rw [hei, Function.update_self, ite_eq_left rfl, pow_succ']
      exact dom_derivative (pow_nonneg hb _) hbH (h4 i hi)
    · rw [Function.update_of_ne hei, ite_eq_right hei, add_zero]
      exact h4 e he
  · by_cases hei : e = i
    · rw [hei, Function.update_self]
      obtain ⟨s, hs⟩ := h5 i
      exact good_derivative hs
    · rw [Function.update_of_ne hei]
      exact h5 e

omit [∀ a, NeZero (M a)] in
/-- **A step along a special link whose flag is on turns the flag off.** -/
theorem shape_exit [DecidableEq ι] {β b : ℝ} {sp : ι → Link3D M} (hsp : Function.Injective sp)
    {Dd : Finset (Link3D M)} (hdisj : ∀ t, sp t ∉ Dd) {σ : ι → Bool} {P : Link3D M → ℝ[X]}
    {q : List (Step M)} (h : Shape β b sp Dd σ P q) {t : ι} (ht : σ t = true) (d : Bool) :
    Shape β b sp Dd (Function.update σ t false)
      (Function.update P (sp t) (derivative (P (sp t)))) (q ++ [(sp t, d)]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hX : derivative (P (sp t)) = 1 := by
    rw [h1 t ht, derivative_X]
  refine ⟨fun t' ht' ↦ ?_, fun t' ht' ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, fun e ↦ ?_⟩
  · have hne : t' ≠ t := by
      intro h
      rw [h, Function.update_self] at ht'
      exact Bool.false_ne_true ht'
    rw [Function.update_of_ne hne] at ht'
    rw [Function.update_of_ne fun h ↦ hne (hsp h)]
    exact h1 t' ht'
  · by_cases hne : t' = t
    · rw [hne, Function.update_self, hX]
    · rw [Function.update_of_ne hne] at ht'
      rw [Function.update_of_ne fun h ↦ hne (hsp h)]
      exact h2 t' ht'
  · have hne : e ≠ sp t := by
      intro h
      rw [h] at he
      exact hdisj t he
    rw [Function.update_of_ne hne]
    exact h3 e he
  · have hne : e ≠ sp t := by
      intro h
      rw [h] at he
      exact he (sp_mem_nonSea sp Dd t)
    rw [Function.update_of_ne hne, count_append_step, ite_eq_right hne, add_zero]
    exact h4 e he
  · by_cases hne : e = sp t
    · rw [hne, Function.update_self, hX]
      have h1' : Good (C (1 : ℝ)) 1 := good_const zero_le_one
      rw [C_1] at h1'
      exact ⟨1, h1'⟩
    · rw [Function.update_of_ne hne]
      exact h5 e

/-- A family with the zero polynomial at a link of `N`. -/
def Killed (N : Finset (Link3D M)) (P : Link3D M → ℝ[X]) : Prop := ∃ e ∈ N, P e = 0

omit [∀ a, NeZero (M a)] in
theorem killed_step {N : Finset (Link3D M)} {P : Link3D M → ℝ[X]} (h : Killed N P)
    (i : Link3D M) : Killed N (Function.update P i (derivative (P i))) := by
  obtain ⟨e, he, h0⟩ := h
  refine ⟨e, he, ?_⟩
  by_cases hei : e = i
  · rw [← hei, Function.update_self, h0, derivative_zero]
  · rw [Function.update_of_ne hei]
    exact h0

omit [∀ a, NeZero (M a)] in
/-- **A step along a dead link, or along a special link whose flag is off, leaves the zero
polynomial.** -/
theorem killed_of_dead_step {β b : ℝ} {sp : ι → Link3D M} {Dd : Finset (Link3D M)}
    {σ : ι → Bool} {P : Link3D M → ℝ[X]} {q : List (Step M)} (h : Shape β b sp Dd σ P q)
    {i : Link3D M} (hi : i ∈ nonSea sp Dd) (hal : ¬∃ t, i = sp t ∧ σ t = true) :
    Killed (nonSea sp Dd) (Function.update P i (derivative (P i))) := by
  obtain ⟨_, h2, h3, _, _⟩ := h
  have hP1 : P i = 1 := by
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
      cases hσ : σ t with
      | false => exact h2 t hσ
      | true => exact absurd ⟨t, rfl, hσ⟩ hal
    · exact h3 i h
  refine ⟨i, hi, ?_⟩
  rw [Function.update_self, hP1, derivative_one]

omit [Fintype ι] in
theorem linkPP_eq_zero_of_killed {N : Finset (Link3D M)} {P : Link3D M → ℝ[X]}
    (h : Killed N P) (V : Link3D M → SU2Group) : linkPP P V = 0 := by
  obtain ⟨e, _, h0⟩ := h
  have e1 := Function.update_eq_self e P
  rw [h0] at e1
  have h2 := PP_update_zero P (fun e : Link3D M ↦ e.1) far V (Finset.mem_univ e)
  rw [e1] at h2
  unfold linkPP
  exact h2

/-! ## Section 3. The potential of numbers of the sea -/

open Classical in
/-- The flags read from a family: on where the member at the special link is `X`. -/
def flagsOf (sp : ι → Link3D M) (P : Link3D M → ℝ[X]) (t : ι) : Bool := decide (P (sp t) = X)

open Classical in
/-- **The potential of numbers of the sea**: zero on a killed family; the multiplier of the path
(after a fixed path `pre`) times the closing number of the phase read from the family
otherwise. -/
def seaPot (b : ℝ) (sp : ι → Link3D M) (Dd : Finset (Link3D M)) (pre : List (Step M))
    (Kc : (ι → Bool) → ℝ) (P : Link3D M → ℝ[X]) (p : List (Step M)) : ℝ :=
  if Killed (nonSea sp Dd) P then 0
  else seaMul b (nonSea sp Dd) (pre ++ p) * Kc (flagsOf sp P)

theorem one_ne_X : (1 : ℝ[X]) ≠ X := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  simp at h'

omit [∀ a, NeZero (M a)] in
theorem flagsOf_of_shape {β b : ℝ} {sp : ι → Link3D M} {Dd : Finset (Link3D M)}
    {σ : ι → Bool} {P : Link3D M → ℝ[X]} {q : List (Step M)} (h : Shape β b sp Dd σ P q) :
    flagsOf sp P = σ := by
  funext t
  unfold flagsOf
  cases hσ : σ t with
  | true =>
    rw [h.1 t hσ]
    exact decide_eq_true rfl
  | false =>
    rw [h.2.1 t hσ]
    exact decide_eq_false one_ne_X

omit [∀ a, NeZero (M a)] in
theorem not_killed_of_shape {β b : ℝ} {sp : ι → Link3D M} {Dd : Finset (Link3D M)}
    {σ : ι → Bool} {P : Link3D M → ℝ[X]} {q : List (Step M)} (h : Shape β b sp Dd σ P q) :
    ¬Killed (nonSea sp Dd) P := by
  rintro ⟨e, he, h0⟩
  obtain ⟨h1, h2, h3, _, _⟩ := h
  rcases Finset.mem_union.mp he with h' | h'
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h'
    cases hσ : σ t with
    | true =>
      rw [h1 t hσ] at h0
      exact X_ne_zero h0
    | false =>
      rw [h2 t hσ] at h0
      exact one_ne_zero h0
  · rw [h3 e h'] at h0
    exact one_ne_zero h0

theorem seaPot_of_shape {β b : ℝ} {sp : ι → Link3D M} {Dd : Finset (Link3D M)}
    {σ : ι → Bool} {P : Link3D M → ℝ[X]} (pre p : List (Step M)) (Kc : (ι → Bool) → ℝ)
    (h : Shape β b sp Dd σ P (pre ++ p)) :
    seaPot b sp Dd pre Kc P p = seaMul b (nonSea sp Dd) (pre ++ p) * Kc σ := by
  unfold seaPot
  rw [ite_eq_right (not_killed_of_shape h), flagsOf_of_shape h]

theorem seaPot_of_killed (b : ℝ) {sp : ι → Link3D M} {Dd : Finset (Link3D M)}
    (pre p : List (Step M)) (Kc : (ι → Bool) → ℝ) {P : Link3D M → ℝ[X]}
    (h : Killed (nonSea sp Dd) P) : seaPot b sp Dd pre Kc P p = 0 := by
  unfold seaPot
  exact ite_eq_left h

/-- After a killed family every potential is zero. -/
theorem potSum_killed (a : Site3D M) (b : ℝ) (sp : ι → Link3D M) (Dd : Finset (Link3D M))
    (pre : List (Step M)) (Kc : (ι → Bool) → ℝ) :
    ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M)) (i : Link3D M),
      Killed (nonSea sp Dd) P → potSum n (seaPot b sp Dd pre Kc) P a c p i ≤ 0 := by
  intro n
  induction n with
  | zero =>
    intro P c p i _
    exact le_of_eq (by rw [potSum])
  | succ m ih =>
    intro P c p i hk
    have hk' := killed_step hk i
    have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          potSum m (seaPot b sp Dd pre Kc) (Function.update P i (derivative (P i))) a
            (oth c i) (p ++ [(i, stB c i)]) k ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ ih _ _ _ k hk'
    rw [potSum, seaPot_of_killed b pre _ Kc hk', ite_self]
    linarith

/-- **A step along a dead link, or along a special link whose flag is off, has no potential.** -/
theorem potSum_dead (a : Site3D M) {β b : ℝ} {sp : ι → Link3D M} {Dd : Finset (Link3D M)}
    (pre : List (Step M)) (Kc : (ι → Bool) → ℝ) {σ : ι → Bool} {P : Link3D M → ℝ[X]}
    {q : List (Step M)} (h : Shape β b sp Dd σ P q) {i : Link3D M} (hi : i ∈ nonSea sp Dd)
    (hal : ¬∃ t, i = sp t ∧ σ t = true) (n : ℕ) (c : Site3D M) (p : List (Step M)) :
    potSum n (seaPot b sp Dd pre Kc) P a c p i ≤ 0 := by
  cases n with
  | zero => exact le_of_eq (by rw [potSum])
  | succ m =>
    have hk' := killed_of_dead_step h hi hal
    have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          potSum m (seaPot b sp Dd pre Kc) (Function.update P i (derivative (P i))) a
            (oth c i) (p ++ [(i, stB c i)]) k ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ potSum_killed a b sp Dd pre Kc m _ _ _ k hk'
    rw [potSum, seaPot_of_killed b pre _ Kc hk', ite_self]
    linarith

/-! ## Section 4. The closing terms of the walks by the value of a phase -/

/-- **THE STATEMENT. The closing terms of the walks of a bond through a family of the shape,
under the mean, by the value of the phase.** -/
theorem wmean_closSum_le_flagVal [DecidableEq ι] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ)
    {β b : ℝ} (hb : 0 ≤ b) (hbH : SNN (C b * h2P β - derivative (h2P β))) (a : Site3D M)
    (sp : ι → Link3D M) (hsp : Function.Injective sp) (Dd : Finset (Link3D M))
    (hdisj : ∀ t, sp t ∉ Dd) (pre : List (Step M))
    (pathInv : (ι → Bool) → List (Step M) → Prop)
    (hpsea : ∀ (σ : ι → Bool) (p : List (Step M)) (i : Link3D M) (d : Bool),
      pathInv σ p → i ∉ nonSea sp Dd → pathInv σ (p ++ [(i, d)]))
    (hpexit : ∀ (σ : ι → Bool) (p : List (Step M)) (t : ι) (d : Bool),
      pathInv σ p → σ t = true → pathInv (Function.update σ t false) (p ++ [(sp t, d)]))
    (Kc : (ι → Bool) → ℝ) (hKc : ∀ σ, 0 ≤ Kc σ)
    (hclose : ∀ (σ : ι → Bool) (P : Link3D M → ℝ[X]) (p : List (Step M)),
      Shape β b sp Dd σ P (pre ++ p) → pathInv σ p →
        wmean w Φ (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) ≤
          seaMul b (nonSea sp Dd) (pre ++ p) * Kc σ)
    (E : (ι → Bool) → Step M → ℝ) (hE0 : ∀ σ e, 0 ≤ E σ e)
    (hE : ∀ (σ : ι → Bool) (t : ι) (c : Site3D M) (n : ℕ), σ t = true →
      sp t ∈ atS Finset.univ c →
        (if oth c (sp t) = a then Kc (Function.update σ t false) else 0) +
            1 / 2 * ∑ k ∈ (atS Finset.univ (oth c (sp t))).erase (sp t),
              flagVal a b sp Dd Kc E (Function.update σ t false) n
                (k, stB (oth c (sp t)) k) ≤
          E σ (sp t, stB c (sp t))) :
    ∀ (σ : ι → Bool) (n : ℕ) (P : Link3D M → ℝ[X]) (c : Site3D M) (p : List (Step M))
      (i : Link3D M), Shape β b sp Dd σ P (pre ++ p) → pathInv σ p →
        i ∈ atS Finset.univ c →
        wmean w Φ (fun V ↦ closSum n P a c p i V) ≤
          seaMul b (nonSea sp Dd) (pre ++ p) * flagVal a b sp Dd Kc E σ n (i, stB c i) := by
  intro σ n P c p i hS hp hi
  have hstep : ∀ (P' : Link3D M → ℝ[X]) (c' : Site3D M) (p' : List (Step M))
      (i' : Link3D M),
      ((∃ σ', Shape β b sp Dd σ' P' (pre ++ p') ∧ pathInv σ' p') ∨
          Killed (nonSea sp Dd) P') →
      i' ∈ atS Finset.univ c' →
      ((∃ σ', Shape β b sp Dd σ' (Function.update P' i' (derivative (P' i')))
            (pre ++ (p' ++ [(i', stB c' i')])) ∧ pathInv σ' (p' ++ [(i', stB c' i')])) ∨
        Killed (nonSea sp Dd) (Function.update P' i' (derivative (P' i')))) := by
    intro P' c' p' i' hI _
    rcases hI with ⟨σ', hS', hp'⟩ | hk
    · by_cases hiN : i' ∈ nonSea sp Dd
      · by_cases hal : ∃ t, i' = sp t ∧ σ' t = true
        · obtain ⟨t, rfl, hσt⟩ := hal
          refine Or.inl ⟨Function.update σ' t false, ?_, hpexit σ' p' t _ hp' hσt⟩
          rw [← List.append_assoc]
          exact shape_exit hsp hdisj hS' hσt _
        · exact Or.inr (killed_of_dead_step hS' hiN hal)
      · refine Or.inl ⟨σ', ?_, hpsea σ' p' i' _ hp' hiN⟩
        rw [← List.append_assoc]
        exact shape_sea hb hbH hS' hiN _
    · exact Or.inr (killed_step hk i')
  have hcl : ∀ (P' : Link3D M → ℝ[X]) (p' : List (Step M)),
      ((∃ σ', Shape β b sp Dd σ' P' (pre ++ p') ∧ pathInv σ' p') ∨
          Killed (nonSea sp Dd) P') →
      wmean w Φ (fun V ↦ χ (walkVal p' V) ^ 2 * linkPP P' V) ≤
        seaPot b sp Dd pre Kc P' p' := by
    intro P' p' hI
    rcases hI with ⟨σ', hS', hp'⟩ | hk
    · rw [seaPot_of_shape pre p' Kc hS']
      exact hclose σ' P' p' hS' hp'
    · rw [seaPot_of_killed b pre p' Kc hk]
      have e : (fun V : Link3D M → SU2Group ↦ χ (walkVal p' V) ^ 2 * linkPP P' V) =
          fun _ ↦ 0 := by
        funext V
        rw [linkPP_eq_zero_of_killed hk V, mul_zero]
      rw [e]
      unfold wmean
      simp
  have h1 := wmean_closSum_le_potSum hw hΦ a (seaPot b sp Dd pre Kc)
    (fun P' _ p' ↦ (∃ σ', Shape β b sp Dd σ' P' (pre ++ p') ∧ pathInv σ' p') ∨
      Killed (nonSea sp Dd) P') hstep hcl n P c p i (Or.inl ⟨σ, hS, hp⟩) hi
  have hsea : ∀ (σ' : ι → Bool) (P' : Link3D M → ℝ[X]) (c' : Site3D M)
      (p' : List (Step M)) (i' : Link3D M),
      (Shape β b sp Dd σ' P' (pre ++ p') ∧ pathInv σ' p') → i' ∈ atS Finset.univ c' →
      i' ∉ nonSea sp Dd →
        (Shape β b sp Dd σ' (Function.update P' i' (derivative (P' i')))
              (pre ++ (p' ++ [(i', stB c' i')])) ∧ pathInv σ' (p' ++ [(i', stB c' i')])) ∧
          seaMul b (nonSea sp Dd) (pre ++ (p' ++ [(i', stB c' i')])) ≤
            b * seaMul b (nonSea sp Dd) (pre ++ p') ∧
          (oth c' i' = a →
            seaPot b sp Dd pre Kc (Function.update P' i' (derivative (P' i')))
                (p' ++ [(i', stB c' i')]) ≤
              b * seaMul b (nonSea sp Dd) (pre ++ p') * Kc σ') := by
    intro σ' P' c' p' i' hI _ hiN
    obtain ⟨hS', hp'⟩ := hI
    have hS'' : Shape β b sp Dd σ' (Function.update P' i' (derivative (P' i')))
        (pre ++ (p' ++ [(i', stB c' i')])) := by
      rw [← List.append_assoc]
      exact shape_sea hb hbH hS' hiN _
    have hmul : seaMul b (nonSea sp Dd) (pre ++ (p' ++ [(i', stB c' i')])) =
        b * seaMul b (nonSea sp Dd) (pre ++ p') := by
      rw [← List.append_assoc]
      exact seaMul_append_of_notMem _ hiN _
    refine ⟨⟨hS'', hpsea σ' p' i' _ hp' hiN⟩, hmul.le, fun _ ↦ ?_⟩
    exact le_of_eq (by rw [seaPot_of_shape pre _ Kc hS'', hmul])
  have hexit : ∀ (σ' : ι → Bool) (P' : Link3D M → ℝ[X]) (c' : Site3D M)
      (p' : List (Step M)) (t : ι),
      (Shape β b sp Dd σ' P' (pre ++ p') ∧ pathInv σ' p') → sp t ∈ atS Finset.univ c' →
      σ' t = true →
        (Shape β b sp Dd (Function.update σ' t false)
              (Function.update P' (sp t) (derivative (P' (sp t))))
              (pre ++ (p' ++ [(sp t, stB c' (sp t))])) ∧
            pathInv (Function.update σ' t false) (p' ++ [(sp t, stB c' (sp t))])) ∧
          seaMul b (nonSea sp Dd) (pre ++ (p' ++ [(sp t, stB c' (sp t))])) ≤
            seaMul b (nonSea sp Dd) (pre ++ p') ∧
          (oth c' (sp t) = a →
            seaPot b sp Dd pre Kc (Function.update P' (sp t) (derivative (P' (sp t))))
                (p' ++ [(sp t, stB c' (sp t))]) ≤
              seaMul b (nonSea sp Dd) (pre ++ p') * Kc (Function.update σ' t false)) := by
    intro σ' P' c' p' t hI _ hσt
    obtain ⟨hS', hp'⟩ := hI
    have hS'' : Shape β b sp Dd (Function.update σ' t false)
        (Function.update P' (sp t) (derivative (P' (sp t))))
        (pre ++ (p' ++ [(sp t, stB c' (sp t))])) := by
      rw [← List.append_assoc]
      exact shape_exit hsp hdisj hS' hσt _
    have hmul : seaMul b (nonSea sp Dd) (pre ++ (p' ++ [(sp t, stB c' (sp t))])) =
        seaMul b (nonSea sp Dd) (pre ++ p') := by
      rw [← List.append_assoc]
      exact seaMul_append_of_mem _ (sp_mem_nonSea sp Dd t) _
    refine ⟨⟨hS'', hpexit σ' p' t _ hp' hσt⟩, hmul.le, fun _ ↦ ?_⟩
    exact le_of_eq (by rw [seaPot_of_shape pre _ Kc hS'', hmul])
  have hdead : ∀ (σ' : ι → Bool) (n' : ℕ) (P' : Link3D M → ℝ[X]) (c' : Site3D M)
      (p' : List (Step M)) (i' : Link3D M),
      (Shape β b sp Dd σ' P' (pre ++ p') ∧ pathInv σ' p') → i' ∈ atS Finset.univ c' →
      i' ∈ nonSea sp Dd → (¬∃ t, i' = sp t ∧ σ' t = true) →
        potSum n' (seaPot b sp Dd pre Kc) P' a c' p' i' ≤ 0 := by
    intro σ' n' P' c' p' i' hI _ hiN hal
    exact potSum_dead a pre Kc hI.1 hiN hal n' c' p'
  have h2 := potSum_le_flags a (seaPot b sp Dd pre Kc)
    (fun p' ↦ seaMul b (nonSea sp Dd) (pre ++ p')) (fun p' ↦ seaMul_nonneg hb _ _) hb sp Dd
    (fun σ' P' _ p' ↦ Shape β b sp Dd σ' P' (pre ++ p') ∧ pathInv σ' p') Kc hKc E hE0 hsea
    hexit hdead hE σ n P c p i ⟨hS, hp⟩ hi
  exact h1.trans h2

/-! ## Section 5. The closing number by a ceiling -/

/-- **The family of the sea in a phase**: `X` at the special links whose flag is on, `1` at the
other links that are not of the sea, the weight cut at the spin one at the links of the sea. -/
def seaFam (β : ℝ) (sp : ι → Link3D M) (Dd : Finset (Link3D M)) (σ : ι → Bool)
    (e : Link3D M) : ℝ[X] :=
  if ∃ t, e = sp t ∧ σ t = true then X else if e ∈ nonSea sp Dd then 1 else h2P β

omit [∀ a, NeZero (M a)] in
theorem snn_seaFam {β : ℝ} (hβ : 0 ≤ β) (sp : ι → Link3D M) (Dd : Finset (Link3D M))
    (σ : ι → Bool) (e : Link3D M) : SNN (seaFam β sp Dd σ e) := by
  unfold seaFam
  by_cases h1 : ∃ t, e = sp t ∧ σ t = true
  · rw [ite_eq_left h1]
    exact SNN.X_mem
  · rw [ite_eq_right h1]
    by_cases h2 : e ∈ nonSea sp Dd
    · rw [ite_eq_left h2]
      exact SNN.one_mem
    · rw [ite_eq_right h2]
      exact snn_h2P hβ

/-- **The mean of a family of the shape by the multiplier and the family of the sea in the
phase.** -/
theorem famMean_le_seaMul_mul {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q))
    (hw0 : ∀ q g, 0 ≤ w q g) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) {sp : ι → Link3D M}
    {Dd : Finset (Link3D M)} {σ : ι → Bool} {P : Link3D M → ℝ[X]} {q : List (Step M)}
    (h : Shape β b sp Dd σ P q) :
    famMean w P ≤ seaMul b (nonSea sp Dd) q * famMean w (seaFam β sp Dd σ) := by
  have hF := h.snn
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  have hlam : ∀ e : Link3D M,
      0 ≤ (if e ∈ nonSea sp Dd then (1 : ℝ) else b ^ (q.map Prod.fst).count e) := by
    intro e
    by_cases he : e ∈ nonSea sp Dd
    · rw [ite_eq_left he]
      exact zero_le_one
    · rw [ite_eq_right he]
      exact pow_nonneg hb _
  have hdom : ∀ e : Link3D M,
      SNN (C (if e ∈ nonSea sp Dd then (1 : ℝ) else b ^ (q.map Prod.fst).count e) *
        seaFam β sp Dd σ e - P e) := by
    intro e
    by_cases he : e ∈ nonSea sp Dd
    · have hPe : seaFam β sp Dd σ e = P e := by
        unfold seaFam
        by_cases hal : ∃ t, e = sp t ∧ σ t = true
        · obtain ⟨t, rfl, hσ⟩ := hal
          rw [ite_eq_left ⟨t, rfl, hσ⟩, h1 t hσ]
        · rw [ite_eq_right hal, ite_eq_left he]
          rcases Finset.mem_union.mp he with h' | h'
          · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h'
            cases hσ : σ t with
            | false => exact (h2 t hσ).symm
            | true => exact absurd ⟨t, rfl, hσ⟩ hal
          · exact (h3 e h').symm
      rw [ite_eq_left he, C_1, one_mul, hPe, sub_self]
      exact SNN.zero
    · have hG : seaFam β sp Dd σ e = h2P β := by
        unfold seaFam
        have hal : ¬∃ t, e = sp t ∧ σ t = true := by
          rintro ⟨t, rfl, _⟩
          exact he (sp_mem_nonSea sp Dd t)
        rw [ite_eq_right hal, ite_eq_right he]
      rw [ite_eq_right he, hG]
      exact h4 e he
  exact famMean_le_prod_mul hw hw0 hF (snn_seaFam hβ sp Dd σ) hlam hdom

/-- **The closing number by a ceiling.** A factor with the ceiling `m ≤ cei` on a set of links
at which the family is constant. -/
theorem wmean_linkPP_le_ceil_of_shape {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) {β b : ℝ} (hβ : 0 ≤ β)
    (hb : 0 ≤ b) {sp : ι → Link3D M} {Dd : Finset (Link3D M)} {σ : ι → Bool}
    {P : Link3D M → ℝ[X]} {q : List (Step M)} (h : Shape β b sp Dd σ P q)
    {Θ : (Link3D M → SU2Group) → ℝ} {S : Finset (Link3D M)} {m cei : ℝ}
    (hceil : CeilOn w Θ S m) (hm : m ≤ cei) (hcei : 0 ≤ cei)
    (hS : ∀ e ∈ S, ∃ k : ℝ, P e = C k) :
    wmean w Θ (fun V ↦ linkPP P V) ≤
      cei * (seaMul b (nonSea sp Dd) q * famMean w (seaFam β sp Dd σ)) := by
  have hF := h.snn
  have h1 : wmean w Θ (fun V ↦ linkPP P V) ≤ m * famMean w P :=
    hceil (fun V ↦ linkPP P V) (continuous_linkPP P) (fun V ↦ linkPP_nonneg P hF V)
      (fun e he V y ↦ by
        obtain ⟨k, hk⟩ := hS e he
        exact linkPP_update_field P hk V y)
  have h0 : 0 ≤ famMean w P := famMean_nonneg hw0 hF
  have h2 := famMean_le_seaMul_mul hw hw0 hβ hb h
  have h3 : m * famMean w P ≤ cei * famMean w P := mul_le_mul_of_nonneg_right hm h0
  have h4 := mul_le_mul_of_nonneg_left h2 hcei
  linarith

end Shapes

end

end Aperanton.WalksInTheSeaWithMarkedLinks4D
