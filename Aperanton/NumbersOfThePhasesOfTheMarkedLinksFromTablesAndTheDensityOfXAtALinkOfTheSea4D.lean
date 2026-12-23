/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WalksOfABondOfSU2InTheSeaCutAtTheSpinOneWithMarkedLinksByTheirPhases4D

/-!
# The numbers of the phases of the marked links from tables, and the density of `X` at a link

Namespace `Aperanton.NumbersOfThePhasesFromTables4D`.

The statement `wmean_closSum_le_flagVal` of the module of the walks with marked links bounds the
closing terms of the walks of a bond through a family of the sea by the value of a phase, from
closing numbers `Kc` and numbers `E` at the steps along the special links. Here the numbers `E`
are read from a table over the special links and the two directions, the conditions on them are
conditions on tables of series of walks, and the closing numbers come from ceilings.

* `linkPP_update_add`, `linkPP_update_smul`, `closSum_update_add`, `closSum_update_smul`: the
  integral of a family and the closing terms of its walks are linear in the member at a link.
* `stepLook`, `stepLook_sp`: a table over the special links and the two directions read at a
  step.
* `half_sum_flagVal_le_table`: THE START. After a step along a marked link `l` from the site
  `c`, half the sum over the next links of the values of the phase `σ` is at most
  `Kc σ · r0cl + (1/2) ∑ [σ t'] E' σ t' d' · r0 t' d'`, for numbers `r0cl`, `r0` above the series
  `corrSer` of the walks from the step.
* `hE_of_tables`: THE NUMBERS OF THE PHASES FROM TABLES. With tables `arr`, `rcl`, `rho` above
  the arrivals and the series between the steps along the special links, and
  `Kc (σ − t) (arr + rcl) + (1/2) ∑ [σ − t alive] E' (σ − t) · rho ≤ E' σ t d`
  wherever `σ t` is on, the numbers `stepLook sp (E' σ)` satisfy the condition on the numbers of
  the phases.
* `ceilOff_le_nuC_of_count`, `ceilOn_congr`: the ceiling of a walk on a link that it meets once.
* `wmean_closing_le_ceil`: a closing term by a ceiling of its factor.
* `wmean_closing_le_second_strand`: a closing term with `X` left at a special link `sp t` is at
  most a quarter of the sum over the links at the far end of `sp t` of the closing terms of the
  bond along `sp t`, under the mean with the square of the character of the first walk as a
  factor.
* `famMean_le_sea`: a family with `1` or the weight cut at the spin one at every link has at
  most the mean of the sea.
* `famMean_X_le`: THE DENSITY OF `X` AT A LINK. For a set of links `N` and `l ∈ N`: the family
  with `X` at `l`, `1` at the other links of `N` and the weight cut at the spin one off `N` has
  the mean at most `nuC 1 · Λ / 2` times the mean of the sea, `Λ` above the series of the walks
  that leave `l` and come back to its first site.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: on the slice of side four at the window of the
first rung, `b = 0.3267`: the series of the closed walks through a link is at most `0.04990`
(the class 6 of the numbers of the walks between two steps, to the length fifty) plus a tail
`1.8e-4`, and the density is at most `1.6105 × 0.05008 / 2 = 0.0403`.

THE CONTROLS: with a table `E'` that is zero the start is `Kc σ · r0cl`, the closing number
times the series of the walks to the first site; in `famMean_X_le` the set `N` may be the link
`l` alone, and the statement is the density of `X` at a link of the sea.

THE FIELD IT WORKS TOWARDS: the hypothesis `hS` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278).

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.NumbersOfThePhasesFromTables4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D (Step stepSrc stepDst revStep followsW)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.StartOfTheLinesOfALink4D (PP_update_add PP_update_smul)
open Aperanton.FirstRungFromTheSpinOneSea4D (h2P snn_h2P)
open Aperanton.FirstRungFromTheClosingTermsInTheSpinOneSea4D (good_h2P)
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D (good_derivative continuous_closSum)
open Aperanton.MeanAgainstACeilingWithSplitMembers4D
open Aperanton.ClosingTermsByOneSplitMember4D (ceilOn_ceilOff ceilOff_compl_singleton_le)
open Aperanton.ClosingTermsUnderTheMeanByAPotential4D
  (wmean_linkPP_X_le_quarter_sum_closSum wmean_mul_factor)
open Aperanton.ClosingTermsWithMarkedLinks4D
open Aperanton.WalksInTheSeaWithMarkedLinks4D
open Aperanton.WeightsByTheNumbersOfWalks4D (offLen OnceOff)
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (nuC nuC_nonneg ceilOff)
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D (stepSrc_stepB stepDst_stepB)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-! ## Section 1. The closing terms are linear in the member at a link -/

theorem linkPP_update_add (P : Link3D M → ℝ[X]) (l : Link3D M) (A B : ℝ[X])
    (V : Link3D M → SU2Group) :
    linkPP (Function.update P l (A + B)) V =
      linkPP (Function.update P l A) V + linkPP (Function.update P l B) V := by
  unfold linkPP
  exact PP_update_add P (fun e : Link3D M ↦ e.1) far V (Finset.mem_univ l) A B

theorem linkPP_update_smul (P : Link3D M → ℝ[X]) (l : Link3D M) (k : ℝ) (A : ℝ[X])
    (V : Link3D M → SU2Group) :
    linkPP (Function.update P l (C k * A)) V = k * linkPP (Function.update P l A) V := by
  unfold linkPP
  exact PP_update_smul P (fun e : Link3D M ↦ e.1) far V (Finset.mem_univ l) k A

/-- **The closing terms of the walks are additive in the member at a link.** -/
theorem closSum_update_add (V : Link3D M → SU2Group) (l : Link3D M) :
    ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (A B : ℝ[X]) (a c : Site3D M) (p : List (Step M))
      (i : Link3D M),
      closSum n (Function.update P l (A + B)) a c p i V =
        closSum n (Function.update P l A) a c p i V +
          closSum n (Function.update P l B) a c p i V := by
  intro n
  induction n with
  | zero =>
    intro P A B a c p i
    rw [closSum, closSum, closSum, add_zero]
  | succ m ih =>
    intro P A B a c p i
    by_cases hi : i = l
    · have eS : ∀ Q : ℝ[X], Function.update (Function.update P l Q) i
          (derivative (Function.update P l Q i)) = Function.update P l (derivative Q) := by
        intro Q
        rw [hi, Function.update_self, Function.update_idem]
      have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
            closSum m (Function.update P l (derivative A + derivative B)) a (oth c i)
              (p ++ [(i, stB c i)]) k V =
          ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update P l (derivative A)) a (oth c i)
                (p ++ [(i, stB c i)]) k V +
            ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update P l (derivative B)) a (oth c i)
                (p ++ [(i, stB c i)]) k V := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ ih P _ _ a _ _ k
      rw [closSum, closSum, closSum, eS, eS, eS, derivative_add, hsum, linkPP_update_add]
      split_ifs <;> ring
    · have eS : ∀ Q : ℝ[X], Function.update (Function.update P l Q) i
          (derivative (Function.update P l Q i)) =
          Function.update (Function.update P i (derivative (P i))) l Q := by
        intro Q
        rw [Function.update_of_ne hi]
        exact Function.update_comm (Ne.symm hi) Q (derivative (P i)) P
      have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
            closSum m (Function.update (Function.update P i (derivative (P i))) l (A + B)) a
              (oth c i) (p ++ [(i, stB c i)]) k V =
          ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update (Function.update P i (derivative (P i))) l A) a
                (oth c i) (p ++ [(i, stB c i)]) k V +
            ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update (Function.update P i (derivative (P i))) l B) a
                (oth c i) (p ++ [(i, stB c i)]) k V := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ ih _ A B a _ _ k
      rw [closSum, closSum, closSum, eS, eS, eS, hsum, linkPP_update_add]
      split_ifs <;> ring

/-- **The closing terms of the walks are homogeneous in the member at a link.** -/
theorem closSum_update_smul (V : Link3D M → SU2Group) (l : Link3D M) (r : ℝ) :
    ∀ (n : ℕ) (P : Link3D M → ℝ[X]) (A : ℝ[X]) (a c : Site3D M) (p : List (Step M))
      (i : Link3D M),
      closSum n (Function.update P l (C r * A)) a c p i V =
        r * closSum n (Function.update P l A) a c p i V := by
  intro n
  induction n with
  | zero =>
    intro P A a c p i
    rw [closSum, closSum, mul_zero]
  | succ m ih =>
    intro P A a c p i
    by_cases hi : i = l
    · have eS : ∀ Q : ℝ[X], Function.update (Function.update P l Q) i
          (derivative (Function.update P l Q i)) = Function.update P l (derivative Q) := by
        intro Q
        rw [hi, Function.update_self, Function.update_idem]
      have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
            closSum m (Function.update P l (C r * derivative A)) a (oth c i)
              (p ++ [(i, stB c i)]) k V =
          r * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update P l (derivative A)) a (oth c i)
                (p ++ [(i, stB c i)]) k V := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ ih P _ a _ _ k
      rw [closSum, closSum, eS, eS, derivative_C_mul, hsum, linkPP_update_smul]
      split_ifs <;> ring
    · have eS : ∀ Q : ℝ[X], Function.update (Function.update P l Q) i
          (derivative (Function.update P l Q i)) =
          Function.update (Function.update P i (derivative (P i))) l Q := by
        intro Q
        rw [Function.update_of_ne hi]
        exact Function.update_comm (Ne.symm hi) Q (derivative (P i)) P
      have hsum : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
            closSum m (Function.update (Function.update P i (derivative (P i))) l (C r * A)) a
              (oth c i) (p ++ [(i, stB c i)]) k V =
          r * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
              closSum m (Function.update (Function.update P i (derivative (P i))) l A) a
                (oth c i) (p ++ [(i, stB c i)]) k V := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ ih _ A a _ _ k
      rw [closSum, closSum, eS, eS, hsum, linkPP_update_smul]
      split_ifs <;> ring

/-! ## Section 2. The numbers of the phases from tables -/

section Tables

variable {ι : Type*} [Fintype ι]

/-- A table over the special links and the two directions, read at a step. -/
def stepLook (sp : ι → Link3D M) (f : ι → Bool → ℝ) (e : Step M) : ℝ :=
  ∑ t : ι, if e.1 = sp t then f t e.2 else 0

omit [∀ a, NeZero (M a)] in
theorem stepLook_sp (sp : ι → Link3D M) (hsp : Function.Injective sp) (f : ι → Bool → ℝ)
    (t : ι) (d : Bool) : stepLook sp f ((sp t, d) : Step M) = f t d := by
  unfold stepLook
  have e1 : ((sp t, d) : Step M).1 = sp t := rfl
  rw [Finset.sum_eq_single t]
  · exact ite_eq_left e1
  · intro t' _ ht'
    exact ite_eq_right fun h ↦ ht' (hsp h).symm
  · intro h
    exact absurd (Finset.mem_univ t) h

omit [∀ a, NeZero (M a)] in
theorem stepLook_nonneg (sp : ι → Link3D M) {f : ι → Bool → ℝ} (hf : ∀ t d, 0 ≤ f t d)
    (e : Step M) : 0 ≤ stepLook sp f e := by
  unfold stepLook
  refine Finset.sum_nonneg fun t _ ↦ ?_
  by_cases h : e.1 = sp t
  · rw [ite_eq_left h]
    exact hf t e.2
  · rw [ite_eq_right h]

/-- **THE START. Half the sum of the values of a phase over the links after a step along a
marked link, by tables.** -/
theorem half_sum_flagVal_le_table (a : Site3D M) {b : ℝ} (hb : 0 < b) (sp : ι → Link3D M)
    (hsp : Function.Injective sp) (Dd : Finset (Link3D M)) {Kc : (ι → Bool) → ℝ}
    (hKc : ∀ σ, 0 ≤ Kc σ) {E' : (ι → Bool) → ι → Bool → ℝ} (hE' : ∀ σ t d, 0 ≤ E' σ t d)
    (cl : Step M)
    (hcl : ∀ y : Step M, y.1 ∉ nonSea sp Dd → stepDst y = a → followsW y cl = 1)
    (σ : ι → Bool) {l : Link3D M} (hl : l ∈ nonSea sp Dd) (c : Site3D M) {r0cl : ℝ}
    {r0 : ι → Bool → ℝ}
    (h0cl : ∀ n, b / 2 * corrSer (b / 2) (nonSea sp Dd) cl (l, stB c l) n ≤ r0cl)
    (h0 : ∀ t' d' n, b / 2 * corrSer (b / 2) (nonSea sp Dd) (sp t', d') (l, stB c l) n +
        (followsW ((l, stB c l) : Step M) (sp t', d') : ℝ) ≤ r0 t' d') (n : ℕ) :
    1 / 2 * ∑ k ∈ (atS Finset.univ (oth c l)).erase l,
        flagVal a b sp Dd Kc (fun σ e ↦ stepLook sp (E' σ) e) σ n (k, stB (oth c l) k) ≤
      Kc σ * r0cl + 1 / 2 * ∑ t' : ι, ∑ d' : Bool,
        (if σ t' = true then E' σ t' d' * r0 t' d' else 0) := by
  have hE0 : ∀ (τ : ι → Bool) (e : Step M), 0 ≤ stepLook sp (E' τ) e :=
    fun τ e ↦ stepLook_nonneg sp (hE' τ) e
  have h1 := half_sum_phaseVal_le_reach (a := a) hb (hKc σ) (nonSea sp Dd)
    (flagE_nonneg sp (E := fun σ e ↦ stepLook sp (E' σ) e) hE0 σ) cl hcl n c l hl
  have h2 := sum_flagE_mul sp hsp (fun σ e ↦ stepLook sp (E' σ) e) σ
    (fun e ↦ b / 2 * corrSer (b / 2) (nonSea sp Dd) e (l, stB c l) n +
      (followsW ((l, stB c l) : Step M) e : ℝ))
  have h3 : ∑ t : ι, ∑ d : Bool, (if σ t = true then
        stepLook sp (E' σ) (sp t, d) *
          (b / 2 * corrSer (b / 2) (nonSea sp Dd) (sp t, d) (l, stB c l) n +
            (followsW ((l, stB c l) : Step M) (sp t, d) : ℝ)) else 0) ≤
      ∑ t' : ι, ∑ d' : Bool, (if σ t' = true then E' σ t' d' * r0 t' d' else 0) := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
    by_cases ht : σ t = true
    · rw [ite_eq_left ht, ite_eq_left ht, stepLook_sp sp hsp]
      exact mul_le_mul_of_nonneg_left (h0 t d n) (hE' σ t d)
    · rw [ite_eq_right ht, ite_eq_right ht]
  have h4 := mul_le_mul_of_nonneg_left (h0cl n) (hKc σ)
  have h5 : ∑ e : Step M, flagE sp (fun σ e ↦ stepLook sp (E' σ) e) σ e *
        (b / 2 * corrSer (b / 2) (nonSea sp Dd) e (l, stB c l) n +
          (followsW ((l, stB c l) : Step M) e : ℝ)) ≤
      ∑ t' : ι, ∑ d' : Bool, (if σ t' = true then E' σ t' d' * r0 t' d' else 0) :=
    h2.le.trans h3
  unfold flagVal
  linarith

/-- **THE NUMBERS OF THE PHASES FROM TABLES.** -/
theorem hE_of_tables [DecidableEq ι] (a : Site3D M) {b : ℝ} (hb : 0 < b) (sp : ι → Link3D M)
    (hsp : Function.Injective sp) (Dd : Finset (Link3D M)) {Kc : (ι → Bool) → ℝ}
    (hKc : ∀ σ, 0 ≤ Kc σ) {E' : (ι → Bool) → ι → Bool → ℝ} (hE' : ∀ σ t d, 0 ≤ E' σ t d)
    (cl : Step M)
    (hcl : ∀ y : Step M, y.1 ∉ nonSea sp Dd → stepDst y = a → followsW y cl = 1)
    {arr rcl : ι → Bool → ℝ} {rho : ι → Bool → ι → Bool → ℝ}
    (harr : ∀ t d, stepDst ((sp t, d) : Step M) = a → 1 ≤ arr t d)
    (harr0 : ∀ t d, 0 ≤ arr t d)
    (hrcl : ∀ t d n, b / 2 * corrSer (b / 2) (nonSea sp Dd) cl (sp t, d) n ≤ rcl t d)
    (hrho : ∀ t' d' t d n,
      b / 2 * corrSer (b / 2) (nonSea sp Dd) (sp t', d') (sp t, d) n +
        (followsW ((sp t, d) : Step M) (sp t', d') : ℝ) ≤ rho t' d' t d)
    (hnum : ∀ (σ : ι → Bool) (t : ι) (d : Bool), σ t = true →
      Kc (Function.update σ t false) * (arr t d + rcl t d) +
          1 / 2 * ∑ t' : ι, ∑ d' : Bool,
            (if Function.update σ t false t' = true then
              E' (Function.update σ t false) t' d' * rho t' d' t d else 0) ≤ E' σ t d) :
    ∀ (σ : ι → Bool) (t : ι) (c : Site3D M) (n : ℕ), σ t = true →
      sp t ∈ atS Finset.univ c →
        (if oth c (sp t) = a then Kc (Function.update σ t false) else 0) +
            1 / 2 * ∑ k ∈ (atS Finset.univ (oth c (sp t))).erase (sp t),
              flagVal a b sp Dd Kc (fun σ e ↦ stepLook sp (E' σ) e)
                (Function.update σ t false) n (k, stB (oth c (sp t)) k) ≤
          stepLook sp (E' σ) (sp t, stB c (sp t)) := by
  intro σ t c n ht _
  have hS := half_sum_flagVal_le_table a hb sp hsp Dd hKc hE' cl hcl
    (Function.update σ t false) (sp_mem_nonSea sp Dd t) c
    (fun n ↦ hrcl t (stB c (sp t)) n) (fun t' d' n ↦ hrho t' d' t (stB c (sp t)) n) n
  have hK := hKc (Function.update σ t false)
  have h1 : (if oth c (sp t) = a then Kc (Function.update σ t false) else 0) ≤
      Kc (Function.update σ t false) * arr t (stB c (sp t)) := by
    by_cases hc : oth c (sp t) = a
    · rw [ite_eq_left hc]
      have h := harr t (stB c (sp t)) ((stepDst_stepB c (sp t)).trans hc)
      have h' := mul_le_mul_of_nonneg_left h hK
      linarith
    · rw [ite_eq_right hc]
      exact mul_nonneg hK (harr0 t _)
  have h2 := hnum σ t (stB c (sp t)) ht
  rw [stepLook_sp sp hsp]
  linarith

end Tables

/-! ## Section 3. The closing numbers by ceilings -/

section Closings

variable {ι : Type*} [Fintype ι]

/-- The ceiling on one link that the walk meets once. -/
theorem ceilOff_le_nuC_of_count {p : List (Step M)} {l : Link3D M}
    (h : (p.map Prod.fst).count l = 1) :
    ceilOff ({l} : Finset (Link3D M))ᶜ p ≤ nuC 1 := by
  refine ceilOff_compl_singleton_le ?_ ?_
  · intro x hx
    have hxl : x = l := by
      by_contra hne
      exact hx (Finset.mem_compl.mpr fun hm ↦ hne (Finset.mem_singleton.mp hm))
    rw [hxl]
    exact h.le
  · have hmem : l ∈ p.map Prod.fst := by
      by_contra hn
      rw [List.count_eq_zero.mpr hn] at h
      exact absurd h Nat.zero_ne_one
    have hnot : l ∉ ({l} : Finset (Link3D M))ᶜ := fun hm ↦
      Finset.mem_compl.mp hm (Finset.mem_singleton_self l)
    have hf : l ∈ (p.map Prod.fst).filter fun x ↦ x ∉ ({l} : Finset (Link3D M))ᶜ :=
      List.mem_filter.mpr ⟨hmem, decide_eq_true hnot⟩
    unfold offLen
    exact List.length_pos_of_mem hf

/-- A ceiling of a factor is a ceiling of every function equal to it. -/
theorem ceilOn_congr {w : Plane4 → SU2Group → ℝ} {Θ Θ' : (Link3D M → SU2Group) → ℝ}
    {S : Finset (Link3D M)} {m : ℝ} (h : CeilOn w Θ S m) (e : ∀ V, Θ' V = Θ V) :
    CeilOn w Θ' S m := by
  have e' : Θ' = Θ := funext e
  rw [e']
  exact h

/-- **A closing term by a ceiling of its factor**, for a family of the shape. -/
theorem wmean_closing_le_ceil {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) {sp : ι → Link3D M}
    {Dd : Finset (Link3D M)} {σ : ι → Bool} {P : Link3D M → ℝ[X]} {q : List (Step M)}
    (h : Shape β b sp Dd σ P q) (Φ : (Link3D M → SU2Group) → ℝ) (p : List (Step M))
    {S : Finset (Link3D M)} {m cei : ℝ}
    (hceil : CeilOn (wilsonP χ β) (fun V ↦ Φ V * χ (walkVal p V) ^ 2) S m) (hm : m ≤ cei)
    (hcei : 0 ≤ cei) (hS : ∀ e ∈ S, ∃ k : ℝ, P e = C k) :
    wmean (wilsonP χ β) Φ (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) ≤
      cei * (seaMul b (nonSea sp Dd) q * famMean (wilsonP χ β) (seaFam β sp Dd σ)) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q g, 0 ≤ wilsonP χ β q g := fun q g ↦ (wilsonP_pos β q g).le
  have e : wmean (wilsonP χ β) Φ (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) =
      wmean (wilsonP χ β) (fun V ↦ Φ V * χ (walkVal p V) ^ 2) (fun V ↦ linkPP P V) :=
    wmean_mul_factor (wilsonP χ β) Φ (fun V ↦ χ (walkVal p V) ^ 2) (fun V ↦ linkPP P V)
  rw [e]
  exact wmean_linkPP_le_ceil_of_shape hw hw0 hβ hb h hceil hm hcei hS

/-- **A closing term with `X` left at a special link: the bond along the link.** -/
theorem wmean_closing_le_second_strand (hloop : ∀ e : Link3D M, far e ≠ e.1) {β b : ℝ}
    {sp : ι → Link3D M} {Dd : Finset (Link3D M)} {σ : ι → Bool} {P : Link3D M → ℝ[X]}
    {q : List (Step M)} (h : Shape β b sp Dd σ P q) {t : ι} (ht : σ t = true)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (p : List (Step M)) :
    4 * wmean (wilsonP χ β) Φ (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) ≤
      ∑ k ∈ atS Finset.univ (far (sp t)),
        wmean (wilsonP χ β) (fun V ↦ Φ V * χ (walkVal p V) ^ 2)
          (fun V ↦ closSum (famDeg (Function.update P (sp t) 1))
            (Function.update P (sp t) 1) (sp t).1 (far (sp t)) [(sp t, false)] k V) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q g, 0 ≤ wilsonP χ β q g := fun q g ↦ (wilsonP_pos β q g).le
  have hΘ : Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 :=
    ((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal p)).pow 2
  have hG : ∀ e, ∃ s : ℝ, Good (Function.update P (sp t) 1 e) s := by
    intro e
    by_cases he : e = sp t
    · rw [he, Function.update_self]
      have h1' : Good (C (1 : ℝ)) 1 := good_const zero_le_one
      rw [C_1] at h1'
      exact ⟨1, h1'⟩
    · rw [Function.update_of_ne he]
      exact h.2.2.2.2 e
  choose s hs using hG
  have h4 := wmean_linkPP_X_le_quarter_sum_closSum hloop hw hw0 (hΦ.mul hΘ)
    (fun V ↦ mul_nonneg (hΦ0 V) (sq_nonneg _)) (famDeg (Function.update P (sp t) 1)) P s
    (sp t) (h.1 t ht) hs le_rfl
  have e : wmean (wilsonP χ β) Φ (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) =
      wmean (wilsonP χ β) (fun V ↦ Φ V * χ (walkVal p V) ^ 2) (fun V ↦ linkPP P V) :=
    wmean_mul_factor (wilsonP χ β) Φ (fun V ↦ χ (walkVal p V) ^ 2) (fun V ↦ linkPP P V)
  rw [e]
  exact h4

end Closings

/-! ## Section 4. The density of `X` at a link -/

/-- A family with `1` or the weight cut at the spin one at every link has at most the mean of
the sea. -/
theorem famMean_le_sea {β : ℝ} (hβ : 0 ≤ β) (F : Link3D M → ℝ[X])
    (hF : ∀ e, F e = 1 ∨ F e = h2P β) :
    famMean (wilsonP χ β) F ≤ famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q g, 0 ≤ wilsonP χ β q g := fun q g ↦ (wilsonP_pos β q g).le
  refine famMean_mono hw hw0 (fun e ↦ ?_) (fun _ ↦ snn_h2P hβ) (fun e ↦ ?_)
  · rcases hF e with h | h
    · rw [h]
      exact SNN.one_mem
    · rw [h]
      exact snn_h2P hβ
  · rcases hF e with h | h
    · rw [h]
      have h1 := (good_h2P hβ).sub_snn
      rw [C_1] at h1
      exact h1
    · rw [h, sub_self]
      exact SNN.zero

/-- The multiplier of the empty path is one. -/
theorem seaMul_nil (b : ℝ) (N : Finset (Link3D M)) : seaMul b N ([] : List (Step M)) = 1 := by
  unfold seaMul
  refine Finset.prod_eq_one fun e _ ↦ ?_
  by_cases he : e ∈ N
  · rw [ite_eq_left he]
  · rw [ite_eq_right he]
    simp

/-- **THE DENSITY OF `X` AT A LINK.** -/
theorem famMean_X_le (hM : ∀ a, 2 ∣ M a) (hloop : ∀ e : Link3D M, far e ≠ e.1) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {b : ℝ} (hb : 0 < b)
    (hbH : SNN (C b * h2P β - derivative (h2P β))) (N : Finset (Link3D M)) {l : Link3D M}
    (hl : l ∈ N) (F : Link3D M → ℝ[X]) (hFl : F l = X) (hF1 : ∀ e ∈ N, e ≠ l → F e = 1)
    (hFs : ∀ e, e ∉ N → F e = h2P β) {Lam : ℝ}
    (hLam : ∀ n, b / 2 * corrSer (b / 2) N (l, false) (l, false) n ≤ Lam) :
    famMean (wilsonP χ β) F ≤
      nuC 1 * Lam / 2 * famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β) := by
  have hβ : 0 ≤ β := by linarith
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q g, 0 ≤ wilsonP χ β q g := fun q g ↦ (wilsonP_pos β q g).le
  have hZ0 : 0 ≤ famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β) :=
    famMean_nonneg hw0 fun _ ↦ snn_h2P hβ
  have hK0 : 0 ≤ nuC 1 * famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β) :=
    mul_nonneg (nuC_nonneg 1) hZ0
  -- the system with no special link and the dead links `N`
  have hN : nonSea (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N = N := by
    unfold nonSea
    rw [Finset.univ_eq_empty, Finset.image_empty, Finset.empty_union]
  have hlN : l ∈ nonSea (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N := by
    rw [hN]
    exact hl
  have hno : ∀ (τ : Fin 0 → Bool) (e : Step M),
      ¬∃ t, e.1 = (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) t ∧ τ t = true :=
    fun _ _ ⟨t, _⟩ ↦ t.elim0
  -- the family after the step along `l`
  have hG : ∀ e, ∃ s : ℝ, Good (Function.update F l 1 e) s := by
    intro e
    by_cases he : e = l
    · rw [he, Function.update_self]
      have h1' : Good (C (1 : ℝ)) 1 := good_const zero_le_one
      rw [C_1] at h1'
      exact ⟨1, h1'⟩
    · rw [Function.update_of_ne he]
      by_cases heN : e ∈ N
      · rw [hF1 e heN he]
        have h1' : Good (C (1 : ℝ)) 1 := good_const zero_le_one
        rw [C_1] at h1'
        exact ⟨1, h1'⟩
      · rw [hFs e heN]
        exact ⟨1, good_h2P hβ⟩
  have hShape : Shape β b (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N
      (fun t : Fin 0 ↦ (t.elim0 : Bool)) (Function.update F l 1) [((l, false) : Step M)] := by
    refine ⟨fun t ↦ t.elim0, fun t ↦ t.elim0, fun e he ↦ ?_, fun e he ↦ ?_, hG⟩
    · by_cases hel : e = l
      · rw [hel, Function.update_self]
      · rw [Function.update_of_ne hel]
        exact hF1 e he hel
    · rw [hN] at he
      have hel : e ≠ l := by
        intro h
        rw [h] at he
        exact he hl
      have hc : ([((l, false) : Step M)].map Prod.fst).count e = 0 :=
        List.count_eq_zero.mpr fun hm ↦ hel (by simpa using hm)
      rw [Function.update_of_ne hel, hFs e he, hc, pow_zero, C_1, one_mul, sub_self]
      exact SNN.zero
  choose s hs using hG
  have h4 := wmean_linkPP_X_le_quarter_sum_closSum hloop hw hw0
    (continuous_const : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) (famDeg (Function.update F l 1)) F s l hFl hs le_rfl
  -- the walks of the bond along `l`
  have hwalk := wmean_closSum_le_flagVal hw
    (continuous_const : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ)) hb.le hbH l.1
    (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) (fun t ↦ t.elim0) N (fun t ↦ t.elim0) []
    (fun _ p ↦ (p.map Prod.fst).count l = 1)
    (fun _ p i d hp hi ↦ by
      have hil : l ≠ i := by
        intro h
        rw [← h] at hi
        exact hi hlN
      rw [count_append_step, ite_eq_right hil, add_zero]
      exact hp)
    (fun _ _ t ↦ t.elim0)
    (fun _ ↦ nuC 1 * famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β)) (fun _ ↦ hK0)
    (fun τ P p hS hp ↦ by
      have hP1 : P l = 1 := hS.2.2.1 l hl
      have hceil := ceilOn_congr (ceilOn_ceilOff hM hβ1 hβ2 p ({l} : Finset (Link3D M)))
        (Θ' := fun V ↦ 1 * χ (walkVal p V) ^ 2) (fun V ↦ one_mul _)
      have h1 := wmean_closing_le_ceil hβ hb.le hS (fun _ ↦ (1 : ℝ)) p hceil
        (ceilOff_le_nuC_of_count hp) (nuC_nonneg 1)
        (fun e he ↦ ⟨1, by rw [Finset.mem_singleton.mp he, hP1, C_1]⟩)
      have hfam : famMean (wilsonP χ β)
            (seaFam β (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N τ) ≤
          famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β) := by
        refine famMean_le_sea hβ _ fun e ↦ ?_
        have hnone : ¬∃ t : Fin 0, e = (t.elim0 : Link3D M) ∧ τ t = true :=
          fun ⟨t, _⟩ ↦ t.elim0
        unfold seaFam
        rw [ite_eq_right hnone]
        by_cases he : e ∈ nonSea (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N
        · rw [ite_eq_left he]
          exact Or.inl rfl
        · rw [ite_eq_right he]
          exact Or.inr rfl
      have hsM := seaMul_nonneg hb.le (nonSea (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N)
        ([] ++ p)
      have h5 := mul_le_mul_of_nonneg_left hfam (mul_nonneg (nuC_nonneg 1) hsM)
      linarith)
    (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ t ↦ t.elim0)
    (fun t : Fin 0 ↦ (t.elim0 : Bool)) (famDeg (Function.update F l 1))
    (Function.update F l 1) (far l) [((l, false) : Step M)]
  have hmul : seaMul b (nonSea (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N)
      ([] ++ [((l, false) : Step M)]) = 1 := by
    rw [seaMul_append_of_mem [] hlN false, seaMul_nil]
  have hone : ((([((l, false) : Step M)] : List (Step M)).map Prod.fst).count l = 1) := by
    simp
  have hk : ∀ k ∈ atS Finset.univ (far l),
      wmean (wilsonP χ β) (fun _ ↦ (1 : ℝ))
          (fun V ↦ closSum (famDeg (Function.update F l 1)) (Function.update F l 1) l.1
            (far l) [(l, false)] k V) ≤
        flagVal l.1 b (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N
          (fun _ ↦ nuC 1 * famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β))
          (fun _ _ ↦ 0) (fun t : Fin 0 ↦ (t.elim0 : Bool))
          (famDeg (Function.update F l 1)) (k, stB (far l) k) := by
    intro k hk
    have h := hwalk k hShape hone hk
    rw [hmul, one_mul] at h
    exact h
  have hlat : l ∈ atS Finset.univ (far l) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, Or.inr rfl⟩
  have hsplit := Finset.add_sum_erase (atS Finset.univ (far l))
    (fun k ↦ flagVal l.1 b (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N
      (fun _ ↦ nuC 1 * famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β))
      (fun _ _ ↦ 0) (fun t : Fin 0 ↦ (t.elim0 : Bool))
      (famDeg (Function.update F l 1)) (k, stB (far l) k)) hlat
  have hl0 : flagVal l.1 b (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N
      (fun _ ↦ nuC 1 * famMean (wilsonP χ β) (fun _ : Link3D M ↦ h2P β))
      (fun _ _ ↦ 0) (fun t : Fin 0 ↦ (t.elim0 : Bool))
      (famDeg (Function.update F l 1)) (l, stB (far l) l) = 0 := by
    unfold flagVal
    rw [phaseVal_of_mem _ _ _ _ _ (s := ((l, stB (far l) l) : Step M)) hlN]
    exact flagE_of_not _ _ (hno _ _)
  have e1 : oth l.1 l = far l := oth_base rfl
  have e2 : stB l.1 l = false := by
    unfold SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB
    exact ite_eq_left rfl
  have hcl : ∀ y : Step M, y.1 ∉ nonSea (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N →
      stepDst y = l.1 → followsW y ((l, false) : Step M) = 1 := by
    intro y hy hd
    have hsrc : stepSrc ((l, false) : Step M) = l.1 := by simp [stepSrc]
    unfold followsW
    refine ite_eq_left ⟨hd.trans hsrc.symm, fun h ↦ hy ?_⟩
    have hy1 : y.1 = l := by
      have h' := congrArg Prod.fst h
      exact h'.symm
    rw [hy1]
    exact hlN
  have hreach := half_sum_phaseVal_le_reach (a := l.1) hb hK0
    (nonSea (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N)
    (flagE_nonneg (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) (E := fun _ _ ↦ (0 : ℝ))
      (fun _ _ ↦ le_rfl) (fun t : Fin 0 ↦ (t.elim0 : Bool)))
    ((l, false) : Step M) hcl (famDeg (Function.update F l 1)) l.1 l hlN
  rw [e1, e2] at hreach
  have hzero : ∑ e : Step M, flagE (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) (fun _ _ ↦ (0 : ℝ))
        (fun t : Fin 0 ↦ (t.elim0 : Bool)) e *
        (b / 2 * corrSer (b / 2) (nonSea (fun t : Fin 0 ↦ (t.elim0 : Link3D M)) N) e
          (l, false) (famDeg (Function.update F l 1)) +
          (followsW ((l, false) : Step M) e : ℝ)) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      rw [flagE_of_not _ _ (hno _ e), zero_mul]
  rw [hzero] at hreach
  have hLam' := hLam (famDeg (Function.update F l 1))
  rw [← hN] at hLam'
  have hK1 := mul_le_mul_of_nonneg_left hLam' hK0
  have hsumk := Finset.sum_le_sum hk
  unfold flagVal at hsplit hl0 hsumk
  have eA : famMean (wilsonP χ β) F =
      wmean (wilsonP χ β) (fun _ ↦ (1 : ℝ)) (fun V ↦ linkPP F V) := rfl
  rw [eA]
  linarith

end

end Aperanton.NumbersOfThePhasesFromTables4D
