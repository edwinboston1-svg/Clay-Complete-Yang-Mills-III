/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DensitiesOfThePhasesAndTheTwoStrandsOfTheSpinOneWithRationalTables4D
import Aperanton.SeriesOfTheWalksBetweenTheMarkedStepsOfTheSliceOfSideFourByPathsAndClasses4D

/-!
# The values of the two strands of the spin one on the slice of side four, in the rational
numbers

Namespace `Aperanton.ValuesOfTheTwoStrandsOnTheSliceOfSideFour4D`.

On the slice of side four, at the window `0.32956 ≤ β ≤ 0.32957` of the first rung of SU(2) and
with the multiplier `b = 3267 / 10000` of the sea cut at the spin one: the closing terms of the
walks of the first strand of the spin one at a link `g`, for the three families that the split
of the members at a link `i` at the far end of `g` and at a link `j` at the base of `g` leaves,
are bounded by the mean of the sea times a rational number that depends on the moves of the
three links only.

* `nuQ`, `c1loQ`, `LamQ`, `nuC_one_eq`, `hbH_window`, `c1lo_le`, `loop_series_le`: the constants
  of the window and the series of the walks that leave a link and come back to its first site.
* `arrQ`, `rclQ`, `harr_of_desc`, `hrcl_of_desc`, `hrho_of_desc`: the tables of the arrivals, of
  the series to a closing step and between the steps along the special links, from a
  description of the special links by lists of moves.
* `evQ`: the value of the two strands for a description: `startVal` of the module of the two
  strands at these tables, with the densities `densNum c1loQ (nuQ · LamQ / 2)`.
* `half_sum_closSum_le_evQ`: for special links described from one site: half the sum of the
  means of the closing terms of the walks after a step along a special link is at most the
  multiplier of the path times the mean of the sea times `evQ`.
* `mgOf`, `miOf`, `mjOf`, `sp2`, `sp3`, `descA`, `descB`, `flagP`, `sgA`, `sgBC`, `evA`, `evBC`,
  `evBX`: the moves of the links `g`, `i`, `j`, the two systems of special links with their
  flags, and the three values.
* `half_sum_closSum_A`: THE FAMILY WITH `1` AT `i`. Half the sum over the links `j` at the base
  of `g` of the means of the closing terms of the first strand is at most the mean of the sea
  times `evA (mgOf g) (miOf g i)`.
* `half_sum_closSum_BC`, `half_sum_closSum_BX`: THE FAMILIES WITH `X` AT `i` AND `1` OR `X` AT
  `j`, after the first step along `j`: half the sum over the links after `j` of the means of
  the closing terms is at most the mean of the sea times `evBC`, `evBX`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: by the script `proofplan_1219/jc/ev.cjs` (the
same recursion in exact rational arithmetic; no proof) `evA = 0.00736328` for every link `i`,
and `(evBC, evBX) = (0.0227871, 0.0346240)` for four of the five links `j`,
`(0.0289203, 0.0962821)` for the link `j` that turns the cube coordinate of `i`.

THE CONTROLS: the ceiling of the first walk is `nuC 1` on the link that carries `1` (the link
`i`, or `j`), and four in the family with `X` at both; the family with `X` at `i` and `1` at
`j` has the flag of `j` off, and a path that met `j` twice would not have the ceiling.

THE FIELD IT WORKS TOWARDS: the hypothesis `hS` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278).

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.ValuesOfTheTwoStrandsOnTheSliceOfSideFour4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.FirstRungFromTheCutPartAtOneLink4D
open Aperanton.FirstRungFromTheSpinOneSea4D
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.FirstRungFromTheClosingTermsInTheSpinOneSea4D
open Aperanton.MeanAgainstACeilingWithSplitMembers4D
open Aperanton.ClosingTermsByOneSplitMember4D (ceilOn_ceilOff ceilOff_le_four dom_h2P_derivative)
open Aperanton.ClosingTermsWithMarkedLinks4D
open Aperanton.WalksInTheSeaWithMarkedLinks4D
open Aperanton.NumbersOfThePhasesFromTables4D
open Aperanton.TwoStrandsOfTheSpinOne4D
open Aperanton.TwoStrandsWithRationalTables4D
open Aperanton.SeriesBetweenTheMarkedSteps4D
open Aperanton.NumbersOfTheWalksByClass4D
open Aperanton.WeightsByTheNumbersOfWalks4D (nbCount stepSrc_not_stepB)
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (nuC nuC_nonneg ceilOff far_eq_add
  oth_eq_add)
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D (stepSrc_stepB stepDst_stepB)
open Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D (farWalk)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The constants of the window -/

/-- The ceiling of a walk on a link that it meets once, a rational number. -/
def nuQ : ℚ := 16105 / 10000

/-- A floor of twice the level of the spin one half at the window. -/
def c1loQ : ℚ := 3237518 / 10000000

/-- A ceiling of the series of the walks that leave a link and come back to its first site. -/
def LamQ : ℚ := S1Q 6 + tailQ

theorem nuC_one_eq : nuC 1 = ((nuQ : ℚ) : ℝ) := by
  unfold nuC nuQ
  norm_num

theorem half_b : (3267 / 10000 : ℝ) / 2 = 3267 / 20000 := by norm_num

/-- **The multiplier of the sea at the window**: `b · h2P − h2P'` is in the cone for
`b = 3267 / 10000`. -/
theorem hbH_window {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    SNN (C (3267 / 10000 : ℝ) * h2P β - derivative (h2P β)) := by
  have hβ : 0 ≤ β := by linarith
  have h1 := Aperanton.PairCeilingsFourSix4D.level_one_window_le hβ hβ2
  have h2 := Aperanton.FloorOfTheFamilyFourSix4D.level_one_window_ge hβ1
  have h3 := cJ_two_window_le hβ1 hβ2
  have h3' : cJ β 2 ≤ 52882 / 1000000 := by
    have e : (52882 : ℝ) / 10 ^ 6 = 52882 / 1000000 := by norm_num
    rw [e] at h3
    exact h3
  exact dom_h2P_derivative hβ (by linarith) (by linarith)

theorem c1lo_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) :
    ((c1loQ : ℚ) : ℝ) ≤ 2 * spinLevel 1 β := by
  have h2 := Aperanton.FloorOfTheFamilyFourSix4D.level_one_window_ge hβ1
  have e : ((c1loQ : ℚ) : ℝ) = 3237518 / 10000000 := by
    unfold c1loQ
    norm_num
  rw [e]
  linarith

/-- **The series of the walks that leave a link and come back to its first site.** -/
theorem loop_series_le (N : Finset (Link3D M4)) (l : Link3D M4) (n : ℕ) :
    (3267 / 20000 : ℝ) * corrSer (3267 / 20000) N (l, false) (l, false) n ≤
      ((LamQ : ℚ) : ℝ) := by
  have hx0 : (0 : ℝ) ≤ 3267 / 20000 := by norm_num
  have hx5 : 5 * (3267 / 20000 : ℝ) < 1 := by norm_num
  have htab : ∀ j, j < 50 → (corrCount N ((l, false) : Step M4) (l, false) j : ℝ) ≤
      (((tabL 6).getD (j + 1) 0 : ℕ) : ℝ) := by
    intro j hj
    have h1 := corrCount_add N ((l, false) : Step M4) (l, false) j
    rw [nbCount_self ((l, false) : Step M4) (by omega : j + 1 ≤ 50)] at h1
    exact_mod_cast (Nat.le_add_right _ _).trans h1.le
  have hser := corrSer_le_head_tail hx0 hx5 N ((l, false) : Step M4) (l, false) 50 _ htab n
  have hmul := mul_le_mul_of_nonneg_left hser hx0
  have hhead : (3267 / 20000 : ℝ) * ∑ j ∈ Finset.range 50, (3267 / 20000 : ℝ) ^ j *
        (((tabL 6).getD (j + 1) 0 : ℕ) : ℝ) =
      ∑ j ∈ Finset.range 50, (3267 / 20000 : ℝ) ^ (j + 1) *
        (((tabL 6).getD (j + 1) 0 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  rw [mul_add, hhead] at hmul
  have h6 := S1_le (c := 6) (by norm_num)
  have htl := tail_le
  unfold LamQ
  rw [Rat.cast_add]
  linarith

/-! ## Section 2. The tables of a description -/

section Tables

variable {ι : Type*} [Fintype ι]

/-- The table of the arrivals at the end of a list of moves. -/
def arrQ (desc : ι → List Move × Move) (pt : List Move) (t : ι) (d : Bool) : ℚ :=
  if arrD desc pt t d = true then 1 else 0

/-- The table of the series to the closing step `(tc, dc)`. -/
def rclQ (desc : ι → List Move × Move) (tc : ι) (dc : Bool) (t : ι) (d : Bool) : ℚ :=
  rhoQ desc tc dc t d - (if folD desc t d tc dc = true then 1 else 0)

omit [Fintype ι] in
theorem arrQ_nonneg (desc : ι → List Move × Move) (pt : List Move) (t : ι) (d : Bool) :
    0 ≤ arrQ desc pt t d := by
  unfold arrQ
  by_cases h : arrD desc pt t d = true
  · rw [ite_eq_left h]
    exact zero_le_one
  · exact (ite_eq_right h).ge

omit [Fintype ι] in
theorem harr_of_desc (a : Site3D M4) (sp : ι → Link3D M4) (desc : ι → List Move × Move)
    (hdesc : ∀ t, ((sp t, (desc t).2.2) : Step M4) = stepAt (walkTo a (desc t).1) (desc t).2)
    (pt : List Move) (t : ι) (d : Bool) (h : stepDst ((sp t, d) : Step M4) = walkTo a pt) :
    1 ≤ arrQ desc pt t d := by
  unfold arrQ
  exact (ite_eq_left (arrD_of_stepDst a sp desc hdesc pt t d h)).ge

theorem hrho_of_desc (a : Site3D M4) (sp : ι → Link3D M4) (hsp : Function.Injective sp)
    (desc : ι → List Move × Move)
    (hdesc : ∀ t, ((sp t, (desc t).2.2) : Step M4) = stepAt (walkTo a (desc t).1) (desc t).2)
    (t' : ι) (d' : Bool) (t : ι) (d : Bool) (n : ℕ) :
    (3267 / 10000 : ℝ) / 2 *
          corrSer ((3267 / 10000 : ℝ) / 2) (nonSea sp ∅) (sp t', d') (sp t, d) n +
        (followsW ((sp t, d) : Step M4) (sp t', d') : ℝ) ≤
      ((rhoQ desc t' d' t d : ℚ) : ℝ) := by
  rw [half_b]
  exact corrSer_le_rhoQ a sp hsp desc hdesc t' d' t d n

theorem hrcl_of_desc (a : Site3D M4) (sp : ι → Link3D M4) (hsp : Function.Injective sp)
    (desc : ι → List Move × Move)
    (hdesc : ∀ t, ((sp t, (desc t).2.2) : Step M4) = stepAt (walkTo a (desc t).1) (desc t).2)
    (tc : ι) (dc : Bool) (t : ι) (d : Bool) (n : ℕ) :
    (3267 / 10000 : ℝ) / 2 *
        corrSer ((3267 / 10000 : ℝ) / 2) (nonSea sp ∅) (sp tc, dc) (sp t, d) n ≤
      ((rclQ desc tc dc t d : ℚ) : ℝ) := by
  have h := hrho_of_desc a sp hsp desc hdesc tc dc t d n
  have hf : (followsW ((sp t, d) : Step M4) (sp tc, dc) : ℝ) =
      (((if folD desc t d tc dc = true then 1 else 0 : ℚ)) : ℝ) := by
    rw [followsW_desc a sp desc hdesc t d tc dc]
    by_cases hfd : folD desc t d tc dc = true
    · rw [ite_eq_left hfd, ite_eq_left hfd, Nat.cast_one, Rat.cast_one]
    · rw [ite_eq_right hfd, ite_eq_right hfd, Nat.cast_zero, Rat.cast_zero]
  unfold rclQ
  rw [Rat.cast_sub, ← hf]
  linarith

end Tables

/-! ## Section 3. The value of the two strands for a description -/

/-- **The value of the two strands for a description**: the special link `tg` carries the spin
one, `(tc, dc)` is the closing step and `pt` the list of moves to the first site of the first
strand, `cei` the ceiling of the first walk, `σ` the phase and `(t0, d0)` the step before the
start. -/
def evQ {ι : Type} [Fintype ι] [DecidableEq ι] (desc : ι → List Move × Move) (tg tc : ι)
    (dc : Bool) (pt : List Move) (cei : ℚ) (σ : ι → Bool) (t0 : ι) (d0 : Bool) : ℚ :=
  startVal
    (Kc1 tg cei nuQ (fun σ ↦ densNum c1loQ (nuQ * LamQ / 2) (alive σ)) (arrQ desc [])
      (rclQ desc tg false) (rhoQ desc))
    (arrQ desc pt) (rclQ desc tc dc) (rhoQ desc) σ (rclQ desc tc dc t0 d0)
    (fun t' d' ↦ rhoQ desc t' d' t0 d0)

/-- **The closing terms of the walks after a step along a special link, by the value of the
two strands**, on the slice of side four at the window. -/
theorem half_sum_closSum_le_evQ {ι : Type} [Fintype ι] [DecidableEq ι] {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (a : Site3D M4)
    (sp : ι → Link3D M4) (hsp : Function.Injective sp) (desc : ι → List Move × Move)
    (hdesc : ∀ t, ((sp t, (desc t).2.2) : Step M4) = stepAt (walkTo a (desc t).1) (desc t).2)
    (tg : ι) (htg : (sp tg).1 = a) (tc : ι) (dc : Bool) (pt : List Move)
    (hcl : stepSrc ((sp tc, dc) : Step M4) = walkTo a pt) (S₁ : Finset (Link3D M4))
    (hS₁ : ∀ l ∈ S₁, l ∈ nonSea sp ∅) {ceiQ : ℚ} (hcei : 0 ≤ ceiQ)
    (pinv : List (Step M4) → Prop)
    (hpinv : ∀ (p : List (Step M4)) (l : Link3D M4) (d : Bool), pinv p → l ∉ S₁ →
      pinv (p ++ [(l, d)]))
    (hceil : ∀ p, pinv p →
      CeilOn (wilsonP χ β) (fun V ↦ χ (walkVal p V) ^ 2) S₁ ((ceiQ : ℚ) : ℝ))
    (σ : ι → Bool) (hσS : ∀ l ∈ S₁, ∀ t, l = sp t → σ t = false) (P : Link3D M4 → ℝ[X])
    (p : List (Step M4)) (hSh : Shape β (3267 / 10000) sp ∅ σ P p) (hp : pinv p) (t0 : ι)
    (c : Site3D M4) (n : ℕ) :
    1 / 2 * ∑ k ∈ (atS Finset.univ (oth c (sp t0))).erase (sp t0),
        wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ closSum n P (walkTo a pt) (oth c (sp t0)) p k V) ≤
      seaMul (3267 / 10000) (nonSea sp ∅) p *
        (famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
          ((evQ desc tg tc dc pt ceiQ σ t0 (stB c (sp t0)) : ℚ) : ℝ)) := by
  have hM : ∀ a : Fin 3, 2 ∣ M4 a := fun _ ↦ ⟨2, rfl⟩
  have hloop : ∀ e : Link3D M4, far e ≠ e.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have h := half_sum_closSum_le_rat hM hloop hβ1 hβ2 (b := 3267 / 10000) (by norm_num)
    (hbH_window hβ1 hβ2) sp hsp tg S₁ hS₁ hcei pinv hpinv hceil (c₁Q := c1loQ)
    (LamQ := LamQ) (nuQ := nuQ) (by unfold c1loQ; norm_num) (c1lo_le hβ1)
    (by unfold c1loQ; norm_num)
    (fun N l n ↦ by
      rw [half_b]
      exact loop_series_le N l n)
    nuC_one_eq (walkTo a pt) (sp tc, dc)
    (fun y hy hd ↦ followsW_of_src (sp_mem_nonSea sp ∅ tc) y hy (hd.trans hcl.symm))
    (arr₁ := arrQ desc pt) (rcl₁ := rclQ desc tc dc) (arr₂ := arrQ desc [])
    (rcl₂ := rclQ desc tg false) (rho := rhoQ desc) (harr_of_desc a sp desc hdesc pt)
    (arrQ_nonneg desc pt) (hrcl_of_desc a sp hsp desc hdesc tc dc)
    (fun t d h ↦ harr_of_desc a sp desc hdesc [] t d (h.trans htg)) (arrQ_nonneg desc [])
    (hrcl_of_desc a sp hsp desc hdesc tg false) (hrho_of_desc a sp hsp desc hdesc) σ hσS P p
    hSh hp (sp_mem_nonSea sp ∅ t0) c (r0cl := rclQ desc tc dc t0 (stB c (sp t0)))
    (r0 := fun t' d' ↦ rhoQ desc t' d' t0 (stB c (sp t0)))
    (fun n ↦ hrcl_of_desc a sp hsp desc hdesc tc dc t0 (stB c (sp t0)) n)
    (fun t' d' n ↦ hrho_of_desc a sp hsp desc hdesc t' d' t0 (stB c (sp t0)) n) n
  exact h

/-! ## Section 4. The links `g`, `i`, `j` -/

/-- The move of the step along `g` from its base. -/
def mgOf (g : Link3D M4) : Move := (g.2, false)

/-- The move of the step along `i` from the far end of `g`. -/
def miOf (g i : Link3D M4) : Move := moveOf ((i, stB (far g) i) : Step M4)

/-- The move of the step along `j` from the base of `g`. -/
def mjOf (g j : Link3D M4) : Move := moveOf ((j, stB g.1 j) : Step M4)

theorem far_eq_walkTo (g : Link3D M4) : far g = walkTo g.1 [mgOf g] := far_eq_add g

set_option maxRecDepth 8000 in
theorem oth_far_eq_walkTo {g i : Link3D M4} (hi : i ∈ atS Finset.univ (far g)) :
    oth (far g) i = walkTo g.1 [mgOf g, miOf g i] := by
  have h1 := oth_eq_add hi
  have h2 : walkTo g.1 [mgOf g, miOf g i] = far g + disp (miOf g i) :=
    congrArg (fun x : Site3D M4 ↦ x + disp (miOf g i)) (far_eq_add g).symm
  rw [h2]
  exact h1

theorem hdesc_g (g : Link3D M4) :
    ((g, (mgOf g).2) : Step M4) = stepAt (walkTo g.1 []) (mgOf g) :=
  (stepAt_stepSrc ((g, false) : Step M4)).symm

set_option maxRecDepth 8000 in
theorem hdesc_i {g i : Link3D M4} (hi : i ∈ atS Finset.univ (far g)) :
    ((i, (miOf g i).2) : Step M4) = stepAt (walkTo g.1 [mgOf g]) (miOf g i) := by
  have h := stepAt_stepSrc ((i, stB (far g) i) : Step M4)
  have h1 : stepSrc ((i, stB (far g) i) : Step M4) = walkTo g.1 [mgOf g] :=
    (stepSrc_stepB hi).trans (far_eq_walkTo g)
  rw [h1] at h
  exact h.symm

set_option maxRecDepth 8000 in
theorem hdesc_j {g j : Link3D M4} (hj : j ∈ atS Finset.univ g.1) :
    ((j, (mjOf g j).2) : Step M4) = stepAt (walkTo g.1 []) (mjOf g j) := by
  have h := stepAt_stepSrc ((j, stB g.1 j) : Step M4)
  have h1 : stepSrc ((j, stB g.1 j) : Step M4) = walkTo g.1 [] := stepSrc_stepB hj
  rw [h1] at h
  exact h.symm

/-- The two special links of the family with `1` at `i`. -/
def sp2 (g i : Link3D M4) : Fin 2 → Link3D M4
  | 0 => g
  | 1 => i

/-- The three special links of the families with `X` at `i`. -/
def sp3 (g i j : Link3D M4) : Fin 3 → Link3D M4
  | 0 => g
  | 1 => i
  | 2 => j

/-- The description of the links `g`, `i` from the base of `g`. -/
def descA (mg mi : Move) : Fin 2 → List Move × Move
  | 0 => ([], mg)
  | 1 => ([mg], mi)

/-- The description of the links `g`, `i`, `j` from the base of `g`. -/
def descB (mg mi mj : Move) : Fin 3 → List Move × Move
  | 0 => ([], mg)
  | 1 => ([mg], mi)
  | 2 => ([], mj)

theorem sp2_injective {g i : Link3D M4} (hgi : g ≠ i) : Function.Injective (sp2 g i) := by
  intro s t h
  fin_cases s <;> fin_cases t
  · rfl
  · exact absurd h hgi
  · exact absurd h.symm hgi
  · rfl

theorem sp3_injective {g i j : Link3D M4} (hgi : g ≠ i) (hgj : g ≠ j) (hij : i ≠ j) :
    Function.Injective (sp3 g i j) := by
  intro s t h
  fin_cases s <;> fin_cases t
  · rfl
  · exact absurd h hgi
  · exact absurd h hgj
  · exact absurd h.symm hgi
  · rfl
  · exact absurd h hij
  · exact absurd h.symm hgj
  · exact absurd h.symm hij
  · rfl

set_option maxRecDepth 8000 in
theorem hdescA {g i : Link3D M4} (hi : i ∈ atS Finset.univ (far g)) (t : Fin 2) :
    ((sp2 g i t, (descA (mgOf g) (miOf g i) t).2.2) : Step M4) =
      stepAt (walkTo g.1 (descA (mgOf g) (miOf g i) t).1) (descA (mgOf g) (miOf g i) t).2 := by
  fin_cases t
  · exact hdesc_g g
  · exact hdesc_i hi

set_option maxRecDepth 8000 in
theorem hdescB {g i j : Link3D M4} (hi : i ∈ atS Finset.univ (far g))
    (hj : j ∈ atS Finset.univ g.1) (t : Fin 3) :
    ((sp3 g i j t, (descB (mgOf g) (miOf g i) (mjOf g j) t).2.2) : Step M4) =
      stepAt (walkTo g.1 (descB (mgOf g) (miOf g i) (mjOf g j) t).1)
        (descB (mgOf g) (miOf g i) (mjOf g j) t).2 := by
  fin_cases t
  · exact hdesc_g g
  · exact hdesc_i hi
  · exact hdesc_j hj

theorem farWalk_eq (g i : Link3D M4) :
    farWalk g i = [((i, !stB (far g) i) : Step M4), (g, true)] := rfl

/-- The member of a flag: `X` when it is on, `1` when it is off. -/
def flagP : Bool → ℝ[X]
  | true => X
  | false => 1

theorem flagP_true : flagP true = X := rfl

theorem flagP_false : flagP false = 1 := rfl

/-- The flags of the family with `1` at `i`. -/
def sgA : Fin 2 → Bool
  | 0 => true
  | 1 => false

/-- The flags of the family with `X` at `i` and `1` at `j`. -/
def sgBC : Fin 3 → Bool
  | 0 => true
  | 1 => true
  | 2 => false

/-- **A family with `X` or `1` at the special links by their flags and the weight cut at the
spin one at every other link is of the shape**, along a path of special links. -/
theorem shape_of_pointwise {ι : Type*} [Fintype ι] {β : ℝ} (b : ℝ) (hβ : 0 ≤ β)
    (sp : ι → Link3D M4) (σ : ι → Bool) (P : Link3D M4 → ℝ[X]) (q : List (Step M4))
    (hP : ∀ t, P (sp t) = flagP (σ t)) (hoff : ∀ e, (∀ t, e ≠ sp t) → P e = h2P β)
    (hq : ∀ s ∈ q, s.1 ∈ nonSea sp ∅) : Shape β b sp ∅ σ P q := by
  have h1' : Good (C (1 : ℝ)) 1 := good_const zero_le_one
  rw [C_1] at h1'
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun e he ↦ absurd he (Finset.notMem_empty e),
    fun e he ↦ ?_, fun e ↦ ?_⟩
  · rw [hP t, ht, flagP_true]
  · rw [hP t, ht, flagP_false]
  · have hne : ∀ t, e ≠ sp t := fun t h ↦ he (by
      rw [h]
      exact sp_mem_nonSea sp ∅ t)
    have hc : (q.map Prod.fst).count e = 0 := List.count_eq_zero.mpr fun hm ↦ by
      obtain ⟨s, hs, hse⟩ := List.mem_map.mp hm
      rw [← hse] at he
      exact he (hq s hs)
    rw [hoff e hne, hc, pow_zero, C_1, one_mul, sub_self]
    exact SNN.zero
  · by_cases h : ∃ t, e = sp t
    · obtain ⟨t, rfl⟩ := h
      cases hσ : σ t
      · rw [hP t, hσ, flagP_false]
        exact ⟨1, h1'⟩
      · rw [hP t, hσ, flagP_true]
        exact ⟨0, good_X⟩
    · rw [hoff e fun t ht ↦ h ⟨t, ht⟩]
      exact ⟨1, good_h2P hβ⟩

/-! ## Section 5. The three families -/

/-- The value of the two strands for the family with `1` at `i`. -/
def evA (mg mi : Move) : ℚ :=
  evQ (descA mg mi) 0 1 (!mi.2) [mg, mi] nuQ sgA 0 true

/-- The value of the two strands for the family with `X` at `i` and `1` at `j`. -/
def evBC (mg mi mj : Move) : ℚ :=
  evQ (descB mg mi mj) 0 1 (!mi.2) [mg, mi] nuQ sgBC 2 mj.2

/-- The value of the two strands for the family with `X` at `i` and at `j`. -/
def evBX (mg mi mj : Move) : ℚ :=
  evQ (descB mg mi mj) 0 1 (!mi.2) [mg, mi] 4 (fun _ ↦ true) 2 mj.2

set_option maxRecDepth 8000 in
/-- **THE FAMILY WITH `1` AT `i`.** -/
theorem half_sum_closSum_A {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) {i : Link3D M4} (hi : i ∈ (atS Finset.univ (far g)).erase g) (n : ℕ) :
    1 / 2 * ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ closSum n
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i 1)
            (oth (far g) i) g.1 (farWalk g i) j V) ≤
      famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
        ((evA (mgOf g) (miOf g i) : ℚ) : ℝ) := by
  have hβ : 0 ≤ β := by linarith
  have hi' := Finset.mem_of_mem_erase hi
  have hgi : g ≠ i := (Finset.ne_of_mem_erase hi).symm
  have hloop : far g ≠ g.1 := far_ne_of_two_le (fun _ ↦ by norm_num) g
  have hsp := sp2_injective hgi
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hM : ∀ a : Fin 3, 2 ∣ M4 a := fun _ ↦ ⟨2, rfl⟩
  have hq : ∀ s ∈ farWalk g i, s.1 ∈ nonSea (sp2 g i) ∅ := by
    intro s hs
    rw [farWalk_eq] at hs
    rcases List.mem_cons.mp hs with h | h
    · rw [h]
      exact sp_mem_nonSea (sp2 g i) ∅ 1
    · rw [List.mem_singleton.mp h]
      exact sp_mem_nonSea (sp2 g i) ∅ 0
  have hShape : Shape β (3267 / 10000) (sp2 g i) ∅ sgA
      (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i 1)
      (farWalk g i) := by
    refine shape_of_pointwise _ hβ _ _ _ _ (fun t ↦ ?_) (fun e he ↦ ?_) hq
    · fin_cases t
      · change Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i 1 g =
          flagP true
        rw [Function.update_of_ne hgi, Function.update_self, flagP_true]
      · change Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i 1 i =
          flagP false
        rw [Function.update_self, flagP_false]
    · have h0 : e ≠ g := he 0
      have h1 : e ≠ i := he 1
      rw [Function.update_of_ne h1, Function.update_of_ne h0]
  have hcount : ((farWalk g i).map Prod.fst).count i = 1 := by
    have h1 := count_append_step ([] : List (Step M4)) i i (!stB (far g) i)
    have h2 := count_append_step ([] ++ [((i, !stB (far g) i) : Step M4)]) g i true
    rw [ite_eq_left (rfl : i = i)] at h1
    rw [h1, ite_eq_right hgi.symm] at h2
    exact h2
  have h := half_sum_closSum_le_evQ hβ1 hβ2 g.1 (sp2 g i) hsp (descA (mgOf g) (miOf g i))
    (hdescA hi') 0 rfl 1 (!(miOf g i).2) [mgOf g, miOf g i]
    ((stepSrc_not_stepB (far g) i).trans (oth_far_eq_walkTo hi')) {i}
    (fun l hl ↦ by
      rw [Finset.mem_singleton.mp hl]
      exact sp_mem_nonSea (sp2 g i) ∅ 1)
    (ceiQ := nuQ) (by unfold nuQ; norm_num) (fun p ↦ (p.map Prod.fst).count i = 1)
    (fun p l d hp hl ↦ by
      have hne : i ≠ l := fun h ↦ hl (Finset.mem_singleton.mpr h.symm)
      change ((p ++ [(l, d)]).map Prod.fst).count i = 1
      rw [count_append_step, ite_eq_right hne, add_zero]
      exact hp)
    (fun p hp ↦ ceilOn_weaken hw0 (ceilOn_ceilOff hM hβ1 hβ2 p {i})
      ((ceilOff_le_nuC_of_count hp).trans (le_of_eq nuC_one_eq)))
    sgA
    (fun l hl t ht ↦ by
      have ht1 : t = 1 := hsp (ht.symm.trans (Finset.mem_singleton.mp hl))
      subst ht1
      rfl)
    _ (farWalk g i) hShape hcount 0 (far g) n
  have e1 : oth (far g) g = g.1 := oth_far hloop.symm
  have e2 : stB (far g) g = true := by
    unfold SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB
    exact ite_eq_right hloop.symm
  have e3 : walkTo g.1 [mgOf g, miOf g i] = oth (far g) i := (oth_far_eq_walkTo hi').symm
  have e4 : seaMul (3267 / 10000) (nonSea (sp2 g i) ∅) (farWalk g i) = 1 := seaMul_eq_one hq
  have h' : 1 / 2 * ∑ k ∈ (atS Finset.univ (oth (far g) g)).erase g,
        wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ closSum n
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i 1)
            (walkTo g.1 [mgOf g, miOf g i]) (oth (far g) g) (farWalk g i) k V) ≤
      seaMul (3267 / 10000) (nonSea (sp2 g i) ∅) (farWalk g i) *
        (famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
          ((evQ (descA (mgOf g) (miOf g i)) 0 1 (!(miOf g i).2) [mgOf g, miOf g i] nuQ
            sgA 0 (stB (far g) g) : ℚ) : ℝ)) := h
  rw [e1, e2, e3, e4, one_mul] at h'
  exact h'

/-- The links of the path of the families with `X` at `i` are special links. -/
theorem path_mem_sp3 (g i j : Link3D M4) :
    ∀ s ∈ farWalk g i ++ [((j, stB g.1 j) : Step M4)], s.1 ∈ nonSea (sp3 g i j) ∅ := by
  intro s hs
  rw [farWalk_eq] at hs
  rcases List.mem_append.mp hs with h | h
  · rcases List.mem_cons.mp h with h' | h'
    · rw [h']
      exact sp_mem_nonSea (sp3 g i j) ∅ 1
    · rw [List.mem_singleton.mp h']
      exact sp_mem_nonSea (sp3 g i j) ∅ 0
  · rw [List.mem_singleton.mp h]
    exact sp_mem_nonSea (sp3 g i j) ∅ 2

set_option maxRecDepth 8000 in
/-- **THE FAMILY WITH `X` AT `i` AND `1` AT `j`.** -/
theorem half_sum_closSum_BC {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) {i j : Link3D M4} (hi : i ∈ (atS Finset.univ (far g)).erase g)
    (hj : j ∈ (atS Finset.univ g.1).erase g) (hij : i ≠ j) (n : ℕ) :
    1 / 2 * ∑ k ∈ (atS Finset.univ (oth g.1 j)).erase j,
        wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ closSum n
            (Function.update
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j 1)
            (oth (far g) i) (oth g.1 j) (farWalk g i ++ [(j, stB g.1 j)]) k V) ≤
      famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
        ((evBC (mgOf g) (miOf g i) (mjOf g j) : ℚ) : ℝ) := by
  have hβ : 0 ≤ β := by linarith
  have hi' := Finset.mem_of_mem_erase hi
  have hj' := Finset.mem_of_mem_erase hj
  have hgi : g ≠ i := (Finset.ne_of_mem_erase hi).symm
  have hgj : g ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hsp := sp3_injective hgi hgj hij
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hM : ∀ a : Fin 3, 2 ∣ M4 a := fun _ ↦ ⟨2, rfl⟩
  have hq := path_mem_sp3 g i j
  have hShape : Shape β (3267 / 10000) (sp3 g i j) ∅ sgBC
      (Function.update
        (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j 1)
      (farWalk g i ++ [(j, stB g.1 j)]) := by
    refine shape_of_pointwise _ hβ _ _ _ _ (fun t ↦ ?_) (fun e he ↦ ?_) hq
    · fin_cases t
      · change Function.update
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j 1 g =
          flagP true
        rw [Function.update_of_ne hgj, Function.update_of_ne hgi, Function.update_self,
          flagP_true]
      · change Function.update
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j 1 i =
          flagP true
        rw [Function.update_of_ne hij, Function.update_self, flagP_true]
      · change Function.update
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j 1 j =
          flagP false
        rw [Function.update_self, flagP_false]
    · have h0 : e ≠ g := he 0
      have h1 : e ≠ i := he 1
      have h2 : e ≠ j := he 2
      rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h0]
  have hcount : ((farWalk g i ++ [((j, stB g.1 j) : Step M4)]).map Prod.fst).count j = 1 := by
    have h1 := count_append_step (farWalk g i) j j (stB g.1 j)
    have h2 := count_append_step ([] ++ [((i, !stB (far g) i) : Step M4)]) g j true
    have h3 := count_append_step ([] : List (Step M4)) i j (!stB (far g) i)
    rw [ite_eq_right hij.symm] at h3
    rw [h3, ite_eq_right hgj.symm] at h2
    have h4 : ((farWalk g i).map Prod.fst).count j = 0 := h2
    rw [h4, ite_eq_left (rfl : j = j)] at h1
    exact h1
  have h := half_sum_closSum_le_evQ hβ1 hβ2 g.1 (sp3 g i j) hsp
    (descB (mgOf g) (miOf g i) (mjOf g j)) (hdescB hi' hj') 0 rfl 1 (!(miOf g i).2)
    [mgOf g, miOf g i] ((stepSrc_not_stepB (far g) i).trans (oth_far_eq_walkTo hi')) {j}
    (fun l hl ↦ by
      rw [Finset.mem_singleton.mp hl]
      exact sp_mem_nonSea (sp3 g i j) ∅ 2)
    (ceiQ := nuQ) (by unfold nuQ; norm_num) (fun p ↦ (p.map Prod.fst).count j = 1)
    (fun p l d hp hl ↦ by
      have hne : j ≠ l := fun h ↦ hl (Finset.mem_singleton.mpr h.symm)
      change ((p ++ [(l, d)]).map Prod.fst).count j = 1
      rw [count_append_step, ite_eq_right hne, add_zero]
      exact hp)
    (fun p hp ↦ ceilOn_weaken hw0 (ceilOn_ceilOff hM hβ1 hβ2 p {j})
      ((ceilOff_le_nuC_of_count hp).trans (le_of_eq nuC_one_eq)))
    sgBC
    (fun l hl t ht ↦ by
      have ht2 : t = 2 := hsp (ht.symm.trans (Finset.mem_singleton.mp hl))
      subst ht2
      rfl)
    _ (farWalk g i ++ [(j, stB g.1 j)]) hShape hcount 2 g.1 n
  have e3 : walkTo g.1 [mgOf g, miOf g i] = oth (far g) i := (oth_far_eq_walkTo hi').symm
  have e4 : seaMul (3267 / 10000) (nonSea (sp3 g i j) ∅)
      (farWalk g i ++ [((j, stB g.1 j) : Step M4)]) = 1 := seaMul_eq_one hq
  have h' : 1 / 2 * ∑ k ∈ (atS Finset.univ (oth g.1 j)).erase j,
        wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ closSum n
            (Function.update
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j 1)
            (walkTo g.1 [mgOf g, miOf g i]) (oth g.1 j) (farWalk g i ++ [(j, stB g.1 j)])
            k V) ≤
      seaMul (3267 / 10000) (nonSea (sp3 g i j) ∅)
          (farWalk g i ++ [((j, stB g.1 j) : Step M4)]) *
        (famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
          ((evBC (mgOf g) (miOf g i) (mjOf g j) : ℚ) : ℝ)) := h
  rw [e3, e4, one_mul] at h'
  exact h'

set_option maxRecDepth 8000 in
/-- **THE FAMILY WITH `X` AT `i` AND AT `j`.** -/
theorem half_sum_closSum_BX {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) {i j : Link3D M4} (hi : i ∈ (atS Finset.univ (far g)).erase g)
    (hj : j ∈ (atS Finset.univ g.1).erase g) (hij : i ≠ j) (n : ℕ) :
    1 / 2 * ∑ k ∈ (atS Finset.univ (oth g.1 j)).erase j,
        wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ closSum n
            (Function.update
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j X)
            (oth (far g) i) (oth g.1 j) (farWalk g i ++ [(j, stB g.1 j)]) k V) ≤
      famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
        ((evBX (mgOf g) (miOf g i) (mjOf g j) : ℚ) : ℝ) := by
  have hβ : 0 ≤ β := by linarith
  have hi' := Finset.mem_of_mem_erase hi
  have hj' := Finset.mem_of_mem_erase hj
  have hgi : g ≠ i := (Finset.ne_of_mem_erase hi).symm
  have hgj : g ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hsp := sp3_injective hgi hgj hij
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hM : ∀ a : Fin 3, 2 ∣ M4 a := fun _ ↦ ⟨2, rfl⟩
  have hq := path_mem_sp3 g i j
  have hShape : Shape β (3267 / 10000) (sp3 g i j) ∅ (fun _ ↦ true)
      (Function.update
        (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j X)
      (farWalk g i ++ [(j, stB g.1 j)]) := by
    refine shape_of_pointwise _ hβ _ _ _ _ (fun t ↦ ?_) (fun e he ↦ ?_) hq
    · fin_cases t
      · change Function.update
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j X g =
          flagP true
        rw [Function.update_of_ne hgj, Function.update_of_ne hgi, Function.update_self,
          flagP_true]
      · change Function.update
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j X i =
          flagP true
        rw [Function.update_of_ne hij, Function.update_self, flagP_true]
      · change Function.update
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j X j =
          flagP true
        rw [Function.update_self, flagP_true]
    · have h0 : e ≠ g := he 0
      have h1 : e ≠ i := he 1
      have h2 : e ≠ j := he 2
      rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h0]
  have h4 : ((4 : ℚ) : ℝ) = 4 := by norm_num
  have h := half_sum_closSum_le_evQ hβ1 hβ2 g.1 (sp3 g i j) hsp
    (descB (mgOf g) (miOf g i) (mjOf g j)) (hdescB hi' hj') 0 rfl 1 (!(miOf g i).2)
    [mgOf g, miOf g i] ((stepSrc_not_stepB (far g) i).trans (oth_far_eq_walkTo hi')) ∅
    (fun l hl ↦ absurd hl (Finset.notMem_empty l)) (ceiQ := 4) (by norm_num)
    (fun _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
    (fun p _ ↦ ceilOn_weaken hw0 (ceilOn_ceilOff hM hβ1 hβ2 p ∅)
      ((ceilOff_le_four _ p).trans (le_of_eq h4.symm)))
    (fun _ ↦ true) (fun l hl ↦ absurd hl (Finset.notMem_empty l)) _
    (farWalk g i ++ [(j, stB g.1 j)]) hShape trivial 2 g.1 n
  have e3 : walkTo g.1 [mgOf g, miOf g i] = oth (far g) i := (oth_far_eq_walkTo hi').symm
  have e4 : seaMul (3267 / 10000) (nonSea (sp3 g i j) ∅)
      (farWalk g i ++ [((j, stB g.1 j) : Step M4)]) = 1 := seaMul_eq_one hq
  have h' : 1 / 2 * ∑ k ∈ (atS Finset.univ (oth g.1 j)).erase j,
        wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ closSum n
            (Function.update
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j X)
            (walkTo g.1 [mgOf g, miOf g i]) (oth g.1 j) (farWalk g i ++ [(j, stB g.1 j)])
            k V) ≤
      seaMul (3267 / 10000) (nonSea (sp3 g i j) ∅)
          (farWalk g i ++ [((j, stB g.1 j) : Step M4)]) *
        (famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
          ((evBX (mgOf g) (miOf g i) (mjOf g j) : ℚ) : ℝ)) := h
  rw [e3, e4, one_mul] at h'
  exact h'

end

end Aperanton.ValuesOfTheTwoStrandsOnTheSliceOfSideFour4D
