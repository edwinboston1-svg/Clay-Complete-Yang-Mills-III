/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SumOverTheTwoLinksOfTheValuesOfTheTwoStrandsOfTheSpinOneEvaluatedByTheKernel4D
import Aperanton.SpinOneOfAFamilyOfSU2ByTheNetArrivalsWithTheConstantFifteenAndTheFirstRungFromIt4D
import Aperanton.SpinOneHalfPartOfTheTraceOnTheSliceOfSideFourWithTheLinesAndTheCyclesOfTheLengthEight4D

/-!
# The first rung of SU(2) from the spins above one alone, by the two strands of the spin one
in its sea

Namespace `Aperanton.FirstRungFromTheSpinsAboveOne4D`.

On the slice of side four at the window `0.32956 ≤ β ≤ 0.32957`:

* `derivative_h2P_split`, `closSum_derivative_split`, `wmean_closSum_split`: the derivative of
  the weight cut at the spin one is `c₁ + 2 c₂ X`, and the closing terms of the walks with this
  member at a link are `c₁` times those with `1` plus `2 c₂` times those with `X` there.
* `link_far_ne_link_base`, `moveOf_stepB_inj`, `sum_links_le_sum_moves`: a link at the far end
  of `g` is not a link at its base; the links at a site are given by their moves from the site;
  a sum over the links at a site but one of a function of their moves that is not negative is at
  most the sum over the moves but one.
* `wmean_closSum_B_le`: the closing terms of the family with `X` at `i`, after the step along
  `j`, by the values `evBC`, `evBX` of the two strands.
* `sum_closSum_le_FI`: the sum over the links `j` of the closing terms of the first strand of
  the spin one at `g` that left along `i`, by the number `FI` of the moves of `g` and `i`.
* `sum_sum_closSum_le`: THE CLOSING SUMS BY THE MEAN OF THE SEA. The sum over the links `i` at
  the far end of `g` and `j` at its base of the means of the closing terms is at most
  `tauQ = 5753 / 100000` times the mean of the weight cut at the spin one.
* `integral_spin_one_le`, `mean_sea_le`: THE MEAN OF THE SEA. The integral against the weight of
  the slice of the weight cut at the spin one at every link is at most `13486 / 10000` times
  the total of the weight.
* `closing_sums_le_weight`: the hypothesis `hS` of
  `su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278) with `S₂ = 4103 / 1000000`.
* `su2_first_rung_from_tenth_of_spins_above_one`: THE STATEMENT. If on the window the integral
  against the weight of the slice of the weight cut at the spin three less the weight cut at
  the spin one is at most `53 / 10000` times the total of the weight, the coupling one step
  after `1 / 10` is a cold coupling, and from a size on the swap defect at `1 / 10` is at most
  `1 / 700` and the step loses at most `1 / 700`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `c₂ ≤ 0.052882`, `tauQ = 0.05753` (the kernel
evaluates the sum over the moves at `0.057528`), the mean of the sea at most `1.3486` of the
weight: `0.052882 × 0.05753 × 1.3486 = 0.0041028 ≤ 0.004103`; with it
`(192 × 0.004103 / 15 + 0.01139) / 2 = 0.0319542`, and `0.0373 − 0.0319542 = 0.0053458` is left
for the spins from three halves.

THE CONTROLS: the mean of the sea enters its own bound (the spin one at a link is bounded by
the closing sums, which are bounded by the mean of the sea): the coefficient
`(192 / 15) × 0.052882 × 0.05753 = 0.0389` is under `2`, so the bound closes; with `tauQ` above
`2.95` it would not.

THE FIELD IT WORKS TOWARDS: the first premise `ColdSchedule F M b e` of the end theorem (root
1594) at the first point of the orbit of `1 / 10` for SU(2): the statement still asked is the
hypothesis `hB` at `B₃ = 53 / 10000`.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.FirstRungFromTheSpinsAboveOne4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (no_double_link wmean_one_right
  oth_far_ne_oth_base lead_side_four_window_le oneLayerAll_eq_erase)
open Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D (card_link_four)
open Aperanton.SpinOneHalfTraceNumberWithTheLengthEight4D (halfLayer_side_four_window_le8)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.ClosedWalksOnTheTorus4D (Step Move opp stepSrc moveOf stepAt stepAt_stepSrc)
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D (stepSrc_stepB)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.FirstRungFromTheLeadingTermAndTheWeightAfterIt4D (lead_family_eq)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.StartOfTheLinesOfALink4D (PP_update_smul)
open Aperanton.FirstRungFromTheCutPartAtOneLink4D
open Aperanton.FirstRungFromTheSpinOneSea4D
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D
open Aperanton.FirstRungFromTheClosingTermsInTheSpinOneSea4D
open Aperanton.MeanAgainstACeilingWithSplitMembers4D
open Aperanton.NumbersOfThePhasesFromTables4D (closSum_update_add closSum_update_smul)
open Aperanton.SpinOneWithTheConstantFifteen4D
open Aperanton.ValuesOfTheTwoStrandsOnTheSliceOfSideFour4D
open Aperanton.SumOverTheTwoLinksEvaluatedByTheKernel4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The constants of the window -/

theorem c1_le {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    2 * spinLevel 1 β ≤ ((c1hiQ : ℚ) : ℝ) := by
  have h1 := Aperanton.PairCeilingsFourSix4D.level_one_window_le hβ hβ2
  have e : ((c1hiQ : ℚ) : ℝ) = 323764 / 1000000 := by
    unfold c1hiQ
    norm_num
  rw [e]
  linarith

theorem c1x2_le {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    2 * (2 * spinLevel 1 β) ≤ ((c1x2Q : ℚ) : ℝ) := by
  have h1 := Aperanton.PairCeilingsFourSix4D.level_one_window_le hβ hβ2
  have e : ((c1x2Q : ℚ) : ℝ) = 647528 / 1000000 := by
    unfold c1x2Q
    norm_num
  rw [e]
  linarith

theorem cJ_two_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    cJ β 2 ≤ 52882 / 1000000 := by
  have h3 := cJ_two_window_le hβ1 hβ2
  have e : (52882 : ℝ) / 10 ^ 6 = 52882 / 1000000 := by norm_num
  rw [e] at h3
  exact h3

theorem c22_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    cJ β 2 + cJ β 2 ≤ ((c22hiQ : ℚ) : ℝ) := by
  have h3 := cJ_two_le hβ1 hβ2
  have e : ((c22hiQ : ℚ) : ℝ) = 105764 / 1000000 := by
    unfold c22hiQ
    norm_num
  rw [e]
  linarith

theorem tau_cast : ((tauQ : ℚ) : ℝ) = 5753 / 100000 := by
  unfold tauQ
  norm_num

/-- A coefficient and a rational value, by a ceiling of the coefficient and the positive part
of the value. -/
theorem coef_max_le {c C : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C) (q : ℚ) :
    c * ((q : ℚ) : ℝ) ≤ C * ((max 0 q : ℚ) : ℝ) := by
  have h1 : ((q : ℚ) : ℝ) ≤ ((max 0 q : ℚ) : ℝ) := Rat.cast_le.mpr (le_max_right 0 q)
  have h0 : (0 : ℝ) ≤ ((max 0 q : ℚ) : ℝ) := Rat.cast_nonneg.mpr (le_max_left 0 q)
  exact (mul_le_mul_of_nonneg_left h1 hc).trans (mul_le_mul_of_nonneg_right hcC h0)

theorem pair_le_FB {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (mg mi mj : Move) :
    2 * spinLevel 1 β * ((evBC mg mi mj : ℚ) : ℝ) +
        (cJ β 2 + cJ β 2) * ((evBX mg mi mj : ℚ) : ℝ) ≤ ((FB mg mi mj : ℚ) : ℝ) := by
  have hβ : 0 ≤ β := by linarith
  rw [FB_cast]
  exact add_le_add
    (coef_max_le (mul_nonneg zero_le_two (spinLevel_nonneg 1 hβ)) (c1_le hβ hβ2) _)
    (coef_max_le (add_nonneg (cJ_nonneg 2 hβ) (cJ_nonneg 2 hβ)) (c22_le hβ1 hβ2) _)

/-! ## Section 2. The split of the derivative of the weight cut at the spin one -/

/-- The derivative of the weight cut at the spin one is `c₁ + 2 c₂ X`. -/
theorem derivative_h2P_split (β : ℝ) :
    derivative (h2P β) = C (2 * spinLevel 1 β) * 1 + C (cJ β 2 + cJ β 2) * X := by
  rw [h2P_eq, sP_two_eq, C_add]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
    derivative_one]
  ring

/-- The closing terms of the walks with the derivative of the weight cut at the spin one at a
link. -/
theorem closSum_derivative_split {β : ℝ} (V : Link3D M4 → SU2Group) (n : ℕ)
    (P : Link3D M4 → ℝ[X]) (l : Link3D M4) (a c : Site3D M4) (p : List (Step M4))
    (j : Link3D M4) :
    closSum n (Function.update P l (derivative (h2P β))) a c p j V =
      2 * spinLevel 1 β * closSum n (Function.update P l 1) a c p j V +
        (cJ β 2 + cJ β 2) * closSum n (Function.update P l X) a c p j V := by
  rw [derivative_h2P_split, closSum_update_add V l, closSum_update_smul V l,
    closSum_update_smul V l]

/-- The same under the mean of the slice. -/
theorem wmean_closSum_split {β : ℝ} (n : ℕ) (P : Link3D M4 → ℝ[X]) (l : Link3D M4)
    (a c : Site3D M4) (p : List (Step M4)) (j : Link3D M4) :
    wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ closSum n (Function.update P l (derivative (h2P β))) a c p j V) =
      2 * spinLevel 1 β * wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ closSum n (Function.update P l 1) a c p j V) +
        (cJ β 2 + cJ β 2) * wmean (wilsonP χ β) (fun _ ↦ 1)
          (fun V ↦ closSum n (Function.update P l X) a c p j V) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hΦ : Continuous fun _ : Link3D M4 → SU2Group ↦ (1 : ℝ) := continuous_const
  have hA : Continuous fun V : Link3D M4 → SU2Group ↦
      2 * spinLevel 1 β * closSum n (Function.update P l 1) a c p j V :=
    continuous_const.mul (continuous_closSum n (Function.update P l 1) a c p j)
  have hB : Continuous fun V : Link3D M4 → SU2Group ↦
      (cJ β 2 + cJ β 2) * closSum n (Function.update P l X) a c p j V :=
    continuous_const.mul (continuous_closSum n (Function.update P l X) a c p j)
  have e : (fun V : Link3D M4 → SU2Group ↦
        closSum n (Function.update P l (derivative (h2P β))) a c p j V) = fun V ↦
      2 * spinLevel 1 β * closSum n (Function.update P l 1) a c p j V +
        (cJ β 2 + cJ β 2) * closSum n (Function.update P l X) a c p j V :=
    funext fun V ↦ closSum_derivative_split V n P l a c p j
  rw [e, wmean_add hw hΦ hA hB]
  exact congrArg₂ (· + ·)
    (wmean_const_mul (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ closSum n (Function.update P l 1) a c p j V) (2 * spinLevel 1 β))
    (wmean_const_mul (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ closSum n (Function.update P l X) a c p j V) (cJ β 2 + cJ β 2))

/-! ## Section 3. The links at the two ends of `g` and their moves -/

set_option maxRecDepth 8000 in
/-- A link at the far end of `g` other than `g` is not a link at the base of `g`. -/
theorem link_far_ne_link_base (g : Link3D M4) {i j : Link3D M4}
    (hi : i ∈ (atS Finset.univ (far g)).erase g) (hj : j ∈ (atS Finset.univ g.1).erase g) :
    i ≠ j := by
  intro h
  have hat := Finset.mem_of_mem_erase hi
  have hat' := Finset.mem_of_mem_erase hj
  unfold atS at hat hat'
  have h1 := no_double_link (Finset.ne_of_mem_erase hi) (Finset.mem_filter.mp hat).2
  subst h
  exact h1 (Finset.mem_filter.mp hat').2

theorem stB_far_self (g : Link3D M4) : stB (far g) g = true := by
  have hloop : far g ≠ g.1 := far_ne_of_two_le (fun _ ↦ by norm_num) g
  unfold SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB
  exact ite_eq_right hloop.symm

theorem stB_base_self (g : Link3D M4) : stB g.1 g = false := by
  unfold SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB
  exact ite_eq_left rfl

theorem moveOf_far_self (g : Link3D M4) :
    moveOf ((g, stB (far g) g) : Step M4) = opp (mgOf g) :=
  (congrArg (fun b ↦ moveOf ((g, b) : Step M4)) (stB_far_self g)).trans rfl

theorem moveOf_base_self (g : Link3D M4) : moveOf ((g, stB g.1 g) : Step M4) = mgOf g :=
  (congrArg (fun b ↦ moveOf ((g, b) : Step M4)) (stB_base_self g)).trans rfl

set_option maxRecDepth 8000 in
theorem mem_atS_far_self (g : Link3D M4) : g ∈ atS Finset.univ (far g) := by
  unfold atS
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, Or.inr rfl⟩

set_option maxRecDepth 8000 in
theorem mem_atS_base_self (g : Link3D M4) : g ∈ atS Finset.univ g.1 := by
  unfold atS
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, Or.inl rfl⟩

set_option maxRecDepth 8000 in
/-- Two links at a site with the same move from the site are the same link. -/
theorem moveOf_stepB_inj {c : Site3D M4} {k k' : Link3D M4} (hk : k ∈ atS Finset.univ c)
    (hk' : k' ∈ atS Finset.univ c)
    (h : moveOf ((k, stB c k) : Step M4) = moveOf ((k', stB c k') : Step M4)) : k = k' := by
  have h1 := stepAt_stepSrc ((k, stB c k) : Step M4)
  have h2 := stepAt_stepSrc ((k', stB c k') : Step M4)
  rw [stepSrc_stepB hk] at h1
  rw [stepSrc_stepB hk', ← h, h1] at h2
  exact (Prod.mk.inj h2).1

set_option maxRecDepth 8000 in
/-- **A sum over the links at a site but one, by the sum over the moves but one.** -/
theorem sum_links_le_sum_moves (c : Site3D M4) {e₀ : Link3D M4}
    (he₀ : e₀ ∈ atS Finset.univ c) (f : Move → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ k ∈ (atS Finset.univ c).erase e₀, f (moveOf ((k, stB c k) : Step M4)) ≤
      ∑ m ∈ Finset.univ.erase (moveOf ((e₀, stB c e₀) : Step M4)), f m := by
  have hinj : ∀ k ∈ (atS Finset.univ c).erase e₀, ∀ k' ∈ (atS Finset.univ c).erase e₀,
      moveOf ((k, stB c k) : Step M4) = moveOf ((k', stB c k') : Step M4) → k = k' :=
    fun k hk k' hk' h ↦
      moveOf_stepB_inj (Finset.mem_of_mem_erase hk) (Finset.mem_of_mem_erase hk') h
  have himg : ∑ m ∈ ((atS Finset.univ c).erase e₀).image
        (fun k ↦ moveOf ((k, stB c k) : Step M4)), f m =
      ∑ k ∈ (atS Finset.univ c).erase e₀, f (moveOf ((k, stB c k) : Step M4)) :=
    Finset.sum_image hinj
  rw [← himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ hf m
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
  refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
  exact Finset.ne_of_mem_erase hk (moveOf_stepB_inj (Finset.mem_of_mem_erase hk) he₀ h)

/-! ## Section 4. The closing sums by the mean of the sea -/

set_option maxRecDepth 8000 in
/-- **The closing terms of the family with `X` at `i`, after the step along `j`.** -/
theorem wmean_closSum_B_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) {i j : Link3D M4} (hi : i ∈ (atS Finset.univ (far g)).erase g)
    (hj : j ∈ (atS Finset.univ g.1).erase g) (m : ℕ) :
    wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum (m + 1)
        (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X)
        (oth (far g) i) g.1 (farWalk g i) j V) ≤
      famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
        (2 * spinLevel 1 β * ((evBC (mgOf g) (miOf g i) (mjOf g j) : ℚ) : ℝ) +
          (cJ β 2 + cJ β 2) * ((evBX (mgOf g) (miOf g i) (mjOf g j) : ℚ) : ℝ)) := by
  have hβ : 0 ≤ β := by linarith
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hΦ : Continuous fun _ : Link3D M4 → SU2Group ↦ (1 : ℝ) := continuous_const
  have hi' := Finset.mem_of_mem_erase hi
  have hj' := Finset.mem_of_mem_erase hj
  have hjg : j ≠ g := Finset.ne_of_mem_erase hj
  have hij : i ≠ j := link_far_ne_link_base g hi hj
  have hne : oth g.1 j ≠ oth (far g) i := (oth_far_ne_oth_base g hi' hj').symm
  have hPj : Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X j =
      h2P β := by
    rw [Function.update_of_ne hij.symm, Function.update_of_ne hjg]
  have e : (fun V : Link3D M4 → SU2Group ↦ closSum (m + 1)
        (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X)
        (oth (far g) i) g.1 (farWalk g i) j V) = fun V ↦
      1 / 2 * ∑ k ∈ (atS Finset.univ (oth g.1 j)).erase j,
        closSum m
          (Function.update
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j
            (derivative (h2P β)))
          (oth (far g) i) (oth g.1 j) (farWalk g i ++ [(j, stB g.1 j)]) k V := by
    funext V
    rw [closSum, ite_eq_right hne, zero_add, hPj]
  have hws := wmean_sum hw hΦ ((atS Finset.univ (oth g.1 j)).erase j)
    (fun k V ↦ closSum m
      (Function.update
        (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j
        (derivative (h2P β)))
      (oth (far g) i) (oth g.1 j) (farWalk g i ++ [(j, stB g.1 j)]) k V)
    (fun k ↦ continuous_closSum m _ _ _ _ k)
  have hsum : ∑ k ∈ (atS Finset.univ (oth g.1 j)).erase j,
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum m
          (Function.update
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j
            (derivative (h2P β)))
          (oth (far g) i) (oth g.1 j) (farWalk g i ++ [(j, stB g.1 j)]) k V) =
      2 * spinLevel 1 β * ∑ k ∈ (atS Finset.univ (oth g.1 j)).erase j,
          wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum m
            (Function.update
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j 1)
            (oth (far g) i) (oth g.1 j) (farWalk g i ++ [(j, stB g.1 j)]) k V) +
        (cJ β 2 + cJ β 2) * ∑ k ∈ (atS Finset.univ (oth g.1 j)).erase j,
          wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum m
            (Function.update
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X) j X)
            (oth (far g) i) (oth g.1 j) (farWalk g i ++ [(j, stB g.1 j)]) k V) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ wmean_closSum_split m _ j _ _ _ k
  have hBC := half_sum_closSum_BC hβ1 hβ2 g hi hj hij m
  have hBX := half_sum_closSum_BX hβ1 hβ2 g hi hj hij m
  have hc1 : 0 ≤ 2 * spinLevel 1 β := mul_nonneg zero_le_two (spinLevel_nonneg 1 hβ)
  have hc2 : 0 ≤ cJ β 2 + cJ β 2 := add_nonneg (cJ_nonneg 2 hβ) (cJ_nonneg 2 hβ)
  have h1 := mul_le_mul_of_nonneg_left hBC hc1
  have h2 := mul_le_mul_of_nonneg_left hBX hc2
  rw [e, wmean_const_mul, hws, hsum]
  linarith

set_option maxRecDepth 8000 in
/-- **The sum over the links `j` of the closing terms of the first strand that left along
`i`.** -/
theorem sum_closSum_le_FI {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) {i : Link3D M4} (hi : i ∈ (atS Finset.univ (far g)).erase g) (m : ℕ) :
    ∑ j ∈ (atS Finset.univ g.1).erase g, wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦
        closSum (m + 1)
          (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
            (derivative (h2P β)))
          (oth (far g) i) g.1 (farWalk g i) j V) ≤
      famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
        ((FI (mgOf g) (miOf g i) : ℚ) : ℝ) := by
  have hβ : 0 ≤ β := by linarith
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hZ0 : 0 ≤ famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) :=
    famMean_nonneg hw0 fun _ ↦ snn_h2P hβ
  have hc1 : 0 ≤ 2 * spinLevel 1 β := mul_nonneg zero_le_two (spinLevel_nonneg 1 hβ)
  have hc2 : 0 ≤ cJ β 2 + cJ β 2 := add_nonneg (cJ_nonneg 2 hβ) (cJ_nonneg 2 hβ)
  have hsplit : ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum (m + 1)
          (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
            (derivative (h2P β)))
          (oth (far g) i) g.1 (farWalk g i) j V) =
      2 * spinLevel 1 β * ∑ j ∈ (atS Finset.univ g.1).erase g,
          wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum (m + 1)
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i 1)
            (oth (far g) i) g.1 (farWalk g i) j V) +
        (cJ β 2 + cJ β 2) * ∑ j ∈ (atS Finset.univ g.1).erase g,
          wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum (m + 1)
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X)
            (oth (far g) i) g.1 (farWalk g i) j V) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ wmean_closSum_split (m + 1) _ i _ _ _ j
  have hA := half_sum_closSum_A hβ1 hβ2 g hi (m + 1)
  have hFB0 : (0 : ℝ) ≤
      ∑ mj ∈ Finset.univ.erase (mgOf g), ((FB (mgOf g) (miOf g i) mj : ℚ) : ℝ) :=
    Finset.sum_nonneg fun mj _ ↦ Rat.cast_nonneg.mpr (FB_nonneg _ _ _)
  have hB : ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum (m + 1)
          (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X)
          (oth (far g) i) g.1 (farWalk g i) j V) ≤
      famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
        ∑ mj ∈ Finset.univ.erase (mgOf g), ((FB (mgOf g) (miOf g i) mj : ℚ) : ℝ) := by
    have h1 : ∑ j ∈ (atS Finset.univ g.1).erase g,
          wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦ closSum (m + 1)
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i X)
            (oth (far g) i) g.1 (farWalk g i) j V) ≤
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
            ((FB (mgOf g) (miOf g i) (mjOf g j) : ℚ) : ℝ) :=
      Finset.sum_le_sum fun j hj ↦ (wmean_closSum_B_le hβ1 hβ2 g hi hj m).trans
        (mul_le_mul_of_nonneg_left (pair_le_FB hβ1 hβ2 _ _ _) hZ0)
    have h2 : ∑ j ∈ (atS Finset.univ g.1).erase g,
          ((FB (mgOf g) (miOf g i) (mjOf g j) : ℚ) : ℝ) ≤
        ∑ mj ∈ Finset.univ.erase (mgOf g), ((FB (mgOf g) (miOf g i) mj : ℚ) : ℝ) := by
      have h := sum_links_le_sum_moves g.1 (mem_atS_base_self g)
        (fun mj ↦ ((FB (mgOf g) (miOf g i) mj : ℚ) : ℝ))
        fun mj ↦ Rat.cast_nonneg.mpr (FB_nonneg _ _ _)
      rw [moveOf_base_self] at h
      exact h
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hZ0)
  have ha1 := mul_le_mul_of_nonneg_left hA hc1
  have ha2 := mul_le_mul_of_nonneg_left
    (coef_max_le (mul_nonneg zero_le_two hc1) (c1x2_le hβ hβ2) (evA (mgOf g) (miOf g i))) hZ0
  have hb1 := mul_le_mul_of_nonneg_left hB hc2
  have hb2 := mul_le_mul_of_nonneg_right (c22_le hβ1 hβ2) (mul_nonneg hZ0 hFB0)
  rw [hsplit, FI_cast]
  linarith

set_option maxRecDepth 8000 in
/-- **THE CLOSING SUMS BY THE MEAN OF THE SEA.** -/
theorem sum_sum_closSum_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) :
    ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦
          closSum (seaDepth β)
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
              (derivative (h2P β)))
            (oth (far g) i) g.1 (farWalk g i) j V) ≤
      ((tauQ : ℚ) : ℝ) * famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) := by
  have hβ : 0 ≤ β := by linarith
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hZ0 : 0 ≤ famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) :=
    famMean_nonneg hw0 fun _ ↦ snn_h2P hβ
  have hN : seaDepth β = 2 * famDeg (fun _ : Link3D M4 ↦ h2P β) + 1 + 1 := rfl
  rw [hN]
  have h1 : ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦
          closSum (2 * famDeg (fun _ : Link3D M4 ↦ h2P β) + 1 + 1)
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
              (derivative (h2P β)))
            (oth (far g) i) g.1 (farWalk g i) j V) ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g,
        famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) *
          ((FI (mgOf g) (miOf g i) : ℚ) : ℝ) :=
    Finset.sum_le_sum fun i hi ↦ sum_closSum_le_FI hβ1 hβ2 g hi _
  have h2 : ∑ i ∈ (atS Finset.univ (far g)).erase g, ((FI (mgOf g) (miOf g i) : ℚ) : ℝ) ≤
      ∑ mi ∈ Finset.univ.erase (opp (mgOf g)), ((FI (mgOf g) mi : ℚ) : ℝ) := by
    have h := sum_links_le_sum_moves (far g) (mem_atS_far_self g)
      (fun mi ↦ ((FI (mgOf g) mi : ℚ) : ℝ)) fun mi ↦ Rat.cast_nonneg.mpr (FI_nonneg _ _)
    rw [moveOf_far_self] at h
    exact h
  have h3 : ∑ mi ∈ Finset.univ.erase (opp (mgOf g)), ((FI (mgOf g) mi : ℚ) : ℝ) ≤
      ((tauQ : ℚ) : ℝ) := by
    rw [← Rat.cast_sum]
    exact Rat.cast_le.mpr (total_le g.2)
  rw [← Finset.mul_sum] at h1
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hZ0
  linarith

/-! ## Section 5. The mean of the sea against the weight of the slice -/

set_option maxRecDepth 8000 in
/-- The spin one at a link of the sea, by the mean of the sea. -/
theorem integral_spin_one_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (g : Link3D M4) :
    ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (s2P β)) V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      1 / 15 * (52882 / 1000000 * ((tauQ : ℚ) : ℝ)) *
        famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) := by
  have hβ : 0 ≤ β := by linarith
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hZ0 : 0 ≤ famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) :=
    famMean_nonneg hw0 fun _ ↦ snn_h2P hβ
  have hc := cJ_nonneg 2 hβ
  have hτ0 : (0 : ℝ) ≤ ((tauQ : ℚ) : ℝ) := by
    rw [tau_cast]
    norm_num
  have e2 : (fun V : Link3D M4 → SU2Group ↦
      linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (s2P β)) V) = fun V ↦
      cJ β 2 * linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (sP 2)) V := by
    funext V
    unfold linkPP s2P
    exact PP_update_smul _ (fun e : Link3D M4 ↦ e.1) far V (Finset.mem_univ g) (cJ β 2) (sP 2)
  have e1 : ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (s2P β)) V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) =
      cJ β 2 * wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (sP 2)) V) := by
    rw [← wmean_one_right (wilsonP χ β)
      (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (s2P β)) V), e2]
    exact wmean_const_mul (wilsonP χ β) (fun _ ↦ 1)
      (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (sP 2)) V) (cJ β 2)
  have h1 := wmean_spin_one_sea_le_sum_closSum_fifteen hβ g
  have h2 := sum_sum_closSum_le hβ1 hβ2 g
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hc
  have h4 := mul_le_mul_of_nonneg_right (cJ_two_le hβ1 hβ2) (mul_nonneg hτ0 hZ0)
  rw [e1]
  linarith

set_option maxRecDepth 8000 in
/-- **THE MEAN OF THE SEA.** -/
theorem mean_sea_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) ≤
      13486 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hβ : 0 ≤ β := by linarith
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hS : Continuous fun V : Link3D M4 → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hZw0 : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    integral_nonneg fun V ↦ spatW_nonneg SU2Group hw0 V
  have eZ : famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) =
      ∫ V, linkPP (fun _ : Link3D M4 ↦ h2P β) V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) :=
    wmean_one_right (wilsonP χ β) (fun V ↦ linkPP (fun _ : Link3D M4 ↦ h2P β) V)
  have hD1 : Integrable (fun V : Link3D M4 → SU2Group ↦
      linkPP (fun _ : Link3D M4 ↦ h2P β) V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M4) :=
    integrable_of_continuous_slice ((continuous_linkPP _).mul hS)
  have hD2 : Integrable (fun V : Link3D M4 → SU2Group ↦
      linkPP (fun _ : Link3D M4 ↦ hP (spinLevel 1 β)) V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M4) :=
    integrable_of_continuous_slice ((continuous_linkPP _).mul hS)
  have esub : ∫ V, (linkPP (fun _ : Link3D M4 ↦ h2P β) V -
          linkPP (fun _ : Link3D M4 ↦ hP (spinLevel 1 β)) V) *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) =
      famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) -
        ∫ V, linkPP (fun _ : Link3D M4 ↦ hP (spinLevel 1 β)) V *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
    rw [eZ, ← integral_sub hD1 hD2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (linkPP (fun _ : Link3D M4 ↦ h2P β) V -
          linkPP (fun _ : Link3D M4 ↦ hP (spinLevel 1 β)) V) *
        spatW SU2Group (wilsonP χ β) V =
      linkPP (fun _ : Link3D M4 ↦ h2P β) V * spatW SU2Group (wilsonP χ β) V -
        linkPP (fun _ : Link3D M4 ↦ hP (spinLevel 1 β)) V * spatW SU2Group (wilsonP χ β) V
    ring
  have h2 := two_mul_integral_spin_one_sub_le (M := M4) hβ
  rw [lead_family_eq β, esub] at h2
  have hlead := lead_side_four_window_le hβ1 hβ2
  simp only [oneLayerAll_eq_erase] at hlead
  have hhalf := halfLayer_side_four_window_le8 hβ1 hβ2
  simp only [halfLayer_eq_linkPP] at hhalf
  have hsum : ∑ e : Link3D M4,
        ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (s2P β)) V *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      192 * (1 / 15 * (52882 / 1000000 * ((tauQ : ℚ) : ℝ)) *
        famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β)) := by
    have h := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (Link3D M4))) ↦
      integral_spin_one_le hβ1 hβ2 e
    rw [Finset.sum_const, Finset.card_univ, card_link_four, nsmul_eq_mul] at h
    push_cast at h
    exact h
  rw [tau_cast] at hsum
  linarith

/-! ## Section 6. The hypothesis on the closing sums, and the first rung -/

set_option maxRecDepth 8000 in
/-- **The closing sums of the spin one against the weight of the slice**: the hypothesis `hS`
of root 2278 with `S₂ = 4103 / 1000000`. -/
theorem closing_sums_le_weight {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) (g : Link3D M4) :
    cJ β 2 * ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦
            closSum (seaDepth β)
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
                (derivative (h2P β)))
              (oth (far g) i) g.1 (farWalk g i) j V) ≤
      4103 / 1000000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hβ : 0 ≤ β := by linarith
  have hw0 : ∀ q x, 0 ≤ wilsonP χ β q x := fun q x ↦ (wilsonP_pos β q x).le
  have hZ0 : 0 ≤ famMean (wilsonP χ β) (fun _ : Link3D M4 ↦ h2P β) :=
    famMean_nonneg hw0 fun _ ↦ snn_h2P hβ
  have hc := cJ_nonneg 2 hβ
  have h1 := sum_sum_closSum_le hβ1 hβ2 g
  have h2 := mean_sea_le hβ1 hβ2
  rw [tau_cast] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  have h4 := mul_le_mul_of_nonneg_right (cJ_two_le hβ1 hβ2)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5753 / 100000) hZ0)
  linarith

section Rung

open Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung

/-- **THE STATEMENT. The first rung of SU(2) from the spins above one alone.** If on the window
`0.32956 ≤ β ≤ 0.32957` the integral against the weight of the slice of side four of the weight
cut at the spin three less the weight cut at the spin one is at most `53 / 10000` times the
total of the weight, then the coupling one step after `1 / 10` is a cold coupling, and from a
size on the swap defect at `1 / 10` is at most `1 / 700` and the step loses at most `1 / 700`. -/
theorem su2_first_rung_from_tenth_of_spins_above_one
    (hB : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, (linkPP (fun _ : Link3D M4 ↦ wP β) V -
            linkPP (fun _ : Link3D M4 ↦ h2P β) V) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        53 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 :=
  su2_first_rung_from_tenth_of_closing_sums_fifteen (S₂ := 4103 / 1000000) (B₃ := 53 / 10000)
    (by norm_num) (fun _ hβ1 hβ2 g ↦ closing_sums_le_weight hβ1 hβ2 g) hB

end Rung

end

end Aperanton.FirstRungFromTheSpinsAboveOne4D
