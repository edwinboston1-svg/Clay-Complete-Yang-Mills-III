/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClosingTermsOfTheWalksOfABondOfSU2UnderTheMeanByAPotentialOfNumbers4D
import Aperanton.FirstRungOfSU2FromTheSpinOneAtOneLinkInTheSeaCutAtTheSpinOne4D

/-!
# The first rung of SU(2) from the closing terms of the walks of the spin one in the sea cut at
# the spin one

Namespace `Aperanton.FirstRungFromTheClosingTermsInTheSpinOneSea4D`.

`h2P β = 1 + c₁ X + c₂ S₂` is the weight of a link cut at the spin one (root 2225), with
`c₁ = 2 t`, `t` the level of the spin one half, and `c₂ = cJ β 2`.

* `degP_derivative_le`, `degP_X`, `degP_le_famDeg`, `famDeg_update_le`, `famDeg_start_le`: the
  measure of the family with `X` at a link and the derivative at another is at most twice the
  measure of the family plus two.
* `h2P_eq`, `good_h2P`: THE WEIGHT CUT AT THE SPIN ONE IS A MEMBER WITH NO TERM OF THE STEP
  STRAIGHT BACK (`Good (h2P β) 1` of root 2254), for `β ≥ 0`.
* `seaDepth β`: twice the measure of the sea plus two.
* `wmean_spin_one_sea_le_sum_closSum`: on the slice of side four, for `β ≥ 0` and every link `g`:
  `25` times the mean of `linkPP` with the spin one at `g` in the sea is at most twice the sum
  over the links `i ≠ g` at the far site of `g` and `j ≠ g` at its base of the means of the
  closing terms of the first strand (root 2258).
* `su2_first_rung_from_tenth_of_closing_sums`: THE STATEMENT. If for every `β` of the window
  `0.32956 ≤ β ≤ 0.32957` and every link `g` of the slice of side four

      c₂ · Σ_i Σ_j mean (closSum (seaDepth β) (X at g, (h2P)' at i) …  j)  ≤  S₂ · (the total),

  and the mean of the weight cut at the spin three less the weight cut at the spin one is at
  most `B₃` times the total, with `(192 · (2/25) · S₂ + 0.01139) / 2 + B₃ ≤ 0.0373`, then the
  first rung holds: the coupling one step after `1/10` is a cold coupling, and from a size on
  the swap defect at `1/10` is at most `1/700` and the step loses at most `1/700`.

THE FIELD IT SUPPLIES: the hypothesis (hA) of `su2_first_rung_from_tenth_of_spin_one_sea` (root
2225), from one bound for each link of the closing terms of the walks. With roots 2262 and 2263
that bound is a function for `potSum_le_of_superSolution`.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.FirstRungFromTheClosingTermsInTheSpinOneSea4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (continuous_weight)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.SplitOfTheTraceOfOneStep4D
open Aperanton.CutOfTheSpinsAboveThree4D
open Aperanton.TelescopedSplitOfTheCutLayer4D
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (no_double_link wmean_one_right)
open Aperanton.NumberOfTheExponentOnTheSliceOfSideFour4D (card_link_four)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.FirstRungFromTheLeadingTermAndTheWeightAfterIt4D
  (lead_family_eq integral_spatW_nonneg)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.StartOfTheLinesOfALink4D (PP_update_smul)
open Aperanton.FirstRungFromTheCutPartAtOneLink4D
open Aperanton.FirstRungFromTheSpinOneSea4D
open Aperanton.NetArrivalByTheClosingTermsOfItsWalks4D
open Aperanton.SpinOneByTheClosingTermsOfItsFirstStrand4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The measure of the family at the start of the first strand -/

/-- The derivative does not raise the measure of a member. -/
theorem degP_derivative_le (Q : ℝ[X]) : degP (derivative Q) ≤ degP Q := by
  by_cases h : derivative Q = 0
  · rw [h]
    unfold degP
    simp
  · exact (degP_derivative_lt h).le

theorem degP_X : degP (X : ℝ[X]) = 2 := by
  rw [degP_of_ne X_ne_zero, natDegree_X]

theorem degP_le_famDeg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (i : Link3D M) : degP (P i) ≤ famDeg P := by
  unfold famDeg
  exact Finset.single_le_sum (f := fun e ↦ degP (P e)) (fun e _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

/-- The measure of a family with one member changed. -/
theorem famDeg_update_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (i : Link3D M) (Q : ℝ[X]) : famDeg (Function.update P i Q) ≤ famDeg P + degP Q := by
  have e1 : famDeg (Function.update P i Q) =
      degP Q + ∑ e ∈ Finset.univ.erase i, degP (P e) := by
    unfold famDeg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun e he ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have e2 : famDeg P = degP (P i) + ∑ e ∈ Finset.univ.erase i, degP (P e) := by
    unfold famDeg
    exact (Finset.add_sum_erase Finset.univ (fun e ↦ degP (P e)) (Finset.mem_univ i)).symm
  omega

/-- The measure of the family with `X` at `g` and the derivative at `i`. -/
theorem famDeg_start_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (g i : Link3D M) :
    famDeg (Function.update (Function.update P g X) i (derivative (P i))) ≤
      2 * famDeg P + 2 := by
  have h1 := famDeg_update_le (Function.update P g X) i (derivative (P i))
  have h2 := famDeg_update_le P g X
  have h3 := degP_derivative_le (P i)
  have h4 := degP_le_famDeg P i
  rw [degP_X] at h2
  omega

/-! ## Section 2. The sea cut at the spin one -/

/-- The weight cut at the spin one, with its three coefficients. -/
theorem h2P_eq (β : ℝ) :
    h2P β = C 1 + C (2 * spinLevel 1 β) * X + C (cJ β 2) * sP 2 := by
  unfold h2P hP s2P
  rw [C_1]

/-- **The weight cut at the spin one is a member with no term of the step straight back.** -/
theorem good_h2P {β : ℝ} (hβ : 0 ≤ β) : Good (h2P β) 1 := by
  rw [h2P_eq]
  exact good_quadratic zero_le_one (mul_nonneg zero_le_two (spinLevel_nonneg 1 hβ))
    (cJ_nonneg 2 hβ)

/-- The depth of the closing terms in the sea: twice the measure of the sea plus two. -/
def seaDepth (β : ℝ) : ℕ := 2 * famDeg (fun _ : Link3D M4 ↦ h2P β) + 2

set_option maxRecDepth 8000 in
/-- **The spin one at a link of the slice of side four in the sea cut at the spin one, by the
closing terms of the walks of its first strand.** -/
theorem wmean_spin_one_sea_le_sum_closSum {β : ℝ} (hβ : 0 ≤ β) (g : Link3D M4) :
    25 * wmean (wilsonP χ β) (fun _ ↦ 1)
        (fun V ↦ linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (sP 2)) V) ≤
      2 * ∑ i ∈ (atS Finset.univ (far g)).erase g, ∑ j ∈ (atS Finset.univ g.1).erase g,
        wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦
          closSum (seaDepth β)
            (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
              (derivative (h2P β)))
            (oth (far g) i) g.1 (farWalk g i) j V) := by
  have hloop : ∀ e : Link3D M4, far e ≠ e.1 := far_ne_of_two_le fun _ ↦ by norm_num
  have hB : ∀ i ∈ (atS Finset.univ (far g)).erase g, ¬(i.1 = g.1 ∨ far i = g.1) := by
    intro i hi
    have hat := Finset.mem_of_mem_erase hi
    unfold atS at hat
    exact no_double_link (Finset.ne_of_mem_erase hi) (Finset.mem_filter.mp hat).2
  have hn : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      famDeg (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
        (derivative (h2P β))) ≤ seaDepth β := by
    intro i _
    unfold seaDepth
    exact famDeg_start_le (fun _ : Link3D M4 ↦ h2P β) g i
  have hG : ∀ e : Link3D M4, Good ((fun _ : Link3D M4 ↦ h2P β) e)
      ((fun _ : Link3D M4 ↦ (1 : ℝ)) e) := fun _ ↦ good_h2P hβ
  exact wmean_linkPP_spin_one_le_sum_closSum hloop (fun q ↦ continuous_wilsonP β q)
    (fun q x ↦ (wilsonP_pos β q x).le) continuous_const (fun _ ↦ zero_le_one)
    (fun _ : Link3D M4 ↦ h2P β) (fun _ ↦ 1) hG g hB (seaDepth β) hn

/-! ## Section 3. The first rung -/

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

/-- The spin one with its coefficient at a link of the sea, by the closing terms. -/
theorem integral_spin_one_sea_le {β : ℝ} (hβ : 0 ≤ β) {S₂ : ℝ} (g : Link3D M4)
    (hS : cJ β 2 * ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦
            closSum (seaDepth β)
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
                (derivative (h2P β)))
              (oth (far g) i) g.1 (farWalk g i) j V) ≤
      S₂ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
    ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) g (s2P β)) V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
      2 / 25 * S₂ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hc := cJ_nonneg 2 hβ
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
  have h1 := wmean_spin_one_sea_le_sum_closSum hβ g
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  rw [e1]
  nlinarith [h3, hS]

/-- **THE STATEMENT. The first rung of SU(2) from the closing terms of the walks of the spin one
in the sea cut at the spin one.** -/
theorem su2_first_rung_from_tenth_of_closing_sums {S₂ B₃ : ℝ}
    (hnum : (192 * (2 / 25 * S₂) + 1139 / 100000) / 2 + B₃ ≤ 373 / 10000)
    (hS : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 → ∀ g : Link3D M4,
      cJ β 2 * ∑ i ∈ (atS Finset.univ (far g)).erase g,
        ∑ j ∈ (atS Finset.univ g.1).erase g,
          wmean (wilsonP χ β) (fun _ ↦ 1) (fun V ↦
            closSum (seaDepth β)
              (Function.update (Function.update (fun _ : Link3D M4 ↦ h2P β) g X) i
                (derivative (h2P β)))
              (oth (far g) i) g.1 (farWalk g i) j V) ≤
        S₂ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4))
    (hB : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∫ V, (linkPP (fun _ : Link3D M4 ↦ wP β) V -
            linkPP (fun _ : Link3D M4 ↦ h2P β) V) *
          spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        B₃ * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) :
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
  su2_first_rung_from_tenth_of_spin_one_sea hnum (fun β hβ1 hβ2 ↦ by
    have hβ : 0 ≤ β := by linarith
    have hsum : ∑ e : Link3D M4,
          ∫ V, linkPP (Function.update (fun _ : Link3D M4 ↦ h2P β) e (s2P β)) V *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) ≤
        ∑ _e : Link3D M4, 2 / 25 * S₂ *
          ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
      Finset.sum_le_sum fun e _ ↦ integral_spin_one_sea_le hβ e (hS β hβ1 hβ2 e)
    have ecard : ∑ _e : Link3D M4, 2 / 25 * S₂ *
          ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) =
        192 * (2 / 25 * S₂) *
          ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
      rw [Finset.sum_const, Finset.card_univ, card_link_four, nsmul_eq_mul]
      push_cast
      ring
    rw [ecard] at hsum
    exact hsum) hB

end Rung

end

end Aperanton.FirstRungFromTheClosingTermsInTheSpinOneSea4D
