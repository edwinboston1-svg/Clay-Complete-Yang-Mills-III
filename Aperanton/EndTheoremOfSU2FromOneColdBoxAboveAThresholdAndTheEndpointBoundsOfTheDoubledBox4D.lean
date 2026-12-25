/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremOfSU2WithTheStepsOfItsTwoPointFunctionAndTwoLimitsOfItsStressField4D
import Aperanton.CompleteTheoryFromColdChainsOfTheHierarchyAtUnboundedCouplingsAndTheSandwich4D
import Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
import Aperanton.OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D

/-!
# The end theorem of SU(2) from one cold box above a threshold and the endpoint bounds of the
doubled box

Namespace `Aperanton.EndTheoremOfSU2FromOneColdBoxAndEndpointBounds4D`.

## What it binds
The end theorem of SU(2) on the newest bundle of the second premise,
`su2_complete_of_cold_schedule_split_steps_and_two_stress_limits` with
`CoverSplitVarianceStepsAndTwoStressLimitsLayer2AHyp` (root 2472); the hinge
`ColdSequenceWithSummableTwoLoopSteps` with `exists_cold_faithfulTwoLoopSchedule_of_coldSequence`,
`coldSequence_of_entry_and_oneSided_matching` and `carrierTwoLoopStep` (root 1235); the weld on
the endpoint form `su2_twoStage_241_endpoint_unboundedCold_hasymp_and_clayComplete4D` (root 955)
with `faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold` (root 674); the free landing
`CompactWindowColdGainHyp` with `compactWindowColdGainHyp_of_coldCoupling_ge` (root 1283); the
threshold `uvTwoLoopEntranceThreshold`; `lastColdOf`, `dyadicLastColdSchedule`, `ColdSchedule`,
`su2DefCarrier` (root 2444).

## The statement it supplies
The first premise of the end theorem of SU(2), `ColdSchedule`, is taken in its entered forms
that ask the least. From each of the following, with the bundle of root 2472 and the tower
statement asked at every cold two-loop schedule of the carrier, the three structures of the
finish line are inhabited:

* the hinge: a cold sequence with summable two-loop steps;
* the one-sided matching on one orbit: an entry box under the bar by `Δ` at a coupling at or
  above the one-loop slope, and, along its orbit under the explicit two-loop step, the defect of
  the next box at most the defect of this box plus a loss, the partial sums of the losses at
  most `Δ`. No bound from above and no last cold coupling is asked;
* the anchor and the endpoint bounds, for one constant `C_rem`: the free landing from `241/2000`
  to the threshold `uvTwoLoopEntranceThreshold F 2 C_rem`, and at every box whose last cold
  coupling `b` is at or above the threshold: the doubled box is cold at
  `b + Δ₂ b - C_rem / b²` and is not cold above `b + Δ₂ b + C_rem / b²`;
* one cold box at one coupling at or above that threshold, and the same endpoint bounds.

## What it proves
* `one_le_uvTwoLoopEntranceThreshold`: the threshold is at least one, for every carrier, every
  dimension and every constant.
* `su2_complete_of_coldSequence_split_steps_and_two_stress_limits`: the end theorem from the
  hinge.
* `su2_complete_of_oneSided_matching_split_steps_and_two_stress_limits`: the end theorem from
  the one-sided matching on one orbit.
* `su2_exists_coldSchedule_of_anchor_and_endpoint_bounds`: a cold two-loop schedule of the
  carrier of SU(2) from the anchor and the endpoint bounds.
* `su2_complete_of_anchor_endpoint_bounds_split_steps_and_two_stress_limits`: the end theorem
  from the anchor and the endpoint bounds.
* `su2_complete_of_one_cold_box_endpoint_bounds_split_steps_and_two_stress_limits`: the end
  theorem from one cold box above the threshold and the endpoint bounds.

## From which hypotheses
Each end theorem takes its form of the first premise, the bundle of root 2472 at every cold
two-loop schedule of the carrier, and the tower statement at every such schedule. No theorem of
the library concludes any of them. The cold schedule that a form of the first premise gives is
not chosen (its base and its corrections come out of the proof), so the second and the third
premise are asked at every cold schedule.

## The controls
The sandwich by cold tilts of root 942 at slack zero is the statement that the tilted defect
falls along the whole tilt (root 955); the endpoint bounds ask the two ends of the tilt alone,
and the one-sided matching asks one end on one orbit. With the entry box at the bar itself
(`Δ = 0` and no loss) the one-sided matching is the statement that every box of the orbit is
cold. The threshold is at least one whatever the constant, so the proved window of SU(2), which
ends below one, does not hold the anchor.

## The field it works towards
The hypothesis `hcs` of the end theorem of root 2472: the first premise of the end theorem of
SU(2), in the form that a proof of the step on one orbit, or of the anchor with the endpoint
bounds, enters.

## The domain of the theorems
SU(2) with its defining carrier at Wilson's weight in four dimensions; the lemma on the
threshold holds for every carrier.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremOfSU2FromOneColdBoxAndEndpointBounds4D

open Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.SignedWilsonIntervals4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.SimpleLieMatrixReduction4D (lastColdOf coldAtOf lastColdOf_mem)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D (CompactWindowColdGainHyp)
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D (uvTwoLoopEntranceThreshold)
open Aperanton.OneColdBoxAnchor (compactWindowColdGainHyp_of_coldCoupling_ge)
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
  (faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold)
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
  (su2_twoStage_241_endpoint_unboundedCold_hasymp_and_clayComplete4D)
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
  (ColdSequenceWithSummableTwoLoopSteps exists_cold_faithfulTwoLoopSchedule_of_coldSequence
    coldSequence_of_entry_and_oneSided_matching carrierTwoLoopStep)
open Aperanton.CompleteTheoryFromColdChainsOfTheHierarchyAtUnboundedCouplingsAndTheSandwich4D
  (su2DefCarrier)
open Aperanton.EndTheoremOfSU2WithTheStepsOfItsTwoPointFunctionAndTwoLimitsOfItsStressField4D
  (CoverSplitVarianceStepsAndTwoStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_two_stress_limits)

noncomputable section

/-! ## Section 1. The threshold -/

/-- **The entrance threshold of the two-loop range is at least one**, for every carrier, every
dimension and every constant. -/
theorem one_le_uvTwoLoopEntranceThreshold {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (d_rep : ℕ) (C_rem : ℝ) :
    1 ≤ uvTwoLoopEntranceThreshold F d_rep C_rem := by
  have h := Real.sqrt_nonneg (2 * max C_rem 0 / (faithfulOneLoopSlope F * Real.log 2))
  simp only [uvTwoLoopEntranceThreshold]
  refine le_max_of_le_right (le_max_of_le_right ?_)
  linarith only [h]

/-! ## Section 2. The end theorem from the hinge and from the one-sided matching -/

/-- **THE END THEOREM OF SU(2) FROM THE HINGE.** From a cold sequence with summable two-loop
steps of the carrier of SU(2) and, at every cold two-loop schedule of the carrier, the bundle of
root 2472 and the tower statement, on the tori of any `K` with `m ≤ K m`: the three structures
of the finish line are inhabited. -/
theorem su2_complete_of_coldSequence_split_steps_and_two_stress_limits {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hseq : ColdSequenceWithSummableTwoLoopSteps su2DefCarrier M₁)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      CoverSplitVarianceStepsAndTwoStressLimitsLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) := by
  have hM₁ : 0 < M₁ := by
    obtain ⟨h, -⟩ := hseq
    exact h
  obtain ⟨m₀, β₀, δβ, h1, h2, h3, h4⟩ :=
    exists_cold_faithfulTwoLoopSchedule_of_coldSequence su2DefCarrier hseq
  have hne : NeZero (dyadicConfBase M₁ m₀) := ⟨(dyadicConfBase_pos hM₁ m₀).ne'⟩
  have hcs : ColdSchedule su2DefCarrier (dyadicConfBase M₁ m₀) β₀ δβ := by
    unfold ColdSchedule
    exact ⟨h1, h2, h3, h4⟩
  exact su2_complete_of_cold_schedule_split_steps_and_two_stress_limits hℓ hcs K hK
    (h2A (dyadicConfBase M₁ m₀) β₀ δβ hcs) (hfb (dyadicConfBase M₁ m₀) β₀ δβ hcs)

/-- **THE END THEOREM OF SU(2) FROM THE ONE-SIDED MATCHING ON ONE ORBIT.** From one box of the
side `M₁` whose defect at a coupling `x₀` at or above the one-loop slope is under the bar by
`Δ`, and, along the orbit of `x₀` under the explicit two-loop step, the defect of the next box
at most the defect of this box plus a loss `δ k`, the partial sums of the losses at most `Δ`;
with the bundle of root 2472 and the tower statement at every cold two-loop schedule of the
carrier, on the tori of any `K` with `m ≤ K m`: the three structures of the finish line are
inhabited. -/
theorem su2_complete_of_oneSided_matching_split_steps_and_two_stress_limits {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hM₁ : 0 < M₁) {x₀ Δ : ℝ} {δ : ℕ → ℝ}
    (hx₀ : faithfulOneLoopSlope su2DefCarrier ≤ x₀)
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hentry : swapDefect4D SU2Group su2DefCarrier.wilsonPlaq x₀ (dyadicConfBase M₁ 0) + Δ ≤
      1 / 80)
    (hmatch : ∀ k : ℕ,
      swapDefect4D SU2Group su2DefCarrier.wilsonPlaq
          ((carrierTwoLoopStep su2DefCarrier)^[k + 1] x₀) (dyadicConfBase M₁ (k + 1)) ≤
        swapDefect4D SU2Group su2DefCarrier.wilsonPlaq
          ((carrierTwoLoopStep su2DefCarrier)^[k] x₀) (dyadicConfBase M₁ k) + δ k)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      CoverSplitVarianceStepsAndTwoStressLimitsLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) :=
  su2_complete_of_coldSequence_split_steps_and_two_stress_limits hℓ
    (coldSequence_of_entry_and_oneSided_matching su2DefCarrier hM₁ hx₀ hΔ hentry hmatch)
    K hK h2A hfb

/-! ## Section 3. The end theorem from the anchor and the endpoint bounds -/

/-- **A COLD TWO-LOOP SCHEDULE OF SU(2) FROM THE ANCHOR AND THE ENDPOINT BOUNDS.** For one
constant `C_rem`: from the free landing from `241/2000` to the threshold
`uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem`, and the two endpoint bounds at every box
whose last cold coupling `b` is at or above the threshold (the doubled box is cold at
`b + Δ₂ - C_rem / b²` and is not cold above `b + Δ₂ + C_rem / b²`): a base side, a first
coupling and corrections with `ColdSchedule` of the carrier of SU(2). -/
theorem su2_exists_coldSchedule_of_anchor_and_endpoint_bounds {C_rem : ℝ}
    (hcross : CompactWindowColdGainHyp su2IsCompactConnectedSimpleLieGroup (241 / 2000)
      (uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem))
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N →
      let b := lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N
      let Δ₂ := caswellJonesDyadicIncrement su2DefCarrier b
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β' (2 * N)) :
    ∃ (M : ℕ) (_ : NeZero M) (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e := by
  have hall := su2_twoStage_241_endpoint_unboundedCold_hasymp_and_clayComplete4D su2DefCarrier
    rfl rfl (ℓ_conf := 1) one_pos hcross hend
  dsimp only at hall
  obtain ⟨M₀, _, hM₀, -, -, -, ⟨Λ, ⟨hΛ, hasymp⟩, -⟩, -⟩ := hall
  have hcold : ∀ᶠ m in atTop,
      swapDefect4D SU2Group su2DefCarrier.wilsonPlaq
        (dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup M₀ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80 := by
    refine Filter.Eventually.of_forall fun m ↦ ?_
    have hmem := lastColdOf_mem SU2Group su2IsCompactConnectedSimpleLieGroup
      (dyadicConfBase_pos hM₀ m)
    exact hmem
  obtain ⟨m₀, β₀, δβ, h1, h2, h3, -, -, h6⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold su2DefCarrier (ℓ_conf := 1) one_pos hM₀ hΛ
      (dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup M₀) hasymp hcold
  have hne : NeZero (dyadicConfBase M₀ m₀) := ⟨(dyadicConfBase_pos hM₀ m₀).ne'⟩
  refine ⟨dyadicConfBase M₀ m₀, hne, β₀, δβ, ?_⟩
  unfold ColdSchedule
  exact ⟨h1, h2, h3, h6⟩

/-- **THE END THEOREM OF SU(2) FROM THE ANCHOR AND THE ENDPOINT BOUNDS.** For one constant
`C_rem`: from the free landing from `241/2000` to the threshold, the two endpoint bounds at
every box whose last cold coupling is at or above the threshold, and, at every cold two-loop
schedule of the carrier, the bundle of root 2472 and the tower statement, on the tori of any `K`
with `m ≤ K m`: the three structures of the finish line are inhabited. -/
theorem su2_complete_of_anchor_endpoint_bounds_split_steps_and_two_stress_limits {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {C_rem : ℝ}
    (hcross : CompactWindowColdGainHyp su2IsCompactConnectedSimpleLieGroup (241 / 2000)
      (uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem))
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N →
      let b := lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N
      let Δ₂ := caswellJonesDyadicIncrement su2DefCarrier b
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β' (2 * N))
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      CoverSplitVarianceStepsAndTwoStressLimitsLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) := by
  obtain ⟨M, hM, b, e, hcs⟩ := su2_exists_coldSchedule_of_anchor_and_endpoint_bounds hcross hend
  exact su2_complete_of_cold_schedule_split_steps_and_two_stress_limits hℓ hcs K hK
    (h2A M b e hcs) (hfb M b e hcs)

/-- **THE END THEOREM OF SU(2) FROM ONE COLD BOX ABOVE THE THRESHOLD AND THE ENDPOINT BOUNDS.**
For one constant `C_rem`: from ONE box of a side `N > 0` that is cold at ONE coupling at or above
the threshold `uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem`, the two endpoint bounds at
every box whose last cold coupling is at or above the threshold, and, at every cold two-loop
schedule of the carrier, the bundle of root 2472 and the tower statement, on the tori of any `K`
with `m ≤ K m`: the three structures of the finish line are inhabited. -/
theorem su2_complete_of_one_cold_box_endpoint_bounds_split_steps_and_two_stress_limits
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {C_rem β : ℝ} {N₁ : ℕ} (hN₁ : 0 < N₁)
    (hβ : uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem ≤ β)
    (hbox : swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N₁ ≤
      1 / 80)
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N →
      let b := lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N
      let Δ₂ := caswellJonesDyadicIncrement su2DefCarrier b
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          β' (2 * N))
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      CoverSplitVarianceStepsAndTwoStressLimitsLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) :=
  su2_complete_of_anchor_endpoint_bounds_split_steps_and_two_stress_limits hℓ
    (compactWindowColdGainHyp_of_coldCoupling_ge su2IsCompactConnectedSimpleLieGroup (241 / 2000)
      hβ ⟨N₁, hN₁, hbox⟩)
    hend K hK h2A hfb

end

end Aperanton.EndTheoremOfSU2FromOneColdBoxAndEndpointBounds4D
