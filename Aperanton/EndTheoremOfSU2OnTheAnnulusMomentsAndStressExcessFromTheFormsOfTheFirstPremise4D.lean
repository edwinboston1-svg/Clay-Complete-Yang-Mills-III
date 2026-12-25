/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
import Aperanton.EndTheoremOfSU2FromOneColdBoxAboveAThresholdAndTheEndpointBoundsOfTheDoubledBox4D

/-!
# The end theorem of SU(2) on the annulus moments and the stress excess, from the forms of the
first premise

Namespace `Aperanton.EndTheoremOfSU2OnAnnulusMomentsFromFormsOfFirstPremise4D`.

## What it binds
The end theorem of SU(2) on the bundle that holds the second premise in the forms of root 2489,
`su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess` with
`CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp` (the moment bounds of the annulus mean, the
midpoint clause, the steps of the two-point function beyond the reach of its law, the excess of
the stress field at the large rungs); the forms of the first premise of the module
`EndTheoremOfSU2FromOneColdBoxAboveAThresholdAndTheEndpointBoundsOfTheDoubledBox4D`
(`su2_exists_coldSchedule_of_anchor_and_endpoint_bounds`); the hinge
`ColdSequenceWithSummableTwoLoopSteps`, `exists_cold_faithfulTwoLoopSchedule_of_coldSequence`,
`coldSequence_of_entry_and_oneSided_matching` (root 1235); `ColdSchedule`, `su2DefCarrier`.

## The statement it supplies
A cold two-loop schedule of the carrier of SU(2) exists from each entered form of the first
premise that asks less than a cold schedule, as a statement of its own with no second and no
third premise in it; and the end theorem of SU(2) on the bundle of root 2489 from the existence
of a cold schedule and from each of those forms.

## What it proves
* `su2_exists_coldSchedule_of_coldSequence`, `su2_exists_coldSchedule_of_oneSided_matching`,
  `su2_exists_coldSchedule_of_one_cold_box_and_endpoint_bounds`: a base side, a first coupling
  and corrections with `ColdSchedule` of the carrier of SU(2), from the hinge, from the
  one-sided matching on one orbit, and from one cold box at one coupling at or above the
  threshold with the two endpoint bounds.
* `su2_complete_of_exists_coldSchedule_annulus_orders_steps_and_stress_excess`: the three
  structures of the finish line from the existence of a cold schedule, with the bundle of root
  2489 and the tower statement at every cold two-loop schedule of the carrier.
* `su2_complete_of_coldSequence_annulus_orders_steps_and_stress_excess`,
  `su2_complete_of_oneSided_matching_annulus_orders_steps_and_stress_excess`,
  `su2_complete_of_anchor_endpoint_bounds_annulus_orders_steps_and_stress_excess`,
  `su2_complete_of_one_cold_box_endpoint_bounds_annulus_orders_steps_and_stress_excess`: the
  same from each form of the first premise.

## From which hypotheses
Each end theorem takes its form of the first premise, and the bundle of root 2489 and the tower
statement at every cold two-loop schedule of the carrier. No theorem of the library concludes
any of them.

## The controls
The first three statements have no hypothesis on the second and the third premise: a form of
the first premise alone gives the cold schedule. The end theorem from the existence of a cold
schedule is the end theorem of root 2489 with its schedule not chosen.

## The field it works towards
The hypothesis `hcs` of `su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess`
(root 2489), the first premise of the end theorem of SU(2) on the bundle whose members are the
forms of the second premise that are pursued: FROM the step on one orbit, or from one cold box
above the threshold with the endpoint bounds, which are hypotheses.

## The domain of the theorems
SU(2) with its defining carrier at Wilson's weight in four dimensions.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremOfSU2OnAnnulusMomentsFromFormsOfFirstPremise4D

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
open Aperanton.SimpleLieMatrixReduction4D (lastColdOf)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D (CompactWindowColdGainHyp)
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D (uvTwoLoopEntranceThreshold)
open Aperanton.OneColdBoxAnchor (compactWindowColdGainHyp_of_coldCoupling_ge)
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
  (ColdSequenceWithSummableTwoLoopSteps exists_cold_faithfulTwoLoopSchedule_of_coldSequence
    coldSequence_of_entry_and_oneSided_matching carrierTwoLoopStep)
open Aperanton.CompleteTheoryFromColdChainsOfTheHierarchyAtUnboundedCouplingsAndTheSandwich4D
  (su2DefCarrier)
open Aperanton.EndTheoremOfSU2FromOneColdBoxAndEndpointBounds4D
  (su2_exists_coldSchedule_of_anchor_and_endpoint_bounds)
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
  (CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp
    su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess)

noncomputable section

/-! ## Section 1. A cold schedule from each form of the first premise -/

/-- **A COLD TWO-LOOP SCHEDULE OF SU(2) FROM THE HINGE.** From a cold sequence with summable
two-loop steps of the carrier of SU(2): a base side, a first coupling and corrections with
`ColdSchedule`. -/
theorem su2_exists_coldSchedule_of_coldSequence {M₁ : ℕ}
    (hseq : ColdSequenceWithSummableTwoLoopSteps su2DefCarrier M₁) :
    ∃ (M : ℕ) (_ : NeZero M) (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e := by
  have hM₁ : 0 < M₁ := by
    obtain ⟨h, -⟩ := hseq
    exact h
  obtain ⟨m₀, β₀, δβ, h1, h2, h3, h4⟩ :=
    exists_cold_faithfulTwoLoopSchedule_of_coldSequence su2DefCarrier hseq
  have hne : NeZero (dyadicConfBase M₁ m₀) := ⟨(dyadicConfBase_pos hM₁ m₀).ne'⟩
  refine ⟨dyadicConfBase M₁ m₀, hne, β₀, δβ, ?_⟩
  unfold ColdSchedule
  exact ⟨h1, h2, h3, h4⟩

/-- **A COLD TWO-LOOP SCHEDULE OF SU(2) FROM THE ONE-SIDED MATCHING ON ONE ORBIT.** From one box
of the side `M₁` whose defect at a coupling `x₀` at or above the one-loop slope is under the bar
by `Δ`, and, along the orbit of `x₀` under the explicit two-loop step, the defect of the next
box at most the defect of this box plus a loss `δ k`, the partial sums of the losses at most
`Δ`: a base side, a first coupling and corrections with `ColdSchedule`. -/
theorem su2_exists_coldSchedule_of_oneSided_matching {M₁ : ℕ} (hM₁ : 0 < M₁) {x₀ Δ : ℝ}
    {δ : ℕ → ℝ} (hx₀ : faithfulOneLoopSlope su2DefCarrier ≤ x₀)
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hentry : swapDefect4D SU2Group su2DefCarrier.wilsonPlaq x₀ (dyadicConfBase M₁ 0) + Δ ≤
      1 / 80)
    (hmatch : ∀ k : ℕ,
      swapDefect4D SU2Group su2DefCarrier.wilsonPlaq
          ((carrierTwoLoopStep su2DefCarrier)^[k + 1] x₀) (dyadicConfBase M₁ (k + 1)) ≤
        swapDefect4D SU2Group su2DefCarrier.wilsonPlaq
          ((carrierTwoLoopStep su2DefCarrier)^[k] x₀) (dyadicConfBase M₁ k) + δ k) :
    ∃ (M : ℕ) (_ : NeZero M) (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e :=
  su2_exists_coldSchedule_of_coldSequence
    (coldSequence_of_entry_and_oneSided_matching su2DefCarrier hM₁ hx₀ hΔ hentry hmatch)

/-- **A COLD TWO-LOOP SCHEDULE OF SU(2) FROM ONE COLD BOX ABOVE THE THRESHOLD AND THE ENDPOINT
BOUNDS.** For one constant `C_rem`: from ONE box of a side `N₁ > 0` that is cold at ONE coupling
at or above the threshold `uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem`, and the two
endpoint bounds at every box whose last cold coupling is at or above the threshold: a base
side, a first coupling and corrections with `ColdSchedule`. -/
theorem su2_exists_coldSchedule_of_one_cold_box_and_endpoint_bounds {C_rem β : ℝ} {N₁ : ℕ}
    (hN₁ : 0 < N₁) (hβ : uvTwoLoopEntranceThreshold su2DefCarrier 2 C_rem ≤ β)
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
          β' (2 * N)) :
    ∃ (M : ℕ) (_ : NeZero M) (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e :=
  su2_exists_coldSchedule_of_anchor_and_endpoint_bounds
    (compactWindowColdGainHyp_of_coldCoupling_ge su2IsCompactConnectedSimpleLieGroup (241 / 2000)
      hβ ⟨N₁, hN₁, hbox⟩)
    hend

/-! ## Section 2. The end theorem on the bundle of root 2489 -/

/-- **THE END THEOREM OF SU(2) FROM THE EXISTENCE OF A COLD SCHEDULE.** From a base side, a
first coupling and corrections with `ColdSchedule` of the carrier of SU(2), and, at every cold
two-loop schedule of the carrier, the bundle of root 2489 (the moment bounds of the annulus
mean, the midpoint clause, the steps of the two-point function, the excess of the stress field
at the large rungs) and the tower statement, on the tori of any `K` with `m ≤ K m`: the
three structures of the finish line are inhabited. -/
theorem su2_complete_of_exists_coldSchedule_annulus_orders_steps_and_stress_excess {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf)
    (hex : ∃ (M : ℕ) (_ : NeZero M) (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) := by
  obtain ⟨M, hM, b, e, hcs⟩ := hex
  exact su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess hℓ hcs K hK
    (h2A M b e hcs) (hfb M b e hcs)

/-- **THE END THEOREM OF SU(2) FROM THE HINGE**, on the bundle of root 2489. -/
theorem su2_complete_of_coldSequence_annulus_orders_steps_and_stress_excess {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hseq : ColdSequenceWithSummableTwoLoopSteps su2DefCarrier M₁)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) :=
  su2_complete_of_exists_coldSchedule_annulus_orders_steps_and_stress_excess hℓ
    (su2_exists_coldSchedule_of_coldSequence hseq) K hK h2A hfb

/-- **THE END THEOREM OF SU(2) FROM THE ONE-SIDED MATCHING ON ONE ORBIT**, on the bundle of root
2489. No bound from above and no last cold coupling is asked. -/
theorem su2_complete_of_oneSided_matching_annulus_orders_steps_and_stress_excess {ℓ_conf : ℝ}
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
      CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) :=
  su2_complete_of_exists_coldSchedule_annulus_orders_steps_and_stress_excess hℓ
    (su2_exists_coldSchedule_of_oneSided_matching hM₁ hx₀ hΔ hentry hmatch) K hK h2A hfb

/-- **THE END THEOREM OF SU(2) FROM THE ANCHOR AND THE ENDPOINT BOUNDS**, on the bundle of root
2489, for one constant `C_rem`. -/
theorem su2_complete_of_anchor_endpoint_bounds_annulus_orders_steps_and_stress_excess
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {C_rem : ℝ}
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
      CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) :=
  su2_complete_of_exists_coldSchedule_annulus_orders_steps_and_stress_excess hℓ
    (su2_exists_coldSchedule_of_anchor_and_endpoint_bounds hcross hend) K hK h2A hfb

/-- **THE END THEOREM OF SU(2) FROM ONE COLD BOX ABOVE THE THRESHOLD AND THE ENDPOINT BOUNDS**,
on the bundle of root 2489, for one constant `C_rem`. -/
theorem su2_complete_of_one_cold_box_endpoint_bounds_annulus_orders_steps_and_stress_excess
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
      CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) :=
  su2_complete_of_exists_coldSchedule_annulus_orders_steps_and_stress_excess hℓ
    (su2_exists_coldSchedule_of_one_cold_box_and_endpoint_bounds hN₁ hβ hbox hend) K hK h2A hfb

end

end Aperanton.EndTheoremOfSU2OnAnnulusMomentsFromFormsOfFirstPremise4D
