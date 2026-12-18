/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D

/-!
# The cold side of every stage of the walk along a schedule, and the step asked at one box at
  each stage

Namespace
`Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D`.

The walk at a depth along one schedule of couplings `b 0, b 1, b 2, …` passes from a cold box at
`b k` to a cold box at `b (k + 1)`. Here the side of the cold box of every stage is a number:
with a base side `M₀` and a depth `J k` that is a function of the stage,

`stageSide J M₀ 0 = M₀`,
`stageSide J M₀ (k + 1) = 16 · (2 · (2 · (2 ^ J k · (32 · stageSide J M₀ k))))`,

that is `stageSide J M₀ k = M₀ · 2048 ^ k · 2 ^ (J 0 + ⋯ + J (k - 1))`. The step is asked at ONE
box at each stage: with `K_k = 2 ^ J k · (32 · stageSide J M₀ k)`, the boxes of the sides `K_k` and
`2 K_k` at `b k` at most `deepBar (J k)` and `deepBar (J k + 1)` give the box of the side `4 K_k` at
`b (k + 1)` at most `1 / 45`.

* `stageSide`, `stageSide_zero`, `stageSide_succ`, `stageSide_succ_eq`, `stageSide_eq`,
  `le_stageSide`, `stageSide_le_of_depth_le`, `stageSide_le_two_pow`: the sides, their closed
  form, and the growth: where `J i ≤ Jbar` for `i < k`,
  `stageSide J M₀ k ≤ M₀ · 2 ^ ((11 + Jbar) k)`.
* `swapDefect4D_stageSide_le`, `swapDefect4D_le_of_thirtytwo_stageSide_le`,
  `unboundedCold_of_step_at_the_stage_sides`: for a gauge carrier, the box of the side
  `stageSide J M₀ k` at `b k` is at most `1 / 80` at every stage, every side
  `≥ 32 · stageSide J M₀ k` is at most `1 / 700` there, and cold boxes exist at unbounded
  couplings where the schedule is unbounded above.
* `simple_swapDefect4D_stageSide_le`, `simple_exists_cold_side_le_two_pow`,
  `simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides`: every compact connected
  simple Lie group at the base side `13728`, with the three conclusions.
* `simple_gap_along_lastCold_and_tendsto_of_slabTermStep_at_the_stage_sides`,
  `simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_at_the_stage_sides`,
  `simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_at_the_stage_sides`,
  `simple_gap_along_lastCold_and_tendsto_of_relativeShiftStep_at_the_stage_sides`: the three
  conclusions from each of the four forms of the step, asked at the one box `K_k` of each stage.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D
open Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D
open Aperanton.StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D
open Aperanton.StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D
open Aperanton.WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D

noncomputable section

/-! ## Part 1. The sides -/

/-- **The side of the cold box of the stage `k`**, for a base side `M₀` and the depths `J`:
    `M₀` at the stage zero, and `16 · (2 · (2 · (2 ^ J k · (32 · S))))` after the side `S`. -/
def stageSide (J : ℕ → ℕ) (M₀ : ℕ) : ℕ → ℕ
  | 0 => M₀
  | k + 1 => 16 * (2 * (2 * (2 ^ J k * (32 * stageSide J M₀ k))))

lemma stageSide_zero (J : ℕ → ℕ) (M₀ : ℕ) : stageSide J M₀ 0 = M₀ := rfl

lemma stageSide_succ (J : ℕ → ℕ) (M₀ k : ℕ) :
    stageSide J M₀ (k + 1) = 16 * (2 * (2 * (2 ^ J k * (32 * stageSide J M₀ k)))) := rfl

/-- One stage multiplies the side by `2048 · 2 ^ J k`. -/
lemma stageSide_succ_eq (J : ℕ → ℕ) (M₀ k : ℕ) :
    stageSide J M₀ (k + 1) = 2048 * 2 ^ J k * stageSide J M₀ k := by
  rw [stageSide_succ]
  ring

/-- **The closed form of the sides**: `M₀ · 2048 ^ k · 2 ^ (J 0 + ⋯ + J (k - 1))`. -/
theorem stageSide_eq (J : ℕ → ℕ) (M₀ k : ℕ) :
    stageSide J M₀ k = M₀ * 2048 ^ k * 2 ^ (∑ i ∈ Finset.range k, J i) := by
  induction k with
  | zero => simp [stageSide_zero]
  | succ k ih =>
    rw [stageSide_succ_eq, ih, Finset.sum_range_succ, pow_succ, pow_add]
    ring

/-- Every side of the walk is at least the base side. -/
theorem le_stageSide (J : ℕ → ℕ) (M₀ k : ℕ) : M₀ ≤ stageSide J M₀ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [stageSide_succ_eq]
    exact ih.trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by norm_num) (pow_pos (by norm_num) _)))

/-- **The growth of the sides under a bound of the depths.** Where `J i ≤ Jbar` for `i < k`, the
    side of the stage `k` is at most `M₀ · (2048 · 2 ^ Jbar) ^ k`. -/
theorem stageSide_le_of_depth_le (J : ℕ → ℕ) (M₀ : ℕ) {Jbar k : ℕ}
    (hJ : ∀ i : ℕ, i < k → J i ≤ Jbar) :
    stageSide J M₀ k ≤ M₀ * (2048 * 2 ^ Jbar) ^ k := by
  induction k with
  | zero => simp [stageSide_zero]
  | succ k ih =>
    have h1 := ih fun i hi ↦ hJ i (Nat.lt_succ_of_lt hi)
    have h2 : 2 ^ J k ≤ 2 ^ Jbar :=
      Nat.pow_le_pow_right (by norm_num) (hJ k (Nat.lt_succ_self k))
    rw [stageSide_succ_eq, pow_succ]
    calc 2048 * 2 ^ J k * stageSide J M₀ k
        ≤ 2048 * 2 ^ Jbar * (M₀ * (2048 * 2 ^ Jbar) ^ k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2048 h2) h1
      _ = M₀ * ((2048 * 2 ^ Jbar) ^ k * (2048 * 2 ^ Jbar)) := by ring

/-- **The same growth as a power of two**: where `J i ≤ Jbar` for `i < k`, the side of the stage
    `k` is at most `M₀ · 2 ^ ((11 + Jbar) k)`. -/
theorem stageSide_le_two_pow (J : ℕ → ℕ) (M₀ : ℕ) {Jbar k : ℕ}
    (hJ : ∀ i : ℕ, i < k → J i ≤ Jbar) :
    stageSide J M₀ k ≤ M₀ * 2 ^ ((11 + Jbar) * k) := by
  have h := stageSide_le_of_depth_le J M₀ hJ
  have e : (2048 * 2 ^ Jbar) ^ k = 2 ^ ((11 + Jbar) * k) := by
    rw [show (2048 : ℕ) = 2 ^ 11 from by norm_num, ← pow_add, ← pow_mul]
  rwa [e] at h

/-- The half side of the step of the stage `k` at the base side `M₀ > 0` is positive. -/
private lemma stage_box_pos (J : ℕ → ℕ) {M₀ : ℕ} (hM₀ : 0 < M₀) (k : ℕ) :
    0 < 2 ^ J k * (32 * stageSide J M₀ k) :=
  Nat.mul_pos (pow_pos (by norm_num) _)
    (Nat.mul_pos (by norm_num) (lt_of_lt_of_le hM₀ (le_stageSide J M₀ k)))

/-! ## Part 2. The cold box of every stage, for a gauge carrier -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The cold box of every stage.** For a gauge carrier, couplings `b 0, b 1, …`, a side
    `M₀ > 0` cold at `b 0` and depths `J k`: if at every stage `k`, with
    `K = 2 ^ J k · (32 · stageSide J M₀ k)`, the box of the side `2 (2K)` at `b (k + 1)` is at most
    `1 / 45` whenever at `b k` the box of the side `K` is at most `deepBar (J k)` and the box of the
    side `2K` is at most `deepBar (J k + 1)`, then at every stage `k` the box of the side
    `stageSide J M₀ k` at `b k` is at most `1 / 80`. -/
theorem swapDefect4D_stageSide_le {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (J : ℕ → ℕ) (b : ℕ → ℝ) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase : swapDefect4D G C.wilsonPlaq (b 0) M₀ ≤ 1 / 80)
    (hstep : ∀ k : ℕ,
      swapDefect4D G C.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J M₀ k)) ≤ deepBar (J k) →
      swapDefect4D G C.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J M₀ k))) ≤
        deepBar (J k + 1) →
      swapDefect4D G C.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J M₀ k)))) ≤ 1 / 45)
    (k : ℕ) : swapDefect4D G C.wilsonPlaq (b k) (stageSide J M₀ k) ≤ 1 / 80 := by
  have hplaq : C.wilsonPlaq = charPlaq G C.rep := rfl
  induction k with
  | zero => exact hbase
  | succ m ih =>
    have hSpos : 0 < stageSide J M₀ m := lt_of_lt_of_le hM₀ (le_stageSide J M₀ m)
    have h700 := (carrier_far C (b m) hSpos ih le_rfl).2
    rw [hplaq] at h700
    have hdeep0 := swapDefect4D_deep C.rep (b m) (32 * stageSide J M₀ m) h700 (J m)
    have hdeep1 := swapDefect4D_deep C.rep (b m) (32 * stageSide J M₀ m) h700 (J m + 1)
    have e : 2 ^ (J m + 1) * (32 * stageSide J M₀ m) =
        2 * (2 ^ J m * (32 * stageSide J M₀ m)) := by
      ring
    rw [e] at hdeep1
    rw [← hplaq] at hdeep0 hdeep1
    have h45 := hstep m hdeep0 hdeep1
    rw [hplaq] at h45
    have h16 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G C.rep (b (m + 1)) _ h45
    rw [← hplaq] at h16
    rw [stageSide_succ]
    exact h16

/-- **Every side from thirty-two times the side of the stage.** With the hypotheses of
    `swapDefect4D_stageSide_le`, at every stage `k` every box of a side
    `M ≥ 32 · stageSide J M₀ k` at `b k` is at most `1 / 700`. -/
theorem swapDefect4D_le_of_thirtytwo_stageSide_le {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (J : ℕ → ℕ) (b : ℕ → ℝ) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase : swapDefect4D G C.wilsonPlaq (b 0) M₀ ≤ 1 / 80)
    (hstep : ∀ k : ℕ,
      swapDefect4D G C.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J M₀ k)) ≤ deepBar (J k) →
      swapDefect4D G C.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J M₀ k))) ≤
        deepBar (J k + 1) →
      swapDefect4D G C.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J M₀ k)))) ≤ 1 / 45)
    (k : ℕ) {M : ℕ} (hM : 32 * stageSide J M₀ k ≤ M) :
    swapDefect4D G C.wilsonPlaq (b k) M ≤ 1 / 700 :=
  (carrier_far C (b k) (lt_of_lt_of_le hM₀ (le_stageSide J M₀ k))
    (swapDefect4D_stageSide_le C J b hM₀ hbase hstep k) hM).2

/-- **Cold boxes at unbounded couplings from the step asked at one box at each stage.** With
    the hypotheses of `swapDefect4D_stageSide_le` and a schedule that is unbounded above, cold
    boxes exist at unbounded couplings. -/
theorem unboundedCold_of_step_at_the_stage_sides {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (J : ℕ → ℕ) (b : ℕ → ℝ) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hbase : swapDefect4D G C.wilsonPlaq (b 0) M₀ ≤ 1 / 80)
    (hstep : ∀ k : ℕ,
      swapDefect4D G C.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J M₀ k)) ≤ deepBar (J k) →
      swapDefect4D G C.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J M₀ k))) ≤
        deepBar (J k + 1) →
      swapDefect4D G C.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J M₀ k)))) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  intro B
  obtain ⟨k, hk⟩ := hb B
  exact ⟨b k, hk, stageSide J M₀ k, lt_of_lt_of_le hM₀ (le_stageSide J M₀ k),
    swapDefect4D_stageSide_le C J b hM₀ hbase hstep k⟩

end Carrier

/-! ## Part 3. Every compact connected simple Lie group, and the four forms of the step -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The cold box of every stage, for every compact connected simple Lie group.** With the
    proved cold window `[0, dobrushinColdCeiling d]` at the side `13728`: for couplings
    `b 0, b 1, …` with `b 0` in that window and depths `J k`, if at every stage `k`, with
    `K = 2 ^ J k · (32 · stageSide J 13728 k)`, the box of the side `2 (2K)` at `b (k + 1)` is at
    most `1 / 45` whenever at `b k` the boxes of the sides `K` and `2K` are at most `deepBar (J k)`
    and `deepBar (J k + 1)`, then at every stage `k` the box of the side `stageSide J 13728 k` at
    `b k` is at most `1 / 80`. -/
theorem simple_swapDefect4D_stageSide_le
    (L : IsCompactConnectedSimpleLieGroup G) (J : ℕ → ℕ) (b : ℕ → ℝ) (hb0 : 0 ≤ b 0)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim)
    (hstep : ∀ k : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      swapDefect4D G L.carrier.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) ≤ 1 / 45)
    (k : ℕ) : swapDefect4D G L.carrier.wilsonPlaq (b k) (stageSide J 13728 k) ≤ 1 / 80 :=
  swapDefect4D_stageSide_le L.carrier J b (by norm_num)
    (((simple_dobrushin_cold_window G L).2.1 hb0 hb0').2 le_rfl) hstep k

/-- **A cold box at every stage at a side at most `13728 · 2 ^ ((11 + Jbar) k)`.** With the
    hypotheses of `simple_swapDefect4D_stageSide_le` and depths `J k ≤ Jbar` at every stage, the
    coupling `b k` has a cold box of a positive side at most `13728 · 2 ^ ((11 + Jbar) k)`. -/
theorem simple_exists_cold_side_le_two_pow
    (L : IsCompactConnectedSimpleLieGroup G) (J : ℕ → ℕ) {Jbar : ℕ} (hJ : ∀ k : ℕ, J k ≤ Jbar)
    (b : ℕ → ℝ) (hb0 : 0 ≤ b 0) (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim)
    (hstep : ∀ k : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      swapDefect4D G L.carrier.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) ≤ 1 / 45)
    (k : ℕ) :
    ∃ S : ℕ, 0 < S ∧ S ≤ 13728 * 2 ^ ((11 + Jbar) * k) ∧
      swapDefect4D G L.carrier.wilsonPlaq (b k) S ≤ 1 / 80 :=
  ⟨stageSide J 13728 k, lt_of_lt_of_le (by norm_num) (le_stageSide J 13728 k),
    stageSide_le_two_pow J 13728 fun i _ ↦ hJ i,
    simple_swapDefect4D_stageSide_le L J b hb0 hb0' hstep k⟩

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the step asked at one box at each stage.** With the hypotheses of
    `simple_swapDefect4D_stageSide_le`, a schedule that is unbounded above, a base side `M > 0`
    and a spacing `a_UV > 0`: cold boxes exist at unbounded couplings, the datum of the
    time-slice fields along the last cold couplings of the base has the mass gap
    `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ) (b : ℕ → ℝ) (hb0 : 0 ≤ b 0)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ k : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      swapDefect4D G L.carrier.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
    unboundedCold_of_step_at_the_stage_sides L.carrier J b (M₀ := 13728) (by norm_num) hb
      (((simple_dobrushin_cold_window G L).2.1 hb0 hb0').2 le_rfl) hstep
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The three conclusions from the step from terms of slabs, asked at one box at each
    stage.** Let `(G, L)` be a compact connected simple Lie group, `M > 0` a base side,
    `a_UV > 0` a spacing, `b` a schedule of couplings `b k ≥ 0` that starts in
    `[0, dobrushinColdCeiling d]` and is unbounded above, and `J k` any depths. Suppose that at
    every stage `k`, with `K = 2 ^ J k · (32 · stageSide J 13728 k)`, where the boxes of the sides
    `K` and `2K` at `b k` read at most `deepBar (J k)` and `deepBar (J k + 1)`, the step from terms
    of slabs holds from `b k` to `b (k + 1)` at the half side `K` with the factor
    `516 deepBar (J k)` and the budget `1 / 45 - deepBar (J k + 1)`. Then the three conclusions
    hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_slabTermStep_at_the_stage_sides
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k : ℕ) [NeZero (2 ^ J k * (32 * stageSide J 13728 k))]
        [NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k)))]
        [NeZero (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k))))],
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      SlabTermStep L.carrier.rep (b k) (b (k + 1)) (516 * deepBar (J k))
        (1 / 45 - deepBar (J k + 1)) (2 ^ J k * (32 * stageSide J 13728 k))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k hcoldK hcold
  have hK := stage_box_pos J (M₀ := 13728) (by norm_num) k
  have i1 : NeZero (2 ^ J k * (32 * stageSide J 13728 k)) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k))) :=
    ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i4 : NeZero (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  have hT := hstep k hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcoldK hcold ⊢
  have hbar := deepBar_le (J k)
  have hpos := deepBar_pos (J k)
  have hx := exp_fortythree_mul_sub_one_le hpos.le (by linarith)
  have hσ : 6 * (Real.exp (43 * deepBar (J k)) - 1) ≤ 516 * deepBar (J k) := by linarith
  have hw := swapDefect4D_le_of_slabTermStep L.carrier.rep (hbpos k) (hbpos (k + 1))
    (2 ^ J k * (32 * stageSide J 13728 k)) hcoldK (by linarith) hσ hT
  linarith

/-- **The three conclusions from the step from terms of slabs with the curvature of the tilt
    of the two energies, asked at one box at each stage.** With `(G, L)`, `M`, `a_UV`, the
    schedule `b` and the depths `J` as before: suppose that at every stage `k`, with
    `K = 2 ^ J k · (32 · stageSide J 13728 k)`, where the boxes of the sides `K` and `2K` at `b k`
    read at most `deepBar (J k)` and `deepBar (J k + 1)`, the statement `SlabTermCurvatureStep`
    holds from `b k` to `b (k + 1)` at the half side `K` with the factor `516 deepBar (J k)` and
    the budget `1 / 45 - deepBar (J k + 1)`. Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_at_the_stage_sides
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k : ℕ) [NeZero (2 ^ J k * (32 * stageSide J 13728 k))]
        [NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k)))]
        [NeZero (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k))))],
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      SlabTermCurvatureStep L.carrier.rep (b k) (b (k + 1)) (516 * deepBar (J k))
        (1 / 45 - deepBar (J k + 1)) (2 ^ J k * (32 * stageSide J 13728 k))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k hcoldK hcold
  have hK := stage_box_pos J (M₀ := 13728) (by norm_num) k
  have i1 : NeZero (2 ^ J k * (32 * stageSide J 13728 k)) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k))) :=
    ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i4 : NeZero (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  have hT := hstep k hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcoldK hcold ⊢
  have hbar := deepBar_le (J k)
  have hpos := deepBar_pos (J k)
  have hx := exp_fortythree_mul_sub_one_le hpos.le (by linarith)
  have hσ : 6 * (Real.exp (43 * deepBar (J k)) - 1) ≤ 516 * deepBar (J k) := by linarith
  have hw := swapDefect4D_le_of_slabTermCurvatureStep L.carrier.rep (hbpos k) (hbpos (k + 1))
    (2 ^ J k * (32 * stageSide J 13728 k)) hcoldK (by linarith) hσ hT
  linarith

/-- **The three conclusions from the sandwich of the remainders of the stapled step by terms of
    slabs, asked at one box at each stage.** With `(G, L)`, `M`, `a_UV`, the schedule `b` and the
    depths `J` as before: suppose that at every stage `k`, with
    `K = 2 ^ J k · (32 · stageSide J 13728 k)`, where the boxes of the sides `K` and `2K` at `b k`
    read at most `deepBar (J k)` and `deepBar (J k + 1)`, some sharpness has the sandwich by terms
    of slabs of the stapled step from `b (k + 1)` to `b k` at the half side `K` with the factor
    `516 deepBar (J k)` and the budget `1 / 45 - deepBar (J k + 1)`. Then the three conclusions
    hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_at_the_stage_sides
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k : ℕ) [NeZero (2 ^ J k * (32 * stageSide J 13728 k))]
        [NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k)))]
        [NeZero (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k))))],
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      ∃ a : ℝ, StapledSlabSandwich L.carrier.rep a (b (k + 1)) (b k) (516 * deepBar (J k))
        (1 / 45 - deepBar (J k + 1)) (2 ^ J k * (32 * stageSide J 13728 k))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k hcoldK hcold
  have hK := stage_box_pos J (M₀ := 13728) (by norm_num) k
  have i1 : NeZero (2 ^ J k * (32 * stageSide J 13728 k)) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k))) :=
    ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i4 : NeZero (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  obtain ⟨a, hT⟩ := hstep k hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcoldK hcold ⊢
  have hbar := deepBar_le (J k)
  have hpos := deepBar_pos (J k)
  have hx := exp_fortythree_mul_sub_one_le hpos.le (by linarith)
  have hσ : 6 * (Real.exp (43 * deepBar (J k)) - 1) ≤ 516 * deepBar (J k) := by linarith
  have hw := swapDefect4D_le_of_stapledSlabSandwich L.carrier.rep (hbpos k) (hbpos (k + 1))
    (2 ^ J k * (32 * stageSide J 13728 k)) hcoldK (by linarith) hσ hT
  linarith

/-- **The three conclusions from the relative bound of the shift of the mean, asked at one box
    at each stage.** With `(G, L)`, `M`, `a_UV`, the schedule `b` and the depths `J` as before:
    suppose that at every stage `k`, with `K = 2 ^ J k · (32 · stageSide J 13728 k)`, where the
    boxes of the sides `K` and `2K` at `b k` read at most `deepBar (J k)` and `deepBar (J k + 1)`,
    the statement `RelativeShiftStep` holds from `b k` to `b (k + 1)` at the half side `K` and the
    depth `J k`. Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_relativeShiftStep_at_the_stage_sides
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k : ℕ) [NeZero (2 ^ J k * (32 * stageSide J 13728 k))]
        [NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k)))]
        [NeZero (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k))))],
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      RelativeShiftStep L.carrier.rep (b k) (b (k + 1)) (J k)
        (2 ^ J k * (32 * stageSide J 13728 k))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k hcoldK hcold
  have hK := stage_box_pos J (M₀ := 13728) (by norm_num) k
  have i1 : NeZero (2 ^ J k * (32 * stageSide J 13728 k)) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k))) :=
    ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i4 : NeZero (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  have hT := hstep k hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcold ⊢
  exact swapDefect4D_le_of_relativeShiftStep L.carrier.rep (hbpos k) (hbpos (k + 1)) (J k)
    (2 ^ J k * (32 * stageSide J 13728 k)) hcold hT

end Simple

end

end Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D
