/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D
import Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D

/-!
# The walk at a depth along one schedule of couplings, and the steps from terms of slabs

Namespace `Aperanton.WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D`.

The walks at a depth of the library ask their step at every coupling above the cold window, with
one shift `Δ > 0` between the colder coupling and the hotter one. Here the step is asked only
between consecutive couplings of ONE schedule `b 0, b 1, b 2, …` that is unbounded above and
starts at a coupling with a cold box: from the deep readings of the boxes of the sides
`K = 2 ^ J k N · N` and `2K` at `b k`, the box of the side `4K` at `b (k + 1)` is at most `1 / 45`.
No coupling off the schedule is read, the depth `J` may depend on the stage `k` and on the side,
and the increments of the schedule are not bounded below. A coupling at which no large box is
cold may lie between two couplings of the schedule.

* `unboundedCold_of_two_deep_step_along_schedule`: for a gauge carrier, cold boxes at unbounded
  couplings from one cold box at `b 0` and the step along the schedule.
* `simple_unboundedCold_of_two_deep_step_along_schedule`,
  `simple_gap_along_lastCold_and_tendsto_of_two_deep_step_along_schedule`: for every compact
  connected simple Lie group, with `b 0` in the proved cold window `[0, dobrushinColdCeiling d]`:
  cold boxes at unbounded couplings, the mass gap `(13 / 80) / (M a_UV)` along the last cold
  couplings and their divergence.
* `simple_gap_along_lastCold_and_tendsto_of_slabTermStep_along_schedule`,
  `simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_along_schedule`,
  `simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_along_schedule`: the same three
  conclusions from the three forms of the step from terms of slabs, asked between `b k` and
  `b (k + 1)` at the half side `K` with the factor `516 deepBar (J k N)` and the budget
  `1 / 45 - deepBar (J k N + 1)`, only where the boxes of the sides `K` and `2K` at `b k` read at
  most `deepBar (J k N)` and `deepBar (J k N + 1)`.
* `RelativeShiftStep`, `swapDefect4D_le_of_relativeShiftStep`,
  `simple_gap_along_lastCold_and_tendsto_of_relativeShiftStep_along_schedule`: the step from two
  bounds against Wilson's weight and a relative bound of the shift of the mean along the tilt
  of the two energies, with a rate `κ`, `exp κ < 2 ^ j + 1`, as one statement at the depth `j`;
  it gives `A(y'; 4K) ≤ 1 / 45` from `A(y; 2K) ≤ deepBar (j + 1)`, and asked between `b k` and
  `b (k + 1)` at the depth `J k N` it gives the three conclusions.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D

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
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D

noncomputable section

/-! ## Part 1. The walk along one schedule, for a gauge carrier -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Cold boxes at unbounded couplings from the step asked at a depth along one schedule.**
    For a gauge carrier, a schedule `b` of couplings that is unbounded above, a side `M₀ > 0`
    cold at `b 0`, and any depth `J k N`: if for every stage `k` and every side `N ≥ 32 M₀` the
    box of the side `2 (2 (2 ^ J k N · N))` at `b (k + 1)` is at most `1 / 45` whenever at `b k`
    the box of the side `2 ^ J k N · N` is at most `deepBar (J k N)` and the box of the side
    `2 (2 ^ J k N · N)` is at most `deepBar (J k N + 1)`, then cold boxes exist at unbounded
    couplings. -/
theorem unboundedCold_of_two_deep_step_along_schedule {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (J : ℕ → ℕ → ℕ) (b : ℕ → ℝ)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hbase : swapDefect4D G C.wilsonPlaq (b 0) M₀ ≤ 1 / 80)
    (hstep : ∀ (k N : ℕ), 32 * M₀ ≤ N →
      swapDefect4D G C.wilsonPlaq (b k) (2 ^ J k N * N) ≤ deepBar (J k N) →
      swapDefect4D G C.wilsonPlaq (b k) (2 * (2 ^ J k N * N)) ≤ deepBar (J k N + 1) →
      swapDefect4D G C.wilsonPlaq (b (k + 1)) (2 * (2 * (2 ^ J k N * N))) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hplaq : C.wilsonPlaq = charPlaq G C.rep := rfl
  have key : ∀ x : ℕ, x ≤ 16 * (2 * (2 * x)) := fun x ↦ by omega
  have hind : ∀ k : ℕ, ∃ S : ℕ, M₀ ≤ S ∧ swapDefect4D G C.wilsonPlaq (b k) S ≤ 1 / 80 := by
    intro k
    induction k with
    | zero => exact ⟨M₀, le_rfl, hbase⟩
    | succ m ih =>
      obtain ⟨S, hS, hc⟩ := ih
      have hSpos : 0 < S := lt_of_lt_of_le hM₀ hS
      have hN : 32 * M₀ ≤ 32 * S := Nat.mul_le_mul_left 32 hS
      have h700 := (carrier_far C (b m) hSpos hc le_rfl).2
      rw [hplaq] at h700
      have hdeep0 := swapDefect4D_deep C.rep (b m) (32 * S) h700 (J m (32 * S))
      have hdeep1 := swapDefect4D_deep C.rep (b m) (32 * S) h700 (J m (32 * S) + 1)
      have e : 2 ^ (J m (32 * S) + 1) * (32 * S) = 2 * (2 ^ J m (32 * S) * (32 * S)) := by
        ring
      rw [e] at hdeep1
      rw [← hplaq] at hdeep0 hdeep1
      have h45 := hstep m (32 * S) hN hdeep0 hdeep1
      rw [hplaq] at h45
      have h16 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G C.rep (b (m + 1)) _ h45
      rw [← hplaq] at h16
      refine ⟨16 * (2 * (2 * (2 ^ J m (32 * S) * (32 * S)))), ?_, h16⟩
      exact hS.trans ((Nat.le_mul_of_pos_left S (by decide : 0 < 32)).trans
        ((Nat.le_mul_of_pos_left (32 * S) (pow_pos (by decide : 0 < 2) (J m (32 * S)))).trans
          (key _)))
  intro B
  obtain ⟨k, hk⟩ := hb B
  obtain ⟨S, hS, hc⟩ := hind k
  exact ⟨b k, hk, S, lt_of_lt_of_le hM₀ hS, hc⟩

end Carrier

/-! ## Part 2. Every compact connected simple Lie group, and the steps from terms of slabs -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Cold boxes at unbounded couplings of every compact connected simple Lie group from the
    step asked at a depth along one schedule.** With the proved cold window
    `[0, dobrushinColdCeiling d]` at the side `13728`: for a schedule `b` that starts in that
    window and is unbounded above, and any depth `J k N`, if for every stage `k` and every side
    `N ≥ 32 · 13728` the box of the side `2 (2 (2 ^ J k N · N))` at `b (k + 1)` is at most
    `1 / 45` whenever at `b k` the boxes of the sides `2 ^ J k N · N` and `2 (2 ^ J k N · N)` are at
    most `deepBar (J k N)` and `deepBar (J k N + 1)`, then cold boxes exist at unbounded
    couplings. -/
theorem simple_unboundedCold_of_two_deep_step_along_schedule
    (L : IsCompactConnectedSimpleLieGroup G) (J : ℕ → ℕ → ℕ) (b : ℕ → ℝ) (hb0 : 0 ≤ b 0)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k N : ℕ), 32 * 13728 ≤ N →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k N * N) ≤ deepBar (J k N) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k N * N)) ≤ deepBar (J k N + 1) →
      swapDefect4D G L.carrier.wilsonPlaq (b (k + 1)) (2 * (2 * (2 ^ J k N * N))) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_two_deep_step_along_schedule L.carrier J b (M₀ := 13728) (by norm_num) hb
    (((simple_dobrushin_cold_window G L).2.1 hb0 hb0').2 le_rfl) hstep

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the step asked at a depth along one schedule.** With the hypotheses of
    `simple_unboundedCold_of_two_deep_step_along_schedule`, a base side `M > 0` and a spacing
    `a_UV > 0`: cold boxes exist at unbounded couplings, the datum of the time-slice fields
    along the last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the
    last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_two_deep_step_along_schedule
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ → ℕ) (b : ℕ → ℝ) (hb0 : 0 ≤ b 0)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k N : ℕ), 32 * 13728 ≤ N →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k N * N) ≤ deepBar (J k N) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k N * N)) ≤ deepBar (J k N + 1) →
      swapDefect4D G L.carrier.wilsonPlaq (b (k + 1)) (2 * (2 * (2 ^ J k N * N))) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb := simple_unboundedCold_of_two_deep_step_along_schedule L J b hb0 hb0' hb hstep
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The three conclusions from the step from terms of slabs asked along one schedule.** Let
    `(G, L)` be a compact connected simple Lie group, `M > 0` a base side, `a_UV > 0` a spacing,
    `b` a schedule of couplings `b k ≥ 0` that starts in `[0, dobrushinColdCeiling d]` and is
    unbounded above, and `J k N` any depth. Suppose that for every stage `k` and every side
    `N ≥ 32 · 13728`, where the boxes of the sides `K = 2 ^ J k N · N` and `2K` at `b k` read at
    most `deepBar (J k N)` and `deepBar (J k N + 1)`, the step from terms of slabs holds from
    `b k` to `b (k + 1)` at the half side `K` with the factor `516 deepBar (J k N)` and the budget
    `1 / 45 - deepBar (J k N + 1)`. Then cold boxes exist at unbounded couplings, the datum of the
    time-slice fields along the last cold couplings of the base has the mass gap
    `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_slabTermStep_along_schedule
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k N : ℕ) [NeZero (2 ^ J k N * N)] [NeZero (2 * (2 ^ J k N * N))]
        [NeZero (2 * (2 * (2 ^ J k N * N)))],
      32 * 13728 ≤ N →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k N * N) ≤ deepBar (J k N) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k N * N)) ≤ deepBar (J k N + 1) →
      SlabTermStep L.carrier.rep (b k) (b (k + 1)) (516 * deepBar (J k N))
        (1 / 45 - deepBar (J k N + 1)) (2 ^ J k N * N)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_two_deep_step_along_schedule L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k N hN hcoldK hcold
  have hK : 0 < 2 ^ J k N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
  have i1 : NeZero (2 ^ J k N * N) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J k N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i4 : NeZero (2 * (2 * (2 ^ J k N * N))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  have hT := hstep k N hN hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcoldK hcold ⊢
  have hbar := deepBar_le (J k N)
  have hpos := deepBar_pos (J k N)
  have hx := exp_fortythree_mul_sub_one_le hpos.le (by linarith)
  have hσ : 6 * (Real.exp (43 * deepBar (J k N)) - 1) ≤ 516 * deepBar (J k N) := by linarith
  have hw := swapDefect4D_le_of_slabTermStep L.carrier.rep (hbpos k) (hbpos (k + 1))
    (2 ^ J k N * N) hcoldK (by linarith) hσ hT
  linarith

/-- **The three conclusions from the step from terms of slabs with the curvature of the tilt of
    the two energies, asked along one schedule.** With `(G, L)`, `M`, `a_UV`, the schedule `b`
    and the depth `J` as before: suppose that for every stage `k` and every side
    `N ≥ 32 · 13728`, where the boxes of the sides `K = 2 ^ J k N · N` and `2K` at `b k` read at
    most `deepBar (J k N)` and `deepBar (J k N + 1)`, the statement `SlabTermCurvatureStep` holds
    from `b k` to `b (k + 1)` at the half side `K` with the factor `516 deepBar (J k N)` and the
    budget `1 / 45 - deepBar (J k N + 1)`, that is

    `2 κ_h - κ_f + 516 (∑ C i) deepBar (J k N) + w / 2 + deepBar (J k N + 1) ≤ 1 / 45`.

    Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_along_schedule
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k N : ℕ) [NeZero (2 ^ J k N * N)] [NeZero (2 * (2 ^ J k N * N))]
        [NeZero (2 * (2 * (2 ^ J k N * N)))],
      32 * 13728 ≤ N →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k N * N) ≤ deepBar (J k N) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k N * N)) ≤ deepBar (J k N + 1) →
      SlabTermCurvatureStep L.carrier.rep (b k) (b (k + 1)) (516 * deepBar (J k N))
        (1 / 45 - deepBar (J k N + 1)) (2 ^ J k N * N)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_two_deep_step_along_schedule L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k N hN hcoldK hcold
  have hK : 0 < 2 ^ J k N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
  have i1 : NeZero (2 ^ J k N * N) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J k N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i4 : NeZero (2 * (2 * (2 ^ J k N * N))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  have hT := hstep k N hN hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcoldK hcold ⊢
  have hbar := deepBar_le (J k N)
  have hpos := deepBar_pos (J k N)
  have hx := exp_fortythree_mul_sub_one_le hpos.le (by linarith)
  have hσ : 6 * (Real.exp (43 * deepBar (J k N)) - 1) ≤ 516 * deepBar (J k N) := by linarith
  have hw := swapDefect4D_le_of_slabTermCurvatureStep L.carrier.rep (hbpos k) (hbpos (k + 1))
    (2 ^ J k N * N) hcoldK (by linarith) hσ hT
  linarith

/-- **The three conclusions from the sandwich of the remainders of the stapled step by terms of
    slabs, asked along one schedule.** With `(G, L)`, `M`, `a_UV`, the schedule `b` and the depth
    `J` as before: suppose that for every stage `k` and every side `N ≥ 32 · 13728`, where the
    boxes of the sides `K = 2 ^ J k N · N` and `2K` at `b k` read at most `deepBar (J k N)` and
    `deepBar (J k N + 1)`, some sharpness has the sandwich by terms of slabs of the stapled step
    from `b (k + 1)` to `b k` at the half side `K` with the factor `516 deepBar (J k N)` and the
    budget `1 / 45 - deepBar (J k N + 1)`, that is

    `2 κ_h - κ_f + 516 (∑ C i) deepBar (J k N) + c_hi / 2 + deepBar (J k N + 1) ≤ 1 / 45`.

    Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_along_schedule
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k N : ℕ) [NeZero (2 ^ J k N * N)] [NeZero (2 * (2 ^ J k N * N))]
        [NeZero (2 * (2 * (2 ^ J k N * N)))],
      32 * 13728 ≤ N →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k N * N) ≤ deepBar (J k N) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k N * N)) ≤ deepBar (J k N + 1) →
      ∃ a : ℝ, StapledSlabSandwich L.carrier.rep a (b (k + 1)) (b k) (516 * deepBar (J k N))
        (1 / 45 - deepBar (J k N + 1)) (2 ^ J k N * N)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_two_deep_step_along_schedule L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k N hN hcoldK hcold
  have hK : 0 < 2 ^ J k N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
  have i1 : NeZero (2 ^ J k N * N) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J k N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i4 : NeZero (2 * (2 * (2 ^ J k N * N))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  obtain ⟨a, hT⟩ := hstep k N hN hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcoldK hcold ⊢
  have hbar := deepBar_le (J k N)
  have hpos := deepBar_pos (J k N)
  have hx := exp_fortythree_mul_sub_one_le hpos.le (by linarith)
  have hσ : 6 * (Real.exp (43 * deepBar (J k N)) - 1) ≤ 516 * deepBar (J k N) := by linarith
  have hw := swapDefect4D_le_of_stapledSlabSandwich L.carrier.rep (hbpos k) (hbpos (k + 1))
    (2 ^ J k N * N) hcoldK (by linarith) hσ hT
  linarith

/-! ## Part 3. The relative bound of the shift of the mean, as one statement -/

/-- **The step from a relative bound of the shift of the mean along the tilt, as one
    statement at the depth `j`.** At the half side `K`, on the boxes `cons4 (2K) (slice4 K)` and
    `cons4 (4K) (slice4 K)`: there are functions `P_h`, `P_f` with the totals of the two boxes of
    the side `4K` at `y'`, continuous energies `E_h`, `E_f`, constants `κ_h`, `κ_f` with
    `2 κ_h - κ_f ≤ 0` and a rate `κ ≥ 0` with `exp κ < 2 ^ j + 1`, with

    `P_h ≤ exp (κ_h + E_h) W`,   `exp (κ_f + E_f) W ≤ P_f`

    at every configuration, `W` Wilson's weight at `y`, and, at every tilt `t` of `[0, 1)` where
    the comparison `D` of the weights `W exp (t E_h)`, `W exp (t E_f)` is positive and
    `1 - exp (-D) ≤ 1/46`,

    `2 ⟨E_h⟩_t - ⟨E_f⟩_t ≤ κ relRate D`. -/
def RelativeShiftStep {d : ℕ} (R : ContUnitaryRep G d) (y y' : ℝ) (j : ℕ) (K : ℕ) [NeZero K]
    [NeZero (2 * K)] [NeZero (2 * (2 * K))] : Prop :=
  ∃ (Ph Eh : (Link4D (cons4 (2 * K) (slice4 K)) → G) → ℝ)
    (Pf Ef : (Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G) → ℝ) (κh κf κ : ℝ),
    (∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * K) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * K)))) ∧
    (∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * K)) (slice4 K))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * K)))) ∧
    Continuous Eh ∧ Continuous Ef ∧
    (∀ V, Ph V ≤ Real.exp (κh + Eh V) * wilsonBoltzmann4D (charPlaq G R) y V) ∧
    (∀ V, Real.exp (κf + Ef V) * wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V) ∧
    2 * κh - κf ≤ 0 ∧ 0 ≤ κ ∧ Real.exp κ < (2 : ℝ) ^ j + 1 ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      0 < envDefect G (wilsonBoltzmann4D (charPlaq G R) y) Eh
        (wilsonBoltzmann4D (charPlaq G R) y) Ef t →
      1 - Real.exp (-envDefect G (wilsonBoltzmann4D (charPlaq G R) y) Eh
        (wilsonBoltzmann4D (charPlaq G R) y) Ef t) ≤ 1 / 46 →
      2 * tiltMean G (wilsonBoltzmann4D (charPlaq G R) y) Eh t -
          tiltMean G (wilsonBoltzmann4D (charPlaq G R) y) Ef t ≤
        κ * relRate (envDefect G (wilsonBoltzmann4D (charPlaq G R) y) Eh
          (wilsonBoltzmann4D (charPlaq G R) y) Ef t))

/-- **The statement gives the bar at the doubled side.** Where the box of the side `2K` at `y`
    reads at most `deepBar (j + 1)`, the step from a relative bound of the shift of the mean at
    the depth `j` gives `A(y'; 4K) ≤ 1 / 45`. -/
theorem swapDefect4D_le_of_relativeShiftStep {d : ℕ} (R : ContUnitaryRep G d)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (j : ℕ) (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))]
    (hcold : swapDefect4D G (charPlaq G R) y (2 * K) ≤ deepBar (j + 1))
    (h : RelativeShiftStep R y y' j K) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * K)) ≤ 1 / 45 := by
  obtain ⟨Ph, Eh, Pf, Ef, κh, κf, κ, hIh, hIf, hEh, hEf, hup, hlo, hconst, hκ0, hκJ, hrel⟩ := h
  have hpow : (0 : ℝ) < 2 ^ j + 1 := by positivity
  have hκ'e : Real.exp (Real.log ((2 : ℝ) ^ j + 1)) = 2 ^ j + 1 := Real.exp_log hpow
  have hκlt : κ < Real.log ((2 : ℝ) ^ j + 1) := by
    apply Real.exp_lt_exp.mp
    rw [hκ'e]
    exact hκJ
  have hd0 := deepBar_pos (j + 1)
  have hd1 : deepBar (j + 1) < 1 := by
    have := deepBar_le (j + 1)
    linarith
  have hbud := deepBar_succ_rpow_le j (x := Real.log ((2 : ℝ) ^ j + 1)) hκ'e.le
  exact swapDefect4D_le_of_energy_bounds_and_relative_shift G R hy hy' K hIh hIf hEh hEf hup
    hlo hconst hd0 hd1 hcold hκlt (by linarith) hbud hrel

/-- **The three conclusions from the relative bound of the shift of the mean, asked along one
    schedule.** With `(G, L)`, `M`, `a_UV`, the schedule `b` and the depth `J` as before: suppose
    that for every stage `k` and every side `N ≥ 32 · 13728`, where the boxes of the sides
    `K = 2 ^ J k N · N` and `2K` at `b k` read at most `deepBar (J k N)` and `deepBar (J k N + 1)`,
    the statement `RelativeShiftStep` holds from `b k` to `b (k + 1)` at the half side `K` and
    the depth `J k N`. Then cold boxes exist at unbounded couplings, the datum of the time-slice
    fields along the last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`,
    and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_relativeShiftStep_along_schedule
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k N : ℕ) [NeZero (2 ^ J k N * N)] [NeZero (2 * (2 ^ J k N * N))]
        [NeZero (2 * (2 * (2 ^ J k N * N)))],
      32 * 13728 ≤ N →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k N * N) ≤ deepBar (J k N) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k N * N)) ≤ deepBar (J k N + 1) →
      RelativeShiftStep L.carrier.rep (b k) (b (k + 1)) (J k N) (2 ^ J k N * N)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_two_deep_step_along_schedule L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k N hN hcoldK hcold
  have hK : 0 < 2 ^ J k N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
  have i1 : NeZero (2 ^ J k N * N) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J k N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i4 : NeZero (2 * (2 * (2 ^ J k N * N))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  have hT := hstep k N hN hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcold ⊢
  exact swapDefect4D_le_of_relativeShiftStep L.carrier.rep (hbpos k) (hbpos (k + 1)) (J k N)
    (2 ^ J k N * N) hcold hT

end Simple

end

end Aperanton.WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D
