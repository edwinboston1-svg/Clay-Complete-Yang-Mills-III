/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D
import Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D

/-!
# The step along the read tilt, asked at the one box of each stage of a schedule

The walk along a schedule of couplings `b 0, b 1, …` asks its step at ONE box at each stage:
with the half side `K = 2 ^ J k · (32 · stageSide J 13728 k)`, the two deep readings at `b k` at
the sides `K` and `2K` are to give `1/45` at `b (k + 1)` at the side `4K`. The tilt from
Wilson's weight of the coarse boxes read on the fine boxes to Wilson's weight of the fine boxes
needs no block kernel. Here the two are joined: the hypothesis is one explicit tilt at each
stage, between the coupling `b k` on the boxes of the side `2K` and the coupling `b (k + 1)` on
the boxes of the side `4K`.

## What is proved

* **The relative form at one box** (`ReadShiftStep`, `swapDefect4D_le_of_readShiftStep`). The
  statement `ReadShiftStep G s b β j N`: a rate `κ ≥ 0` with `exp κ < 2 ^ j + 1` such that, at
  every tilt of `[0, 1)` where the comparison `D` along the read tilt from `b` on the boxes of
  the side `N` to `β` on the boxes of the side `2N` is positive and `1 - exp (-D) ≤ 1/46`, the
  shift of the mean of the energy between the two tilted fine boxes is at most `κ relRate D`.
  With it, a box of the side `N` at `b` that reads at most `deepBar (j + 1)` gives the box of
  the side `2N` at `β` at most `1/45`.
* **The first-order form at one box** (`ReadShiftFirstOrderStep`,
  `swapDefect4D_le_of_readShift_first_order`, `swapDefect4D_le_of_readShiftFirstOrderStep`): a
  number `Λ` with `deepBar (j + 1) · exp Λ ≤ 1/46` such that the shift is at most
  `Λ (exp D - 1)` at every tilt of `[0, 1]` gives the same.
* **The gap** (`simple_gap_along_lastCold_and_tendsto_of_readShiftStep_at_the_stage_sides`,
  `simple_gap_along_lastCold_and_tendsto_of_readShiftFirstOrderStep_at_the_stage_sides`). For
  every compact connected simple Lie group, every schedule of couplings `b k ≥ 0` that starts
  in the proved cold window and is unbounded above, and any depths `J k`: cold boxes at
  unbounded couplings, the mass gap `(13/80) / (M a_UV)` of the time-slice datum along the last
  cold couplings and the divergence of those couplings, where at every stage `k`, if the boxes
  of the sides `K` and `2K` at `b k` read at most `deepBar (J k)` and `deepBar (J k + 1)`, the
  statement `ReadShiftStep` (or `ReadShiftFirstOrderStep`) holds from `b k` to `b (k + 1)` at
  the side `2K` and the depth `J k`. The hypothesis reads, at each stage, the one family of
  weights `exp (t b (k + 1) S_fine + (1 - t) b k S_coarse ∘ pathBlockConf)` on the two boxes of
  the side `4K`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D
  (relRate le_of_one_sub_exp_neg_le_one_div_46 deepBar_succ_rpow_le)
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D

noncomputable section

/-! ## Part 1. The two forms of the step at one box -/

section Step

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The relative form of the step along the read tilt, as one statement.** A rate `κ ≥ 0`
    with `exp κ < 2 ^ j + 1` such that, at every tilt of `[0, 1)` where the comparison along the
    tilt from the coarse weight at `b` read on the fine boxes of the side `2N` to Wilson's
    weight of those boxes at `β` is positive and `1 - exp (-D) ≤ 1/46`, the shift of the mean of
    the energy between the two tilted fine boxes is at most `κ relRate D`. -/
def ReadShiftStep (s : G → ℝ) (b β : ℝ) (j N : ℕ) [NeZero N] : Prop :=
  ∃ κ : ℝ, 0 ≤ κ ∧ Real.exp κ < 2 ^ j + 1 ∧
    ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < readDefect G s b β N t →
      1 - Real.exp (-readDefect G s b β N t) ≤ 1 / 46 →
      readShift G s b β N t ≤ κ * relRate (readDefect G s b β N t)

/-- **The first-order form of the step along the read tilt, as one statement.** A number `Λ`
    with `deepBar (j + 1) · exp Λ ≤ 1/46` such that, at every tilt of `[0, 1]`, the shift of the
    mean of the energy between the two tilted fine boxes is at most `Λ (exp D - 1)`. -/
def ReadShiftFirstOrderStep (s : G → ℝ) (b β : ℝ) (j N : ℕ) [NeZero N] : Prop :=
  ∃ Λ : ℝ, deepBar (j + 1) * Real.exp Λ ≤ 1 / 46 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      readShift G s b β N t ≤ Λ * (Real.exp (readDefect G s b β N t) - 1)

variable {G}

/-- **The step from the relative form.** For `b, β ≥ 0`: if the box of the side `N` at `b` is
    at most `deepBar (j + 1)` and `ReadShiftStep G s b β j N` holds, the box of the side `2N` at
    `β` is at most `1/45`. -/
theorem swapDefect4D_le_of_readShiftStep {s : G → ℝ} (hs : Continuous s) {b β : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (j N : ℕ) [NeZero N]
    (hcold : swapDefect4D G s b N ≤ deepBar (j + 1)) (h : ReadShiftStep G s b β j N) :
    swapDefect4D G s β (2 * N) ≤ 1 / 45 := by
  obtain ⟨κ, hκ0, hκJ, hrel⟩ := h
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
  exact swapDefect4D_le_of_readShift G hs hb hβ N hd0 hd1 hcold hκlt (by linarith) hbud hrel

/-- **The step from a first-order bound of the shift.** For `b, β ≥ 0`: if the box of the side
    `N` at `b` is at most `w`, `w · exp Λ ≤ 1/46`, and at every tilt of `[0, 1]` the shift of the
    mean of the energy is at most `Λ (exp D - 1)`, the box of the side `2N` at `β` is at most
    `1/45`. -/
theorem swapDefect4D_le_of_readShift_first_order {s : G → ℝ} (hs : Continuous s) {b β : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w Λ : ℝ}
    (hcold : swapDefect4D G s b N ≤ w) (hbud : w * Real.exp Λ ≤ 1 / 46)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      readShift G s b β N t ≤ Λ * (Real.exp (readDefect G s b β N t) - 1)) :
    swapDefect4D G s β (2 * N) ≤ 1 / 45 := by
  have key := one_sub_exp_neg_swapDefect4D_le_mul_exp_of_readShift G hs hb hβ N hbd
  have hc : 1 - Real.exp (-swapDefect4D G s b N) ≤ w := by
    have := Real.add_one_le_exp (-swapDefect4D G s b N)
    linarith
  have hmul : (1 - Real.exp (-swapDefect4D G s b N)) * Real.exp Λ ≤ w * Real.exp Λ :=
    mul_le_mul_of_nonneg_right hc (Real.exp_pos Λ).le
  exact le_of_one_sub_exp_neg_le_one_div_46 (le_trans key (le_trans hmul hbud))

/-- **The step from the first-order form.** For `b, β ≥ 0`: if the box of the side `N` at `b`
    is at most `deepBar (j + 1)` and `ReadShiftFirstOrderStep G s b β j N` holds, the box of the
    side `2N` at `β` is at most `1/45`. -/
theorem swapDefect4D_le_of_readShiftFirstOrderStep {s : G → ℝ} (hs : Continuous s) {b β : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (j N : ℕ) [NeZero N]
    (hcold : swapDefect4D G s b N ≤ deepBar (j + 1))
    (h : ReadShiftFirstOrderStep G s b β j N) : swapDefect4D G s β (2 * N) ≤ 1 / 45 := by
  obtain ⟨Λ, hbud, hbd⟩ := h
  exact swapDefect4D_le_of_readShift_first_order hs hb hβ N hcold hbud hbd

end Step

/-! ## Part 2. The gap from the step asked at the one box of each stage -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The half side of the step of the stage `k` at the base side `13728` is positive. -/
private lemma stage_half_side_pos (J : ℕ → ℕ) (k : ℕ) :
    0 < 2 ^ J k * (32 * stageSide J 13728 k) :=
  Nat.mul_pos (pow_pos (by norm_num) _)
    (Nat.mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_stageSide J 13728 k)))

/-- **The three conclusions from the relative bound of the shift of the mean along the read
    tilt, asked at one box at each stage.** Let `(G, L)` be a compact connected simple Lie
    group, `M > 0` a base side, `a_UV > 0` a spacing, `b` a schedule of couplings `b k ≥ 0` that
    starts in `[0, dobrushinColdCeiling d]` and is unbounded above, and `J k` any depths. Suppose
    that at every stage `k`, with `K = 2 ^ J k · (32 · stageSide J 13728 k)`, where the boxes of
    the sides `K` and `2K` at `b k` read at most `deepBar (J k)` and `deepBar (J k + 1)`, the
    statement `ReadShiftStep` holds from `b k` to `b (k + 1)` at the side `2K` and the depth
    `J k`. Then cold boxes exist at unbounded couplings, the datum of the time-slice fields
    along the last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the
    last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_readShiftStep_at_the_stage_sides
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k : ℕ) [NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k)))],
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      ReadShiftStep G L.carrier.wilsonPlaq (b k) (b (k + 1)) (J k)
        (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k hcoldK hcold
  have hK := stage_half_side_pos J k
  have i2 : NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k))) :=
    ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have hT := hstep k hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs : Continuous L.carrier.wilsonPlaq := by
    rw [hplaq]
    exact continuous_charPlaq G L.carrier.rep
  exact swapDefect4D_le_of_readShiftStep hs (hbpos k) (hbpos (k + 1)) (J k)
    (2 * (2 ^ J k * (32 * stageSide J 13728 k))) hcold hT

/-- **The three conclusions from the first-order bound of the shift of the mean along the read
    tilt, asked at one box at each stage.** With `(G, L)`, `M`, `a_UV`, the schedule `b` and the
    depths `J` as before: suppose that at every stage `k`, with
    `K = 2 ^ J k · (32 · stageSide J 13728 k)`, where the boxes of the sides `K` and `2K` at `b k`
    read at most `deepBar (J k)` and `deepBar (J k + 1)`, the statement `ReadShiftFirstOrderStep`
    holds from `b k` to `b (k + 1)` at the side `2K` and the depth `J k`. Then the three
    conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_readShiftFirstOrderStep_at_the_stage_sides
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k : ℕ) [NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k)))],
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      ReadShiftFirstOrderStep G L.carrier.wilsonPlaq (b k) (b (k + 1)) (J k)
        (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k hcoldK hcold
  have hK := stage_half_side_pos J k
  have i2 : NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k))) :=
    ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have hT := hstep k hcoldK hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs : Continuous L.carrier.wilsonPlaq := by
    rw [hplaq]
    exact continuous_charPlaq G L.carrier.rep
  exact swapDefect4D_le_of_readShiftFirstOrderStep hs (hbpos k) (hbpos (k + 1)) (J k)
    (2 * (2 ^ J k * (32 * stageSide J 13728 k))) hcold hT

end Simple

end

end Aperanton.StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D
