import Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D

/-!
# Known answers of
  `ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D`

K1: at the depth `0` and the base side `13728` the side of the stage one is
`2048 · 13728 = 28114944`.
K2: at a constant depth `j` the side of the stage `k` is `M₀ · (2048 · 2 ^ j) ^ k`.
K3: at the depth `0` the side of the stage `k` is at most `13728 · 2 ^ (11 k)`.
K4: a schedule that is cold at ONE side `M₀` at every stage meets the step at the one box of
each stage (the box of the side `4K ≥ 32 M₀` at `b (k + 1)` is at most `1 / 700`), and the
statement returns the cold box of the side `stageSide J M₀ k` at every stage.
K5: at the stage zero the statement on the sides from thirty-two times the side of the stage
is the enlargement of the base box: every side `M ≥ 32 M₀` at `b 0` is at most `1 / 700`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D

example : stageSide (fun _ ↦ 0) 13728 1 = 28114944 := by
  rw [stageSide_succ, stageSide_zero]
  norm_num

example (j M₀ k : ℕ) : stageSide (fun _ ↦ j) M₀ k = M₀ * (2048 * 2 ^ j) ^ k := by
  rw [stageSide_eq]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [mul_pow, ← pow_mul]
  ring

example (k : ℕ) : stageSide (fun _ ↦ 0) 13728 k ≤ 13728 * 2 ^ (11 * k) := by
  simpa using stageSide_le_two_pow (fun _ ↦ 0) 13728 (Jbar := 0) (k := k) fun _ _ ↦ le_rfl

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (J : ℕ → ℕ) (b : ℕ → ℝ) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hcold : ∀ k : ℕ, swapDefect4D G C.wilsonPlaq (b k) M₀ ≤ 1 / 80) (k : ℕ) :
    swapDefect4D G C.wilsonPlaq (b k) (stageSide J M₀ k) ≤ 1 / 80 := by
  refine swapDefect4D_stageSide_le C J b hM₀ (hcold 0) (fun m _ _ ↦ ?_) k
  have h1 : M₀ ≤ stageSide J M₀ m := le_stageSide J M₀ m
  have h2 : 32 * stageSide J M₀ m ≤ 2 ^ J m * (32 * stageSide J M₀ m) :=
    Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) (J m))
  have h3 : 32 * M₀ ≤ 2 * (2 * (2 ^ J m * (32 * stageSide J M₀ m))) := by omega
  have h700 := (carrier_far C (b (m + 1)) hM₀ (hcold (m + 1)) h3).2
  linarith

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (J : ℕ → ℕ) (b : ℕ → ℝ) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase : swapDefect4D G C.wilsonPlaq (b 0) M₀ ≤ 1 / 80)
    (hstep : ∀ k : ℕ,
      swapDefect4D G C.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J M₀ k)) ≤ deepBar (J k) →
      swapDefect4D G C.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J M₀ k))) ≤
        deepBar (J k + 1) →
      swapDefect4D G C.wilsonPlaq (b (k + 1))
        (2 * (2 * (2 ^ J k * (32 * stageSide J M₀ k)))) ≤ 1 / 45)
    {M : ℕ} (hM : 32 * M₀ ≤ M) : swapDefect4D G C.wilsonPlaq (b 0) M ≤ 1 / 700 :=
  swapDefect4D_le_of_thirtytwo_stageSide_le C J b hM₀ hbase hstep 0 hM
