import Aperanton.WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D

/-!
# Known answers of `WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D`

K1: a schedule that is unbounded above and cold at ONE side `M₀` at every stage meets the step
along itself at every depth (the box of the side `4K ≥ 32 M₀` at `b (k + 1)` is at most
`1 / 700`), and the walk returns cold boxes at unbounded couplings, which are known there from
the definition.
K2: at the schedule `b k = k` and the depth `0` the walk reads: if for every `k` and every
`N ≥ 32 · 13728` the readings `A(k; N) ≤ 1 / 700` and `A(k; 2N) ≤ deepBar 1` give
`A(k + 1; 4N) ≤ 1 / 45`, then cold boxes exist at unbounded couplings.
K3: at the depth `0` the second deep reading is `deepBar 1 = 17 / 122500`, the factor of the
steps from terms of slabs is `516 deepBar 0 = 129 / 175` and their budget is
`1 / 45 - deepBar 1 = 24347 / 1102500`.
K4: at the depth `0` the step from a relative bound of the shift of the mean (rates `κ` with
`exp κ < 2`) gives `A(y'; 4K) ≤ 1 / 45` from `A(y; 2K) ≤ deepBar 1`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (J : ℕ → ℕ → ℕ) (b : ℕ → ℝ) {M₀ : ℕ} (hM₀ : 0 < M₀) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hcold : ∀ k : ℕ, swapDefect4D G C.wilsonPlaq (b k) M₀ ≤ 1 / 80) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  refine unboundedCold_of_two_deep_step_along_schedule C J b hM₀ hb (hcold 0) ?_
  intro k N hN _ _
  have h1 : N ≤ 2 ^ J k N * N := Nat.le_mul_of_pos_left N (pow_pos (by decide : 0 < 2) (J k N))
  have h2 : 32 * M₀ ≤ 2 * (2 * (2 ^ J k N * N)) := by omega
  have h700 := (carrier_far C (b (k + 1)) hM₀ (hcold (k + 1)) h2).2
  linarith

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    (hstep : ∀ (k N : ℕ), 32 * 13728 ≤ N →
      swapDefect4D G L.carrier.wilsonPlaq (k : ℝ) N ≤ 1 / 700 →
      swapDefect4D G L.carrier.wilsonPlaq (k : ℝ) (2 * N) ≤ deepBar 1 →
      swapDefect4D G L.carrier.wilsonPlaq ((k : ℝ) + 1) (2 * (2 * N)) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine simple_unboundedCold_of_two_deep_step_along_schedule L (fun _ _ ↦ 0)
    (fun k ↦ (k : ℝ)) (by simp) ?_ (fun B ↦ exists_nat_ge B) ?_
  · simpa using (simple_dobrushin_cold_window G L).1.le
  · intro k N hN h1 h2
    simp only [pow_zero, one_mul, deepBar_zero, zero_add, Nat.cast_add, Nat.cast_one]
      at h1 h2 ⊢
    exact hstep k N hN h1 h2

example : deepBar 1 = 17 / 122500 := by
  unfold deepBar
  norm_num

example : 516 * deepBar 0 = 129 / 175 := by
  rw [deepBar_zero]
  norm_num

example : 1 / 45 - deepBar 1 = 24347 / 1102500 := by
  unfold deepBar
  norm_num

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))] (hcold : swapDefect4D G (charPlaq G R) y (2 * K) ≤ deepBar 1)
    (h : RelativeShiftStep R y y' 0 K) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * K)) ≤ 1 / 45 :=
  swapDefect4D_le_of_relativeShiftStep R hy hy' 0 K hcold h
