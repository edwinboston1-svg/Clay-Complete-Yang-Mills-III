import Aperanton.StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D

/-!
# Known answers of `StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D`

K1: where the shift of the mean along the read tilt is at most `0` on `[0, 1)`, the relative form
holds at every depth, with the rate `0` (`exp 0 = 1 < 2 ^ j + 1`).
K2: where the shift is at most `0` on `[0, 1]`, the first-order form holds at every depth, with
`Λ = 0` (`deepBar (j + 1) ≤ 1/700 ≤ 1/46`).
K3: with `Λ = 0` and `w = 1/46` the first-order step reads: a box of the side `N` at `b` that is
at most `1/46`, and a shift at most `0` on `[0, 1]`, give the box of the side `2N` at `β` at most
`1/45`.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (b β : ℝ) (j N : ℕ) [NeZero N]
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, readShift G s b β N t ≤ 0) : ReadShiftStep G s b β j N := by
  refine ⟨0, le_rfl, ?_, fun t ht _ _ ↦ ?_⟩
  · rw [Real.exp_zero]
    have : (0 : ℝ) < 2 ^ j := by positivity
    linarith
  · rw [zero_mul]
    exact h t ht

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (b β : ℝ) (j N : ℕ) [NeZero N]
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, readShift G s b β N t ≤ 0) :
    ReadShiftFirstOrderStep G s b β j N := by
  refine ⟨0, ?_, fun t ht ↦ ?_⟩
  · rw [Real.exp_zero, mul_one]
    have := deepBar_le (j + 1)
    linarith
  · rw [zero_mul]
    exact h t ht

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b β : ℝ} (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] (hcold : swapDefect4D G s b N ≤ 1 / 46)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, readShift G s b β N t ≤ 0) :
    swapDefect4D G s β (2 * N) ≤ 1 / 45 :=
  swapDefect4D_le_of_readShift_first_order (Λ := 0) hs hb hβ N hcold
    (by rw [Real.exp_zero, mul_one]) (fun t ht ↦ by rw [zero_mul]; exact h t ht)
