import Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D

/-!
# Known answers of `StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D`

K1: `exp (43 * 0) - 1 ≤ 86 * 0`.
K2: the walk with two readings of the colder box gives the statement of the walk with one
reading (`simple_unboundedCold_of_deep_step_below` of the module of the walk at a depth): a step
that holds under the premise on the side `2 (2 ^ J N * N)` alone holds under both premises.
K3: the family bound at the boxes for the empty family reads `0 ≤ 6 * (0 * _)`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold
open Aperanton.TraceRung (slice4)
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D
open Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D

example : Real.exp (43 * (0 : ℝ)) - 1 ≤ 86 * 0 :=
  exp_fortythree_mul_sub_one_le le_rfl (by norm_num)

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (J : ℕ → ℕ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          swapDefect4D G L.carrier.wilsonPlaq β_f (2 * (2 * (2 ^ J N * N))) ≤ 1 / 45)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  simple_unboundedCold_of_two_deep_step_below L J hΔ fun β_f N hN hβ ↦ by
    obtain ⟨β_c, h1, h2, h3⟩ := hstep β_f N hN hβ
    exact ⟨β_c, h1, h2, fun _ h ↦ h3 h⟩

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {a : ℝ}
    (ha : swapDefect4D G (charPlaq G R) β N ≤ a) (ha40 : a ≤ 1 / 40) :
    (0 : ℝ) ≤ 6 * (0 * (Real.exp (43 * a) - 1)) := by
  have h := box_twoSliceFn_family_mean_shift_of_le G R hβ N ha ha40 (∅ : Finset ℕ)
    (fun _ _ _ ↦ 0) (by simp) (by simp) (by simp) (fun _ ↦ 0) (by simp) (fun _ ↦ 0) (by simp)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  rw [Finset.sum_empty, Finset.sum_empty, abs_zero] at h
  exact h
