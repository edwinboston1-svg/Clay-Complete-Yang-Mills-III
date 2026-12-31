import Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D

/-!
# Known answers of `ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D`

K1: the two quotients `(1 + 1/10) / (1 + 1/10) = 1` and `(1 - 1/10) / (1 + 0) = 9/10` differ by
`1/10`, under `3 * (1 * (1/10))`.
K2: the box function of four dimensions vanishes at zero under the linear bound.
K3: the statement for one slice at the constant function `1` on two equal circles gives the
known sign of the comparison, `1 ≤ exp (exactAxis0Defect G R β N Ms)`.
K4: on one level the two normalised sums are equal, and the bound at `η = 0` is zero.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D

example : |((1 : ℝ) + 1 / 10) / (1 + 1 / 10) - (1 + -(1 / 10)) / (1 + 0)| ≤
    3 * (1 * (1 / 10)) :=
  abs_div_sub_div_le (abs_le.mpr ⟨by norm_num, by norm_num⟩)
    (abs_le.mpr ⟨by norm_num, by norm_num⟩) (abs_le.mpr ⟨by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : SwapDefectChain.q0_4d 0 ≤ 43 * 0 := (q0_4d_le_mul le_rfl (by norm_num)).2

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (N : ℕ) [NeZero N] :
    1 ≤ Real.exp (exactAxis0Defect G R β N Ms) := by
  have h := wilson_sliceFn_mean_shift G R hβ Ms N (N + 1) (N + 1) (o := fun _ ↦ (1 : ℝ))
    (C := 1) continuous_const (fun _ _ ↦ rfl) (fun _ ↦ by simp) le_rfl le_rfl 0 0
  have h1 : (0 : ℝ) ≤ 3 * (1 * (Real.exp (exactAxis0Defect G R β N Ms) - 1)) :=
    le_trans (abs_nonneg _) h
  linarith

example (c : ℝ) (hc : 0 ≤ c) (w s₁ s₂ : ℕ) :
    |(∑ _i : Unit, c * (1 : ℝ) ^ s₂) / (∑ _i : Unit, (1 : ℝ) ^ (w + 1 + s₂)) -
        (∑ _i : Unit, c * (1 : ℝ) ^ s₁) / (∑ _i : Unit, (1 : ℝ) ^ (w + 1 + s₁))| ≤
      3 * (c * 0) :=
  abs_frame_mean_sub_le (x := fun _ ↦ 1) (q := fun _ ↦ c) (N := 0) (fun _ ↦ zero_le_one)
    (fun _ ↦ le_rfl) () rfl (fun _ ↦ by rw [mul_one, abs_of_nonneg hc])
    (by simp [Aperanton.TransferClusterBound.rsum]) w s₁ s₂ (Nat.zero_le _) (Nat.zero_le _)
