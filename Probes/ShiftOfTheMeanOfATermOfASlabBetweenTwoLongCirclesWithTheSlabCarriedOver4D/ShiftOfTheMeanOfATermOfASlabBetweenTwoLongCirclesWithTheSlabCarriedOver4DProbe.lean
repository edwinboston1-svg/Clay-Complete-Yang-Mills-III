import Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D

/-!
# Known answers of `ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D`

K1: from the circle of 8 stops at the time 6 to the circle of 12 stops at the time 5, the time
`1 = 6 + 3` (past the end of the first circle) is carried to `8 = 5 + 3`.
K2: from the circle of 8 stops at 3 to the circle of 12 stops at 10, the time `6 = 3 + 3` is
carried to `1 = 10 + 3` (past the end of the second circle).
K3: the way back on a time of a segment that fits both circles: `6 = 3 + 3` goes to `8` and
comes back to `6`.
K4: the way back fails beyond the shorter circle: on the circle of 12 stops the time
`2 = 5 + 9` is carried to `4 = 3 + 9` of the circle of 8 stops and comes back as `6`.
K5: a configuration that is one element at every link is pulled back to the same.
K6: for a constant function the carried mean and the mean are equal, and the bound of
`wilson_slabTerm_mean_shift` at the constant function `c` reads `|c - c| ≤ 3 |c| (exp A - 1)`.
K7: the family bound at the empty family.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SlabTwoSliceReduction4D
open Aperanton.TraceRung (slice4)
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D

example : timeMap (6 : ZMod 8) (5 : ZMod 12) (1 : ZMod 8) = (8 : ZMod 12) := by decide

example : timeMap (3 : ZMod 8) (10 : ZMod 12) (6 : ZMod 8) = (1 : ZMod 12) := by decide

example : timeMap (5 : ZMod 12) (3 : ZMod 8) (timeMap (3 : ZMod 8) (5 : ZMod 12) 6) = 6 := by
  decide

example : timeMap (3 : ZMod 8) (5 : ZMod 12) (timeMap (5 : ZMod 12) (3 : ZMod 8) 2) = 6 := by
  decide

example {G : Type} {L L' : ℕ} {Ms : Fin 3 → ℕ} (a : ZMod L) (a' : ZMod L') (g : G) :
    pullConfig (Ms := Ms) a a' (fun _ ↦ g) = fun _ ↦ g := rfl

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (N : ℕ) [NeZero N] (L₁ L₂ : ℕ) [NeZero L₁]
    [NeZero L₂] (n : ℕ) (h₁ : N + (n + 1) ≤ L₁) (h₂ : N + (n + 1) ≤ L₂)
    (a₁ : ZMod L₁) (a₂ : ZMod L₂) (c : ℝ) :
    |c - c| ≤ 3 * (|c| * (Real.exp (exactAxis0Defect G R β N Ms) - 1)) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have h := wilson_slabTerm_mean_shift G R hβ Ms N L₁ L₂ n h₁ h₂ a₁ a₂
    (F := fun _ ↦ c) continuous_const (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (C := |c|)
    (fun _ ↦ le_refl _)
  rw [ymExpect4D_const G hs β (cons4 L₂ Ms) c, ymExpect4D_const G hs β (cons4 L₁ Ms) c] at h
  exact h

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr40 : r ≤ 1 / 40) :
    (0 : ℝ) ≤ 6 * (0 * (Real.exp (43 * r) - 1)) := by
  have h := box_slabTerm_family_mean_shift_of_le G R hβ N hr hr40 (∅ : Finset ℕ) (fun _ ↦ 0)
    (by simp) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (by simp) (by simp) (by simp)
    (fun _ ↦ 0) (by simp)
  rw [Finset.sum_empty, Finset.sum_empty, abs_zero] at h
  exact h
