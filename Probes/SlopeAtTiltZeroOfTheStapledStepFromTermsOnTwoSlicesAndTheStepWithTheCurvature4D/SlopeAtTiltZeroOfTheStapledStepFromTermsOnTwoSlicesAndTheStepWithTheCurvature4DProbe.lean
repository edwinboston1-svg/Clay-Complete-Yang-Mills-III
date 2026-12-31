import Aperanton.SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D

/-!
# Known answers of `SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D`

K1: with no terms, constants alone: if the remainder of the coarse half box is at most `κ_h` and
the remainder of the coarse full box at least `κ_f` at every configuration, the slope at tilt
zero is at most `2 κ_h - κ_f` (the statement at the empty family; the slope is
`2 ⟨R_h⟩ - ⟨R_f⟩`).
K2: the mean of the remainder carried along the equality of a box with itself.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.TraceRung (slice4)
open Aperanton.SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {b : ℝ} (hb : 0 ≤ b)
    (a β : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {r κh κf : ℝ}
    (hr : swapDefect4D G (charPlaq G R) b N ≤ r) (hr40 : r ≤ 1 / 40)
    (hup : ∀ V : Link4D (cons4 (2 * N) (slice4 N)) → G,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V ≤ κh)
    (hlo : ∀ V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G,
      κf ≤ polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V) :
    tiltSlope G (charPlaq G R) a β b (2 * N) 0 ≤ 2 * κh - κf := by
  have h := tiltSlope_zero_le_of_twoSlice_sandwich G R hb a β N hr hr40 (∅ : Finset ℕ)
    (fun _ _ _ ↦ 0) (by simp) (by simp) (by simp) (fun _ ↦ 0) (by simp) (fun _ ↦ 0) (by simp)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (κh := κh) (κf := κf)
    (fun V ↦ by rw [Finset.sum_empty, add_zero]; exact hup V)
    (fun V ↦ by rw [Finset.sum_empty, add_zero]; exact hlo V)
  rw [Finset.sum_empty, zero_mul, mul_zero, add_zero] at h
  exact h

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a β b : ℝ) :
    ymExpect4D G s b Nc (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b) =
      ymExpect4D G s b Nc (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b) :=
  ymExpect4D_polymerRem_stapled_congr_coarse G rfl s a β b
