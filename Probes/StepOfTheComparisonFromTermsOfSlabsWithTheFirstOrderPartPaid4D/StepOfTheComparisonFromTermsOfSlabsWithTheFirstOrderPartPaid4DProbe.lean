import Aperanton.StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D

/-!
# Known answers of `StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D`

K1: for any two energies that are zero, a bound `κ_h` of the remainder of the coarse half box
from above and a bound `κ_f` of the remainder of the coarse full box from below give
`tiltSlope G (charPlaq G R) a β b (2N) 0 ≤ 2 κ_h - κ_f` (the answer of root 1476 at the empty
family, here through `tiltSlope_zero_le_of_energy_sandwich`).
K2: the same through `tiltSlope_zero_le_of_slab_sandwich` at the empty family of terms.
K3: the first-order part at the empty family: the right side is zero.
K4: one constant term `c` at the slab `q`, with two copies on the full box: the first-order
part is `|2 c - (c + c)| = 0`, and the bound reads `0 ≤ 6 |c| (exp (43 r) - 1)`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.TraceRung (slice4)
open Aperanton.SlabTwoSliceReduction4D (slabClosed)
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
open Aperanton.StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (a β b : ℝ)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {κh κf : ℝ}
    (hup : ∀ V : Link4D (cons4 (2 * N) (slice4 N)) → G,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V ≤ κh)
    (hlo : ∀ V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G,
      κf ≤ polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V) :
    tiltSlope G (charPlaq G R) a β b (2 * N) 0 ≤ 2 * κh - κf := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have h := tiltSlope_zero_le_of_energy_sandwich G R a β b N
    (Eh := fun _ ↦ 0) (Ef := fun _ ↦ 0) continuous_const continuous_const (κh := κh) (κf := κf)
    (fun V ↦ by rw [add_zero]; exact hup V) (fun V ↦ by rw [add_zero]; exact hlo V)
  rw [ymExpect4D_const G hs b (cons4 (2 * N) (slice4 N)) 0,
    ymExpect4D_const G hs b (cons4 (2 * (2 * N)) (slice4 N)) 0] at h
  linarith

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
  have h := tiltSlope_zero_le_of_slab_sandwich G R hb a β N hr hr40 (∅ : Finset ℕ) (fun _ ↦ 0)
    (by simp) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (by simp) (by simp) (by simp)
    (fun _ ↦ 0) (by simp) (κh := κh) (κf := κf)
    (fun V ↦ by rw [Finset.sum_empty, add_zero]; exact hup V)
    (fun V ↦ by rw [Finset.sum_empty, add_zero]; exact hlo V)
  rw [Finset.sum_empty, zero_mul, mul_zero, add_zero] at h
  exact h

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr40 : r ≤ 1 / 40) :
    (6 : ℝ) * ((∑ _i ∈ (∅ : Finset ℕ),(0 : ℝ)) * (Real.exp (43 * r) - 1)) = 0 ∧
      |2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N))
            (fun _ ↦ ∑ _i ∈ (∅ : Finset ℕ),(0 : ℝ)) -
          ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
            (fun _ ↦ ∑ _i ∈ (∅ : Finset ℕ),((0 : ℝ) + 0))| ≤ 0 := by
  have h := abs_two_mul_mean_sub_mean_of_slab_terms G R hβ N hr hr40 (∅ : Finset ℕ)
    (fun _ ↦ 0) (by simp) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (by simp) (by simp)
    (by simp) (fun _ ↦ 0) (by simp)
  have h0 : (6 : ℝ) * ((∑ _i ∈ (∅ : Finset ℕ),(0 : ℝ)) * (Real.exp (43 * r) - 1)) = 0 := by
    rw [Finset.sum_empty, zero_mul, mul_zero]
  exact ⟨h0, h.trans (le_of_eq h0)⟩

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr40 : r ≤ 1 / 40) (hN : 0 + 1 ≤ N)
    (q : ZMod (2 * N)) (p p' : ZMod (2 * (2 * N))) (c : ℝ) :
    |2 * c - (c + c)| ≤ 6 * (|c| * (Real.exp (43 * r) - 1)) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have h := abs_two_mul_mean_sub_mean_of_slab_terms G R hβ N hr hr40 ({0} : Finset ℕ)
    (fun _ ↦ 0) (fun _ _ ↦ hN) (fun _ ↦ q) (fun _ ↦ p) (fun _ ↦ p') (fun _ _ ↦ c)
    (fun _ _ ↦ continuous_const) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ ↦ |c|)
    (fun _ _ _ ↦ le_refl _)
  simp only [Finset.sum_singleton] at h
  rw [ymExpect4D_const G hs β (cons4 (2 * N) (slice4 N)) c,
    ymExpect4D_const G hs β (cons4 (2 * (2 * N)) (slice4 N)) (c + c)] at h
  exact h
