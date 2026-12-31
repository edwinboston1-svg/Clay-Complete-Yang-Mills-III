import Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D

/-!
# Known answers of `CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D`

K1: the slice of the spatial sides `4` has `4 ^ 3 = 64` sites, three links and three planes at
each: `192` links and `192` plaquettes.
K2: at the coupling `1` and a carrier of dimension `2` the bound of a layer of that slice is
`384 * 5 = 1920`.
K3: at the coupling `0` the bound of a layer is `0`, and the layer, which lies between `0` and
its bound, is `0` at every time and every configuration.
K4: the statement on the sums over the two circles at `N = 1`, with `A = 0`, `B = 1`, the terms
`(0, 1)` on the circle of two steps and `(0, -1, -1, -1)` on the circle of four: its four
premises hold, the difference of the two sums is `4`, and the bound `(2N + 1) A + (2N + 2) B`
is `4`. The bound is attained.
K5: at `N = 4` the exponent `(N - 4) / N` is `0`: for every reading `r ≤ 1/86` of the box of
the side `4` the curvature of the comparison of the side `8` is at most
`589824 * 4 ^ 7 * (44 * 4 + 35) * (2d + 1) ^ 2`.
K6: the statement on the two sums with no premise on the term at the distance `N` is false: at
`N = 1`, with `A = B = 0`, the terms `(0, 100)` on the circle of two steps and `0` on the
circle of four, the three other premises hold and the difference of the two sums is `100`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.PlaquetteWordTrace4D Aperanton.WordVarianceCluster4D
open Aperanton.HilbertSchmidtThermalShift4D Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.SlabPolynomialCluster4D
open Aperanton.TraceRung (slice4)
open Aperanton.Klitys (defectCurvature)
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D

/-- K1. -/
example : Fintype.card (Link3D (slice4 1)) = 192 ∧
    Fintype.card (Plaquette3D (slice4 1)) = 192 := by
  simpa using card_link3D_and_plaquette3D_slice4 1

/-- K2. -/
example : layC 1 2 (slice4 1) = 1920 := by
  rw [layC_slice4]
  norm_num

/-- K3. -/
example {G : Type*} [Group G] [TopologicalSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]
    {d : ℕ} (R : ContUnitaryRep G d) {L : ℕ} [NeZero L] (τ : ZMod L)
    (U : Link4D (cons4 L Ms) → G) : lay G R 0 L Ms τ U = 0 := by
  have h := lay_bounds G R (le_refl (0 : ℝ)) τ U
  have hc : layC 0 d Ms = 0 := by simp [layC]
  rw [hc] at h
  exact le_antisymm h.2 h.1

/-- K4, the premises. -/
example := sum_half_sub_sum_full_le 1 le_rfl (fun i : ℕ ↦ if i = 1 then (1 : ℝ) else 0)
    (fun i : ℕ ↦ if 1 ≤ i ∧ i ≤ 3 then (-1 : ℝ) else 0) (A := 0) (B := 1) le_rfl zero_le_one
    (fun i hi ↦ by
      have h0 : i = 0 := by omega
      subst h0
      norm_num)
    (fun i h1 h2 ↦ by omega)
    (by norm_num)
    (fun i h1 h2 ↦ by
      have h3 : i ≤ 3 := by omega
      simp [h1, h3])

/-- K4, the difference of the two sums and the bound. -/
example :
    ∑ i ∈ Finset.range (2 * 1), (if i = 1 then (1 : ℝ) else 0) -
        ∑ i ∈ Finset.range (2 * (2 * 1)), (if 1 ≤ i ∧ i ≤ 3 then (-1 : ℝ) else 0) = 4 ∧
      (2 * ((1 : ℕ) : ℝ) + 1) * 0 + (2 * ((1 : ℕ) : ℝ) + 2) * 1 = 4 := by
  constructor
  · norm_num [Finset.sum_range_succ]
  · norm_num

/-- K5. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    [NeZero (4 : ℕ)] [NeZero (2 * 4 : ℕ)] [NeZero (2 * (2 * 4) : ℕ)] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β 4 ≤ r) (hr86 : r ≤ 1 / 86) :
    defectCurvature (charPlaq G R) β (2 * 4) ≤
      589824 * (4 : ℝ) ^ 7 * (44 * 4 + 35) * (2 * (d : ℝ) + 1) ^ 2 := by
  have h := defectCurvature_le_of_le G R hβ 4 (le_refl 4) hr hr86
  have e4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [e4] at h
  have e : ((4 : ℝ) - 4) / 4 = 0 := by norm_num
  rw [e, Real.rpow_zero, mul_one] at h
  exact h

/-- K6. -/
example : ¬ ∀ ch cf : ℕ → ℝ, (∀ i, i < 1 → ch i - cf i ≤ 0) →
    (∀ i, 1 + 1 ≤ i → i < 2 * 1 → ch i - cf (i + 2 * 1) ≤ 0) →
    (∀ i, 1 ≤ i → i ≤ 3 * 1 → -cf i ≤ 0) →
    ∑ i ∈ Finset.range (2 * 1), ch i - ∑ i ∈ Finset.range (2 * (2 * 1)), cf i ≤ 0 := by
  intro h
  have h' := h (fun i ↦ if i = 1 then 100 else 0) (fun _ ↦ 0)
    (fun i hi ↦ by
      have h0 : i = 0 := by omega
      subst h0
      norm_num)
    (fun i h1 h2 ↦ by omega) (fun i _ _ ↦ by norm_num)
  norm_num [Finset.sum_range_succ] at h'
