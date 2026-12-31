import Aperanton.StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D

/-!
# Known answers of `StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D`

K1: the mean at tilt zero of Wilson's weight of a constant function `c` is `c`.
K2: at the empty family of terms the step from terms of slabs with the curvature of the tilt
reads `A(y'; 4N) ≤ A(y; 2N) + 2 κ_h - κ_f + w / 2`: the first-order part is zero.
K3: the statement `SlabTermCurvatureStep R y y' σ δ K` at the factor `σ = 6 (exp (43 r) - 1)`
itself gives `A(y'; 4K) ≤ A(y; 2K) + δ`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TraceRung (slice4)
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
open Aperanton.StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (y c : ℝ) :
    tiltMean G (wilsonBoltzmann4D s y) (fun _ : Link4D N → G ↦ c) 0 = c := by
  rw [tiltMean_wilson_zero G y (fun _ : Link4D N → G ↦ c), ymExpect4D_const G hs y N c]

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {r : ℝ} (hr : swapDefect4D G (charPlaq G R) y N ≤ r) (hr40 : r ≤ 1 / 40)
    {Ph : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N)))) {κh κf w : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp κh * wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp κf * wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltVar G (wilsonBoltzmann4D (charPlaq G R) y)
          (fun V : Link4D (cons4 (2 * N) (slice4 N)) → G ↦
            ∑ i ∈ (∅ : Finset ℕ), (fun _ _ ↦ (0 : ℝ)) i V) t -
        tiltVar G (wilsonBoltzmann4D (charPlaq G R) y)
          (fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
            ∑ i ∈ (∅ : Finset ℕ),
              ((fun _ _ ↦ (0 : ℝ)) i (pullConfig ((fun _ ↦ (0 : ZMod (2 * N))) i)
                  ((fun _ ↦ (0 : ZMod (2 * (2 * N)))) i) V) +
                (fun _ _ ↦ (0 : ℝ)) i (pullConfig ((fun _ ↦ (0 : ZMod (2 * N))) i)
                  ((fun _ ↦ (0 : ZMod (2 * (2 * N)))) i) V))) t ≤ w) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) y (2 * N) + (2 * κh - κf + w / 2) := by
  have h := comparison_step_le_of_slab_terms_and_curvature G R hy hy' N hr hr40 hIh hIf
    (∅ : Finset ℕ) (fun _ ↦ 0) (by simp) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
    (by simp) (by simp) (by simp) (fun _ ↦ 0) (by simp) (κh := κh) (κf := κf) (w := w)
    (fun V ↦ by rw [Finset.sum_empty, add_zero]; exact hup V)
    (fun V ↦ by rw [Finset.sum_empty, add_zero]; exact hlo V) hw
  rw [Finset.sum_empty, zero_mul, mul_zero, add_zero] at h
  exact h

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {y y' δ r : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))] (hr : swapDefect4D G (charPlaq G R) y K ≤ r) (hr40 : r ≤ 1 / 40)
    (h : SlabTermCurvatureStep R y y' (6 * (Real.exp (43 * r) - 1)) δ K) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * K)) ≤
      swapDefect4D G (charPlaq G R) y (2 * K) + δ :=
  swapDefect4D_le_of_slabTermCurvatureStep R hy hy' K hr hr40 (le_refl _) h
