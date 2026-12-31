import Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D

/-!
# Known answers of `StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D`

K1: `sub_le_of_deriv_le_on_unit` at `g t = 3 * t`, `σ = 3` reads `3 * 1 - 3 * 0 ≤ 3`: the two
sides are equal, so the bound is attained.
K2: the mean of the function `0` at tilt zero is `0`, for any weight.
K3: with the same box, the same weight and the same function in both places, the statement on
the tilted totals of two boxes reads: the logarithm of the tilted total rises from `t = 0` to
`t = 1` by at most a bound of the tilted mean on `[0, 1]`.
K4: the tilted mean at `t = 1` is at least the tilted mean at `t = 0`.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D

example : (3 : ℝ) * 1 - 3 * 0 ≤ 3 :=
  sub_le_of_deriv_le_on_unit (g := fun t : ℝ ↦ 3 * t) (g' := fun _ : ℝ ↦ 3)
    (fun t ↦ by simpa using (hasDerivAt_id' t).const_mul (3 : ℝ)) (fun _ _ ↦ le_rfl)

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (C : (Link4D N → G) → ℝ) : tiltMean G C (fun _ ↦ 0) 0 = 0 := by
  rw [tiltMean_zero]
  simp

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {C X : (Link4D N → G) → ℝ} (hC : Continuous C) (hX : Continuous X) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) {σ : ℝ}
    (hσ : ∀ t ∈ Set.Icc (0 : ℝ) 1, tiltMean G C X t ≤ σ) :
    Real.log (tiltMom G C X 0 1) - Real.log (tiltMom G C X 0 0) ≤ σ := by
  have h := two_log_tiltMom_sub_le_of_meanShift G hC hX hC0 hZ hC hX hC0 hZ (σ := σ)
    (fun t ht ↦ by linarith [hσ t ht])
  linarith

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {C X : (Link4D N → G) → ℝ} (hC : Continuous C) (hX : Continuous X) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) :
    tiltMean G C X 0 ≤ tiltMean G C X 1 :=
  tiltMean_mono G hC hX hC0 hZ zero_le_one
