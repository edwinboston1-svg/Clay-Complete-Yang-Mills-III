import Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D

/-!
# Known answers of `RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D`

K1: with the same box, the same weight and the same function in both places, the comparison of
the two tilted weights at tilt zero is `2 log Z - log Z = log Z`, `Z` the integral of the weight.
K2: in the same setting its derivative at every tilt is `2 m - m = m`, the tilted mean.
K3: with the function `0` in both places the comparison at tilt one is the comparison at tilt
zero: for the same box and weight it is `log Z` again.
K4: in the setting of K1 the first-order law reads: if the tilted mean is at most
`Λ (exp D - 1)` on `[0, 1]`, then `1 - exp (-D 1) ≤ (1 - exp (-D 0)) exp Λ`.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (C X : (Link4D N → G) → ℝ) :
    envDefect G C X C X 0 = Real.log (∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) := by
  rw [envDefect_zero]
  ring

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {C X : (Link4D N → G) → ℝ} (hC : Continuous C) (hX : Continuous X) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) (t : ℝ) :
    HasDerivAt (envDefect G C X C X) (tiltMean G C X t) t := by
  have h := hasDerivAt_envDefect G hC hX hC0 hZ hC hX hC0 hZ t
  have e : 2 * tiltMean G C X t - tiltMean G C X t = tiltMean G C X t := by ring
  rw [e] at h
  exact h

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (C : (Link4D N → G) → ℝ) :
    envDefect G C (fun _ ↦ 0) C (fun _ ↦ 0) 1 =
      Real.log (∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) := by
  rw [envDefect_one]
  simp only [Real.exp_zero, one_mul]
  ring

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {C X : (Link4D N → G) → ℝ} (hC : Continuous C) (hX : Continuous X) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) {Λ : ℝ}
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      tiltMean G C X t ≤ Λ * (Real.exp (envDefect G C X C X t) - 1)) :
    1 - Real.exp (-envDefect G C X C X 1) ≤
      (1 - Real.exp (-envDefect G C X C X 0)) * Real.exp Λ :=
  one_sub_exp_neg_envDefect_le_mul_exp G hC hX hC0 hZ hC hX hC0 hZ
    (fun t ht ↦ by linarith [hbd t ht])
