import Aperanton.CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D

/-!
# Known answers of
`CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D`

K1: with the function `H = 1` the statement on the mean of the squares of the coarse planes
times `H` gives back the quarter of the mean of root 1498:
`⟨coarsePlaneSum Nc f⟩ = ⟨plaqSum f⟩ / 4`.
K2: at the setting `β = 0` the curvature of the move at tilt zero is zero.
K3: where the curvature of the tilt by the squares of the coarse planes is a sixteenth of the
curvature of the comparison in the setting, the curvature of the move at tilt zero is zero.
K4: at the setting `β = 0` the variance of the energy of the move under Wilson's weight is
zero.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
open Aperanton.CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D
open Aperanton.Klitys (plaqSum defectCurvature)

-- K1
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {f : G → ℝ} (hf : Continuous f) :
    ymExpect4D G s β Nf (coarsePlaneSum Nc f) = ymExpect4D G s β Nf (plaqSum f) / 4 := by
  have h := ymExpect4D_coarsePlaneSum_mul (Nc := Nc) hNf hs β hf
    (H := fun _ : Link4D Nf → G ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ rfl)
  simp only [mul_one] at h
  exact h

-- K2
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : ℕ) [NeZero N] :
    moveCurv G s 0 N 0 = 0 := by
  rw [moveCurv_zero G hs 0 N]
  ring

-- K3
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ)
    [NeZero N] (h : wilsonPlaneCurv G s β N 0 = defectCurvature s β (2 * N) / 16) :
    moveCurv G s β N 0 = 0 := by
  rw [moveCurv_zero G hs β N, h]
  ring

-- K4
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) :
    tiltVar G (wilsonBoltzmann4D s 0) (moveEnergy Nc (Nf := Nf) s 0) 0 = 0 := by
  rw [tiltVar_moveEnergy_zero G hNf hs 0]
  ring
