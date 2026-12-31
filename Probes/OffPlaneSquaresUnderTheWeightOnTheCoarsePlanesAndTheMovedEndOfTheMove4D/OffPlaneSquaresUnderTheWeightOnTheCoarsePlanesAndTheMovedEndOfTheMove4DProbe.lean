import Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D

/-!
# Known answers of
`OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D`

K1: the numbers of the squares off the coarse planes of the two fine boxes of the side `2N`:
`576 N⁴` on the half box and `1152 N⁴` on the full box. The two boxes hold `768 N⁴` and
`1536 N⁴` squares: three squares of four are off the coarse planes.
K2: for a constant function `c` the sum over the squares off the coarse planes is their number
times `c`, at every configuration.
K3: at the setting `β = 0` the slope and the curvature of the move at its moved end are zero.
K4: with the weight one, a square off the coarse planes has the Haar law: the integral of
`f (U_p)` over the fine box is the Haar integral of `f`.
K5: if the curvature along the move is zero on `(0, 1)`, the slope of the move at its moved
end is zero: `3β · planeShift G s N (4β) = 0`.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
open Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D
open Aperanton.DressedBlockedTheory4D (boxHalf4D_double_eq boxFull4D_double_eq)
open Aperanton.OneStep4D (NoFeel noFeel_const)

-- K1
example (N : ℕ) [NeZero N] :
    (offPlaneCount (boxHalf4D (2 * N)) : ℝ) = 576 * (N : ℝ) ^ 4 ∧
      (offPlaneCount (boxFull4D (2 * N)) : ℝ) = 1152 * (N : ℝ) ^ 4 := by
  have hh := card_plaquette4D_eq_add_offPlaneCount (boxHalf4D_double_eq N)
  have hf := card_plaquette4D_eq_add_offPlaneCount (boxFull4D_double_eq N)
  rw [card_plaquette4D_half, card_plaquette4D_half] at hh
  rw [card_plaquette4D_full, card_plaquette4D_full] at hf
  push_cast at hh hf
  constructor
  · linear_combination (-1 : ℝ) * hh
  · linear_combination (-1 : ℝ) * hf

-- K2
example {G : Type*} [Group G] {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (c : ℝ)
    (U : Link4D Nf → G) : offPlaneSum (fun _ : G ↦ c) U = (offPlaneCount Nf : ℝ) * c := by
  unfold offPlaneSum offPlaneCount
  rw [Finset.sum_const, nsmul_eq_mul]

-- K3
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : ℕ) [NeZero N] :
    moveShift G s 0 N 1 = 0 ∧ moveCurv G s 0 N 1 = 0 := by
  rw [moveShift_one G hs 0 N, moveCurv_one G hs 0 N]
  constructor <;> ring

-- K4
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ} (hf : Continuous f)
    {p : Plaquette4D Nf} (hp : OffPlane p) :
    ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) ∂(linkHaar4D G Nf) =
      ∫ x : G, f x ∂(probHaar G) := by
  have h := integral_hol_mul_of_offPlane hNf hf (Φ := fun _ : Link4D Nf → G ↦ (1 : ℝ))
    continuous_const (fun ℓ _ ↦ noFeel_const ℓ 1) hp
  simp only [mul_one] at h
  rw [h, integral_const, probReal_univ, one_smul, mul_one]

-- K5
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    (h0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, moveCurv G s β N t = 0) :
    3 * β * planeShift G s N (4 * β) = 0 := by
  obtain ⟨a1, a2⟩ := convLog_bracket_of_le_moveCurv G hs hsc hβ N (w := 0)
    (fun t ht ↦ by
      have h3 := h0 t ht
      linarith)
  obtain ⟨b1, b2⟩ := convLog_bracket_of_moveCurv_le G hs hsc hβ N (w := 0)
    (fun t ht ↦ (h0 t ht).le)
  linarith
