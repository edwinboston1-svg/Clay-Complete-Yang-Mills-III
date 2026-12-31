import Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D

/-!
# Known answers of `FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D`

K1: with the constant `1` as the function of the block field, the statement on a fine square
and the block field reads: under the Haar measure of a box of even sides, the mean of a
continuous function of a square is its Haar integral.
K2: at the colder setting `0` the slope of the read tilt at tilt zero is `0`, for every hotter
setting.
K3: at the colder setting `0`, where the curvature of the read tilt is at most `0` on `[0, 1]`,
the box of the side `2N` at `β` reads at most the box of the side `N` at `0`.
K4: at the colder setting `0`, where the curvature of the read tilt is at most `0` on `[0, 1]`,
the statement `ReadCurvStep` holds at every depth (`deepBar (j + 1) ≤ 1/700 ≤ 1/45`).
K5: the slice of the sides `4N` holds `384 N³` links and squares, the count `c` of the first-order
term of the step from the curvature of the read tilt.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ} (hf : Continuous f)
    (p : Plaquette4D Nf) :
    ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) ∂(linkHaar4D G Nf) =
      ∫ g : G, f g ∂(probHaar G) := by
  have h := integral_hol_mul_comp_pathBlockConf (G := G) (Nc := Nc) hNf hf
    (F := fun _ ↦ (1 : ℝ)) continuous_const p
  simpa using h

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ)
    [NeZero N] : readShift G s 0 β N 0 = 0 := by
  rw [readShift_zero G hs 0 β N, zero_mul, neg_zero]

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readCurv G s 0 β N t ≤ 0) :
    swapDefect4D G s β (2 * N) ≤ swapDefect4D G s 0 N := by
  have h := swapDefect4D_le_of_readCurv G hs le_rfl hβ N hw
  linarith

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (j N : ℕ)
    [NeZero N] [NeZero (2 * N)]
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readCurv G (charPlaq G R) 0 β (2 * N) t ≤ 0) :
    ReadCurvStep G R 0 β j N := by
  refine ⟨0, ?_, hw⟩
  have h1 := deepBar_le (j + 1)
  rw [zero_mul, zero_div, add_zero, add_zero]
  linarith

example (N : ℕ) [NeZero N] :
    Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) = 384 * N ^ 3 := by
  have h3 : Fintype.card { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } = 3 := by decide
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, h3]
  simp only [slice4, Fin.prod_univ_three]
  ring
