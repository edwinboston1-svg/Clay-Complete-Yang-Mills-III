import Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D

/-!
# Known answers of
`QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D`

K1: at the setting `β = 0` the energy of the move is zero at every configuration.
K2: for a constant function `c` the quarter holds at every configuration, with no mean taken:
the sum over the fine squares of the coarse planes is `24 c` times the number of the coarse
sites, and the sum over all the fine squares is `96 c` times that number.
K3: so the energy of the move of a constant function is zero at every configuration.
K4: if the curvature along the move is zero on `(0, 1)`, the two ends of the move are equal:
the comparison of the fine boxes at `β` is the comparison of the coarse boxes for the fourfold
convolution at `4β`.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
open Aperanton.Klitys (plaqSum)

/-- K2 as a lemma of this file: the quarter for a constant function. -/
theorem coarsePlaneSum_const_eq {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (c : ℝ)
    (U : Link4D Nf → G) :
    coarsePlaneSum Nc (fun _ : G ↦ c) U = plaqSum (fun _ : G ↦ c) U / 4 := by
  have h1 : coarsePlaneSum Nc (fun _ : G ↦ c) U =
      (Fintype.card (Plaquette4D Nc) : ℝ) * (4 * c) := by
    simp only [coarsePlaneSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h2 : plaqSum (fun _ : G ↦ c) U = (Fintype.card (Plaquette4D Nf) : ℝ) * c := by
    simp only [plaqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Plaquette4D Nf) : ℝ) =
      16 * (Fintype.card (Plaquette4D Nc) : ℝ) := by
    have h : Fintype.card (Plaquette4D Nf) = 16 * Fintype.card (Plaquette4D Nc) := by
      rw [card_plaquette4D, card_plaquette4D]
      simp only [Fin.prod_univ_four, hNf]
      ring
    rw [h]
    push_cast
    ring
  rw [h1, h2, hcard]
  ring

-- K1
example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (s : G → ℝ) (U : Link4D Nf → G) : moveEnergy Nc s 0 U = 0 := by
  unfold moveEnergy
  exact zero_mul _

-- K2
example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (c : ℝ) (U : Link4D Nf → G) :
    coarsePlaneSum Nc (fun _ : G ↦ c) U = plaqSum (fun _ : G ↦ c) U / 4 :=
  coarsePlaneSum_const_eq hNf c U

-- K3
example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (c β : ℝ) (U : Link4D Nf → G) :
    moveEnergy Nc (fun _ : G ↦ c) β U = 0 := by
  unfold moveEnergy
  rw [coarsePlaneSum_const_eq hNf c U]
  ring

-- K4
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    (h0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, moveCurv G s β N t = 0) :
    swapDefect4D G s β (2 * N) = swapDefect4D G (convLog s (4 * β) 0) 1 N := by
  have h := abs_swapDefect4D_sub_convLog_le_of_abs_moveCurv_le G hs hsc hβ N (w := 0)
    (fun t ht ↦ by rw [h0 t ht, abs_zero])
  have h' : |swapDefect4D G s β (2 * N) - swapDefect4D G (convLog s (4 * β) 0) 1 N| ≤ 0 := by
    simpa using h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h')
