import Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D

/-!
# Known answers of `FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D`

K1: for the empty list of coarse squares the statement on a list is the statement that the
path block map carries the Haar measure of the fine box to that of the coarse box: the
integral of `F (pathBlockConf U)` is the integral of `F`.
K2: for the list of one coarse square the statement on a list is the statement of
`integral_four_hol_mul_comp_pathBlockConf` with the four functions equal.
K3: for a constant function `c` the product at the four fine squares of a coarse square is
`c ^ 4`, and so is the fourfold convolution.
K4: at the tilt `τ = 0` the class function `convLog s 0 b` is `b s`.
K5: at the tilt `τ = 0` the comparison along the tilt by the fine squares of the coarse planes
is the comparison of the coarse boxes at the setting `b`: for `0 ≤ b`,
`swapDefect4D G (convLog s 0 b) 1 N = swapDefect4D G s b N`, the value of
`envDefect_zero` with `integral_coarseRead`.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.BondMoveDecimation4D (hconv)
open Aperanton.FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D (swapDefect4D_eq_logs)
open Aperanton.DressedBlockedTheory4D (boxHalf4D_double_eq boxFull4D_double_eq)

-- K1
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ}
    (hf : Continuous f) (hfc : ∀ g u : G, f (g * u * g⁻¹) = f u)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) :
    ∫ U : Link4D Nf → G, F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) := by
  have h := integral_prod_fineQuad_mul_comp_pathBlockConf (Nf := Nf) hNf hf hfc []
    List.nodup_nil hF
  simpa using h

-- K2
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ}
    (hf : Continuous f) (hfc : ∀ g u : G, f (g * u * g⁻¹) = f u)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) (X : Site4D Nc) {a b : Fin 4}
    (hab : a < b) :
    ∫ U : Link4D Nf → G,
        f (plaquetteHolonomy4D U (dblSite4D X, ⟨(a, b), hab⟩)) *
            f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) a, ⟨(a, b), hab⟩)) *
          (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) b, ⟨(a, b), hab⟩)) *
              f (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D X) a) b, ⟨(a, b), hab⟩)) *
            F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G,
        hconv G (hconv G f f) (hconv G f f) (plaquetteHolonomy4D V (X, ⟨(a, b), hab⟩)) * F V
          ∂(linkHaar4D G Nc) := by
  have h := integral_prod_fineQuad_mul_comp_pathBlockConf (Nf := Nf) hNf hf hfc
    [(X, ⟨(a, b), hab⟩)] (List.nodup_singleton _) hF
  simpa [fineQuad, conv4, mul_assoc] using h

-- K3
example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (c : ℝ) (P : Plaquette4D Nc)
    (U : Link4D Nf → G) : fineQuad (fun _ : G ↦ c) P U = c ^ 4 := by
  unfold fineQuad
  ring

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (c : ℝ) (g : G) :
    conv4 (fun _ : G ↦ c) g = c ^ 4 := by
  have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
  have h1 : ∀ a b : ℝ, hconv G (fun _ : G ↦ a) (fun _ : G ↦ b) = fun _ ↦ a * b := by
    intro a b
    funext x
    simp [hconv]
  unfold conv4
  rw [h1, h1]
  change c * c * (c * c) = c ^ 4
  ring

-- K4
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (b : ℝ) (g : G) :
    convLog s 0 b g = b * s g := by
  have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
  have h1 : hconv G (fun _ : G ↦ (1 : ℝ)) (fun _ : G ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    funext x
    simp [hconv]
  simp [convLog, conv4, h1]

-- K5
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {b : ℝ} (hb : 0 ≤ b) (N : ℕ) [NeZero N] :
    swapDefect4D G (convLog s 0 b) 1 N = swapDefect4D G s b N := by
  rw [← envDefect_coarsePlaneSum_coarseRead G hs hsc 0 b N, envDefect_zero,
    integral_coarseRead G (boxHalf4D N) (boxHalf4D_double_eq N) hs b,
    integral_coarseRead G (boxFull4D N) (boxFull4D_double_eq N) hs b]
  exact (swapDefect4D_eq_logs (G := G) s hb N).symm
