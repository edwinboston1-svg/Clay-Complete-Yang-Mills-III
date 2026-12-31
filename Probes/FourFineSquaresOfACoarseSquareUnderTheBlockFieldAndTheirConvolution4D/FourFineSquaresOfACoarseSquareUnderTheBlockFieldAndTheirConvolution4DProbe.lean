import Aperanton.FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D

/-!
# Known answers of `FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D`

K1: with both functions equal to `1` the integral over the shared link is `1`, so the
convolution of the two constants is `1` at every product `A C B`.
K2: with the four functions equal to `1` the statement on the four squares of a coarse square
is the statement that the path block map carries the Haar measure of the fine box to that of
the coarse box: the integral of `F (pathBlockConf U)` is the integral of `F`.
K3: the weight `exp (τ s)` at `τ = 0` and `s = 0` gives the same.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.BondMoveDecimation4D (hconv)
open Aperanton.FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (A B C k : G) :
    hconv G (fun _ : G ↦ (1 : ℝ)) (fun _ : G ↦ (1 : ℝ)) (A * C * B) = 1 := by
  have h := integral_two_fn (G := G) (f := fun _ ↦ (1 : ℝ)) (g := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ rfl) A B C k
  simpa using h.symm

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) (X : Site4D Nc) {a b : Fin 4}
    (hab : a < b) :
    ∫ U : Link4D Nf → G, F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) := by
  have h1 : hconv G (fun _ : G ↦ (1 : ℝ)) (fun _ : G ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    funext x
    simp [hconv]
  have h := integral_four_hol_mul_comp_pathBlockConf (G := G) hNf
    (continuous_const : Continuous (fun _ : G ↦ (1 : ℝ)))
    (continuous_const : Continuous (fun _ : G ↦ (1 : ℝ)))
    (continuous_const : Continuous (fun _ : G ↦ (1 : ℝ)))
    (continuous_const : Continuous (fun _ : G ↦ (1 : ℝ)))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hF X hab
  simpa [h1] using h

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) (X : Site4D Nc) {a b : Fin 4}
    (hab : a < b) :
    ∫ U : Link4D Nf → G, F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) := by
  have h1 : hconv G (fun _ : G ↦ (1 : ℝ)) (fun _ : G ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    funext x
    simp [hconv]
  have h := integral_exp_four_hol_mul_comp_pathBlockConf (G := G) hNf
    (s := fun _ ↦ (0 : ℝ)) continuous_const (fun _ _ ↦ rfl) 0 hF X hab
  simpa [h1] using h
