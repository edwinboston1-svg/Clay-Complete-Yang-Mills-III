import Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D

/-!
# A forged claim on `FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D`

The statement on a list of coarse squares with no hypothesis that the squares of the list are
different. The claim is false: for the list that holds one coarse square twice, the left side
is the statement for the function `f ^ 2` and the list of that one square, which gives the
fourfold convolution of `f ^ 2` at the coarse square, and the right side has the square of the
fourfold convolution of `f`. Staked before the run: the kernel refuses it with one error, an
application type mismatch at the argument where `L.Nodup` is expected.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ}
    (hf : Continuous f) (hfc : ∀ g u : G, f (g * u * g⁻¹) = f u)
    (L : List (Plaquette4D Nc)) {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) :
    ∫ U : Link4D Nf → G, (L.map fun P ↦ fineQuad (Nf := Nf) f P U).prod *
        F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, (L.map fun P ↦ conv4 f (plaquetteHolonomy4D V P)).prod * F V
        ∂(linkHaar4D G Nc) :=
  integral_prod_fineQuad_mul_comp_pathBlockConf hNf hf hfc L hF hF
