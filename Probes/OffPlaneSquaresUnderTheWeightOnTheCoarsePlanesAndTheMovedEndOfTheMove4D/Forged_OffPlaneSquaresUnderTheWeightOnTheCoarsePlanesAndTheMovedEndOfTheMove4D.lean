import Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D

/-!
# A forged claim on
`OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D`

The Haar law of a fine square under a weight that no link with two odd coordinates moves,
claimed for EVERY fine square. The module proves it for the squares off the coarse planes
(`OffPlane p`). For a square `p` of a coarse plane the claim is false: with `f` continuous of
Haar integral zero and not zero, the function `Φ U = f (U_p)` does not change under the left
translations of those links (`hol_linkMul_of_twoOdd`), and the claim would read
`∫ f (U_p)² = (∫ f) · ∫ Φ = 0`, where the integral on the left is the Haar integral of `f²`.
Staked before the run: the kernel refuses it with one error, an application type mismatch at
the argument where the square is asked to be off the coarse planes (`Continuous f` given where
`OffPlane p` is expected).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D
open Aperanton.OneStep4D (NoFeel)

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ} (hf : Continuous f)
    {Φ : (Link4D Nf → G) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ ℓ : Link4D Nf, TwoOddLink ℓ → NoFeel ℓ Φ) (p : Plaquette4D Nf) :
    ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) * Φ U ∂(linkHaar4D G Nf) =
      (∫ x : G, f x ∂(probHaar G)) * ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf) :=
  integral_hol_mul_of_offPlane hNf hf hΦc hΦ hf
