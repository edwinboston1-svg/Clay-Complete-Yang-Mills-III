import Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D

/-!
# A forged claim on `CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D`

The statement on two fine squares under a function of the block field, asked of two squares
that are EQUAL in the place of two that are different. The claim is false (for one square and
`f = g` the left side is the integral of `f²` times the integral of `F`, which is not the
square of the integral of `f` times the integral of `F` unless `f` is constant almost
everywhere). Staked before the run: the kernel refuses it with one error, a type mismatch at
the argument that carries the disequality of the two squares.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f g : G → ℝ}
    (hf : Continuous f) (hg : Continuous g) {F : (Link4D Nc → G) → ℝ} (hF : Continuous F)
    {p q : Plaquette4D Nf} (hpq : p = q) :
    ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
        (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) =
      (∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
        ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc)) :=
  integral_hol_mul_hol_mul_comp_pathBlockConf hNf hf hg hF hpq
