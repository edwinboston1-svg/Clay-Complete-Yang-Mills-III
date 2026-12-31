import Aperanton.FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D

/-!
# A forged claim on `FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D`

The statement on the four fine squares of a coarse square with no hypothesis that the function
`f₁₀` is a class function. The claim is false: the left side does not change when `f₁₀` is
replaced by its average over the conjugations, the right side does for a suitable `F`. Staked
before the run: the kernel refuses it with one error, an application type mismatch at the
argument that carries the class property of `f₁₀`.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.BondMoveDecimation4D (hconv)
open Aperanton.FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f₀₀ f₁₀ f₀₁ f₁₁ : G → ℝ}
    (h₀₀ : Continuous f₀₀) (h₁₀ : Continuous f₁₀) (h₀₁ : Continuous f₀₁)
    (h₁₁ : Continuous f₁₁)
    (c₀₀ : ∀ g u : G, f₀₀ (g * u * g⁻¹) = f₀₀ u)
    (c₀₁ : ∀ g u : G, f₀₁ (g * u * g⁻¹) = f₀₁ u) (c₁₁ : ∀ g u : G, f₁₁ (g * u * g⁻¹) = f₁₁ u)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) (X : Site4D Nc) {a b : Fin 4}
    (hab : a < b) :
    ∫ U : Link4D Nf → G,
        f₀₀ (plaquetteHolonomy4D U (dblSite4D X, ⟨(a, b), hab⟩)) *
            f₁₀ (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) a, ⟨(a, b), hab⟩)) *
          (f₀₁ (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) b, ⟨(a, b), hab⟩)) *
              f₁₁ (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D X) a) b, ⟨(a, b), hab⟩)) *
            F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G,
        hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
            (plaquetteHolonomy4D V (X, ⟨(a, b), hab⟩)) * F V ∂(linkHaar4D G Nc) :=
  integral_four_hol_mul_comp_pathBlockConf hNf h₀₀ h₁₀ h₀₁ h₁₁ c₀₀ c₀₀ c₀₁ c₁₁ hF X hab
