/-
  OptionsForged135.lean -- G135 (the Clay spec page's section 79): row SM5 handed an observable
  that is only known to be invariant under ANOTHER link field.
  `integral_twBoltzmann_mul_central` carries the twist by the holonomy of `m` for an observable
  that does not see `m`; here the observable is known not to see `m'`.
  Expected: REFUSED, one error, an application type mismatch at `hF`.
-/
import Aperanton.ColdBoxSectorMeans4D

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.ColdBoxSectorMeans4D

theorem forged135 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (ζ : Plaquette4D N → G) (m m' : Link4D N → G)
    (hm : ∀ e, m e ∈ Subgroup.center G) {F : (Link4D N → G) → ℝ} (hFc : Continuous F)
    (hF : ∀ U, F (m' * U) = F U) :
    (∫ U : Link4D N → G, twBoltzmann s β ζ U * F U ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, twBoltzmann s β (fun p ↦ ζ p * plaquetteHolonomy4D m p) U * F U
        ∂(linkHaar4D G N) :=
  integral_twBoltzmann_mul_central G hs β ζ m hm hFc hF
