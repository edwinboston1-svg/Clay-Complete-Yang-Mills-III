/-
Control 2 of the module SectorTimeExchangeAndNeutralSlabAntitone4D
(the Clay-synthesis page, section 9AG). 2026-11-29.
STX4 is claimed for the bracket of the flux ratios in the place of the neutral defect.
Expected: exactly one error.
-/
import Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D

set_option autoImplicit false

namespace Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4DForged2

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSlab4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

theorem forged2 {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L L' : ℕ) [NeZero L] [NeZero L'] (hLL' : L ≤ L')
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    slabFluxBracket G R β L' Ms τ ≤ slabFluxBracket G R β L Ms τ :=
  slabNeutralDefect_antitone G R hβ L L' hLL' Ms hτc hρ hη hmul

end Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4DForged2
