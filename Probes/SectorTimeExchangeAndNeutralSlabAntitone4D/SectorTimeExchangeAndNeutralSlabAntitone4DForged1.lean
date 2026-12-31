/-
Control 1 of the module SectorTimeExchangeAndNeutralSlabAntitone4D
(the Clay-synthesis page, section 9AG). 2026-11-29.
The inequality of the exchange law is reversed and closed by STX3.
Expected: exactly one error.
-/
import Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D

set_option autoImplicit false

namespace Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4DForged1

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSlab4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

theorem forged1 {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (p r : ℕ) {Lp Lr Lpr : ℕ} [NeZero Lp] [NeZero Lr] [NeZero Lpr]
    (hp : Lp = L + p) (hr : Lr = L + r) (hpr : Lpr = L + p + r)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (cons4 L Ms) τ ψ * sector G (charPlaq G R) β (cons4 Lpr Ms) τ ψ ≤
      sector G (charPlaq G R) β (cons4 Lp Ms) τ ψ *
        sector G (charPlaq G R) β (cons4 Lr Ms) τ ψ :=
  sector_exchange G R hβ L p r hp hr hpr Ms hτc hρ hη hmul ψ

end Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4DForged1
