import Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

/- FORGED CONTROL. A false claim that must be rejected: the plaquette of the canonical fine
   field claimed to be the coarse plaquette at EVERY block site, the corner condition left
   out. At the doubled site of a block it is the unit, whatever the coarse plaquette. By the
   module's law it is the coarse plaquette only where both offsets of the plane are `true`.
   The statement that holds is taken from the module's law first; the false claim is then
   compared with it. -/
example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G) (X : Site4D Nc)
    (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    plaquetteHolonomy4D (canonicalFineField hNf W) (blockSite4D (Nf := Nf) X ξ, pq) =
      plaquetteHolonomy4D W (X, pq) := by
  have htrue := plaquetteHolonomy4D_canonicalFineField hNf W X ξ pq
  exact htrue
