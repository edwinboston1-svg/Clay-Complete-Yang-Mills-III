import Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

/- FORGED CONTROL. A false claim that must be rejected: the second difference of Wilson's
   action under the transported move claimed to be at most 0 at every turn, the terms of the
   fine plaquettes left out. At the unit fine field every loop of the far cell is the unit, the
   plaquettes with one exit direction do not move, and a corner plaquette becomes the coarse
   plaquette of the turn; for a coupling above 0 and a coarse field with one plaquette off the
   unit the second difference is above 0 (argued at the definitions: `transMove_exitLink`,
   `plaquetteHolonomy4D_transMove_corner`). The statement that holds is taken from the
   module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) :
    2 * wilsonAction4D (charPlaq G R) β U -
        wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W U) -
        wilsonAction4D (charPlaq G R) β (transMove hNf σ₀ W⁻¹ U) ≤ 0 := by
  have htrue := wilsonAction4D_transMove_secondDifference_le R hNf β σ₀ W U
  exact htrue
