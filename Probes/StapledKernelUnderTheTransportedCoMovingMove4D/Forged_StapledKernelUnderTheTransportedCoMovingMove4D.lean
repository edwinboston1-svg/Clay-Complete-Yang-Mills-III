import Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D

/- FORGED CONTROL. A false claim that must be rejected: the wire of EVERY order claimed to be
   multiplied by the turn `W ℓ` under the transported move, in every group, the conjugation
   by the loop of the far cell left out. By the module's law the wire of the order `σ` is
   multiplied by `g (W ℓ) g⁻¹`, `g` the loop out along `σ` and back along the tree order; that
   is `W ℓ` at the tree order and, in a group that is not commutative, not at the others.
   The statement that holds is taken from the module's law first; the false claim is then
   compared with it. -/
example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2)
    (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (transMove hNf σ₀ W U) ℓ η σ = stapledPathHolonomy U ℓ η σ * W ℓ := by
  have htrue := stapledPathHolonomy_transMove hNf σ₀ W U ℓ hη σ
  exact htrue
