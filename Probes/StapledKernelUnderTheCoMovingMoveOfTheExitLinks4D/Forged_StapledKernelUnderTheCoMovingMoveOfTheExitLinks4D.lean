import Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D

/- FORGED CONTROL. A false claim that must be rejected: the stapled path of a coarse link at
   the moved field claimed to be the path times `W ℓ` in every group, the conjugation by the
   transport of the far cell left out. The two agree only where that transport commutes with
   `W ℓ`. By the module's law the path is multiplied by `F (W ℓ) F⁻¹`, `F` the transport of
   the far cell along the path's order. The statement that holds is taken from the module's
   law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G) (U : Link4D Nf → G)
    (ℓ : Link4D Nc) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2)
    (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (exitMove hNf W U) ℓ η σ = stapledPathHolonomy U ℓ η σ * W ℓ := by
  have htrue := stapledPathHolonomy_exitMove hNf W U ℓ hη σ
  exact htrue
