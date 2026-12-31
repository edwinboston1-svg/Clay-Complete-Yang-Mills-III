import Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D

/- PROBE. Known answers of the transported co-moving move.
   (1) The loop of the tree order is the unit.
   (2) The move by the unit coarse field moves nothing.
   (3) In a commutative group the exit link is multiplied by the turn itself: the transport
       drops out, and the move is root 1004's.
   (4) In a commutative group every commutator is the unit, and the action of the moved
       field at the moved coarse link is the action of the field.
   (5) On SU(2) the move preserves the Haar measure of the fine links, for every coarse
       field. The instance is taken here.
   (6) The wire of the tree order is multiplied by the turn, in every group. -/

example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (σ₀ : Equiv.Perm (Fin 4))
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) :
    farLoop σ₀ U ℓ η σ₀ = 1 :=
  farLoop_self σ₀ U ℓ η

example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (U : Link4D Nf → G) :
    transMove hNf σ₀ (1 : Link4D Nc → G) U = U := by
  funext e
  rw [transMove_apply]
  have h1 : transField hNf σ₀ (1 : Link4D Nc → G) U e = 1 := by
    simp only [transField]
    cases ((blockSiteEquiv hNf).symm e.1).2 e.2 <;> simp
  rw [h1, mul_one]

example {G : Type*} [CommGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) :
    transMove hNf σ₀ W U (exitLink (Nf := Nf) ℓ η) = U (exitLink (Nf := Nf) ℓ η) * W ℓ := by
  rw [transMove_exitLink hNf σ₀ W U ℓ hη, mul_comm (farTrans σ₀ U ℓ η)⁻¹ (W ℓ),
    inv_mul_cancel_right]

example {G : Type*} [CommGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (v : G) :
    stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) = stapledLinkAct s a U ℓ v := by
  have hc : ∀ w g : G, w * g * w⁻¹ * g⁻¹ = 1 := fun w g ↦ by
    rw [mul_comm w g, mul_inv_cancel_right, mul_inv_cancel]
  rw [stapledLinkAct_transMove hNf (fun x y ↦ congrArg s (mul_comm x y)) a σ₀ W U ℓ v,
    stapledLinkAct_def]
  simp only [hc, mul_one]

example {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → SU2Group) :
    MeasurePreserving (transMove hNf σ₀ W) (linkHaar4D SU2Group Nf) (linkHaar4D SU2Group Nf) :=
  measurePreserving_transMove_linkHaar4D SU2Group hNf σ₀ W

example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) :
    stapledPathHolonomy (transMove hNf σ₀ W U) ℓ η σ₀ = stapledPathHolonomy U ℓ η σ₀ * W ℓ :=
  stapledPathHolonomy_transMove_treeOrder hNf σ₀ W U ℓ hη
