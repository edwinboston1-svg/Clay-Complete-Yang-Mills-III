import Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

/- FORGED CONTROL. A false claim that must be rejected: a fine plaquette with exit links in the
   first direction of its plane alone claimed to be kept by the transported move, its first
   difference in matrix distance claimed to be zero as for a plaquette with no exit link.
   ARGUED at the module's equality (`frobNorm_rho_transMove_exitFst_firstDifference`): the
   first difference is the Frobenius norm of the matrix commutator of the turn `W (X, a)` with
   the loop `farEdgeLoop` of the far cell. Take the plane `(a, b) = (0, 1)`, the order `σ₀`
   the identity and the offset `ξ` with the directions `0` and `2` set, and the fine field
   equal to the unit except at the link that leaves the offset `e₂` of the far block in the
   direction `1`, where it is `g`. The far transport to `e₂` is its one link in the direction
   `2`; the far transport to `e₁ + e₂` steps in the direction `1` from the base of the block
   and then in the direction `2`; neither reads the link that holds `g`, so the loop is `g`
   and the first difference is `‖ρ(w) ρ(g) − ρ(g) ρ(w)‖`, positive when the matrices of the
   turn `w` and of `g` do not commute. The statement that holds is taken from the module's
   law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc)
    (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = false) :
    frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
          (blockSite4D (Nf := Nf) X ξ, pq)) -
        R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) = 0 := by
  have htrue := frobNorm_rho_transMove_exitFst_firstDifference R hNf σ₀ W U X ξ pq ha hb
  exact htrue
