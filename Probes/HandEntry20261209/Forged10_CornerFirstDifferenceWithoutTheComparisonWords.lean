import Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

/- FORGED CONTROL. A false claim that must be rejected: the first difference of a corner
   plaquette under the transported move claimed to be at most the first difference of the
   coarse plaquette ALONE, the four terms `2 ‖ρ(W_i) − 1‖ ‖ρ(b_i⁻¹ c a_i) − 1‖` of the
   comparison words left out.
   ARGUED at the corner word (`plaquetteHolonomy4D_transMove_corner`): on a coarse torus with
   sides at least 2 take the coarse field `V` equal to the unit and the turns `w`, `v`, the
   unit and `w v` at the four coarse links `(X, a)`, `(X + e_a, b)`, `(X + e_b, a)`, `(X, b)`:
   the coarse plaquette of `V W` is
   `w v (w v)⁻¹`, the unit, as the coarse plaquette of `V` is, so the claimed bound is `0`.
   Take the fine field equal to the unit except at the second link of the corner plaquette,
   where it is `g`. That link leaves its block, so no far transport reads it, and the corner
   plaquette of the moved field over the corner plaquette of the field is
   `w (g v g⁻¹) (g (w v)⁻¹ g⁻¹) = w g w⁻¹ g⁻¹`, at the distance `‖ρ(w) ρ(g) − ρ(g) ρ(w)‖`
   from the unit, positive when the matrices of `w` and `g` do not commute. The statement
   that holds is taken from the module's law first; the false claim is then compared with
   it. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc)
    (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = true) (c : G) :
    frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
          (blockSite4D (Nf := Nf) X ξ, pq)) -
        R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) ≤
      frobNorm (R.ρ (plaquetteHolonomy4D (V * W) (X, pq)) -
        R.ρ (plaquetteHolonomy4D V (X, pq))) := by
  have htrue := frobNorm_rho_transMove_corner_firstDifference_le R hNf σ₀ W V U X ξ pq ha hb c
  exact htrue
