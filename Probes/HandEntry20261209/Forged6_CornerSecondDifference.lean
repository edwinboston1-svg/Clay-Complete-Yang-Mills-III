import Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

/- FORGED CONTROL. A false claim that must be rejected: the second difference of a corner
   plaquette under the transported move claimed to be at most `‖1‖ ‖ρ(W (X, a)) − 1‖²`, the turn
   of ONE of the four coarse links of the coarse plaquette, the other three left out.
   ARGUED at the definitions (`plaquetteHolonomy4D_transMove_corner`, `carriedTurn`): on a
   coarse torus with sides at least 2, take the fine field equal to the unit, the turn `W` equal
   to the unit at the coarse links `(X, a)`, `(X + e_a, b)`, `(X + e_b, a)` and to `w` at
   `(X, b)`. The far transports are the unit, the corner plaquette of the two moved fields is
   `w⁻¹` and `w`, and the second difference is `2 d − 2 Re tr ρ(w) = ‖ρ(w) − 1‖²`, which is
   positive when `ρ(w)` is not the unit; the claimed bound is `0`. By the module's law the
   bound is `‖1‖ T²` with `T` the sum of the four distances. The statement that holds is taken
   from the module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc)
    (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = true) :
    |2 * charPlaq G R (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W⁻¹ U) (blockSite4D (Nf := Nf) X ξ, pq))| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ (W (X, pq.1.1)) - 1) ^ 2 := by
  have htrue := abs_charPlaq_transMove_secondDifference_corner R hNf σ₀ W U X ξ pq ha hb
  exact htrue
