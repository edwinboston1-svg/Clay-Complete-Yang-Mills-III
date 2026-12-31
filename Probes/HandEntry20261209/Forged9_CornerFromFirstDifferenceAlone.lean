import Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

/- FORGED CONTROL. A false claim that must be rejected: the second difference of a corner
   plaquette under the transported move claimed to be at most `‖1‖ D²`, the square of its first
   difference ALONE, the terms `2 T⁴ + 2 T² (‖ρ(p) − 1‖ + D)` left out.
   ARGUED at the corner word (`plaquetteHolonomy4D_transMove_corner`): on a coarse torus with
   sides at least 2 take the fine field equal to the unit and the turns `w`, `v`, the unit and
   `w v` at the four coarse links `(X, a)`, `(X + e_a, b)`, `(X + e_b, a)`, `(X, b)`. The corner
   plaquette of the field moved by `W` is `w v (w v)⁻¹`, the unit, as the corner plaquette of
   the field is: `D = 0`. The corner plaquette of the field moved by `W⁻¹` is `w⁻¹ v⁻¹ w v`, and
   the second difference is `d − Re tr ρ(w⁻¹ v⁻¹ w v)`, positive when the matrices of `w` and
   `v` do not commute; the claimed bound is `0`. The statement that holds is taken from the
   module's law first; the false claim is then compared with it. -/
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
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        frobNorm (R.ρ (plaquetteHolonomy4D (transMove hNf σ₀ W U)
            (blockSite4D (Nf := Nf) X ξ, pq)) -
          R.ρ (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))) ^ 2 := by
  have htrue := abs_charPlaq_transMove_secondDifference_corner_firstDifference R hNf σ₀ W U X
    ξ pq ha hb
  exact htrue
