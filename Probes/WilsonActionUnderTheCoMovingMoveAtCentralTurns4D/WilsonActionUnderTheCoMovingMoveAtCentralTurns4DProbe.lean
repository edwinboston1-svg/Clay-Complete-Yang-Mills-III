import Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

/- PROBE. Known answers of Wilson's action under the co-moving move.
   (1) At the block site whose offsets are all `true` the plaquette of the canonical fine
       field is the coarse plaquette, in every plane.
   (2) At the doubled site (all offsets `false`) it is the unit, in every plane.
   (3) In a commutative group the plaquette of the moved field is the plaquette of the lift
       times the plaquette of the field, for every coarse field. The instance is taken here.
   (4) In a commutative group the second difference of the integrated slice along a coarse
       field is at most the fibre mean of the sum over the corners. -/

example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G) (X : Site4D Nc)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    plaquetteHolonomy4D (canonicalFineField hNf W)
        (blockSite4D (Nf := Nf) X (fun _ ↦ true), pq) =
      plaquetteHolonomy4D W (X, pq) := by
  rw [plaquetteHolonomy4D_canonicalFineField hNf W X (fun _ ↦ true) pq]
  simp

example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G) (X : Site4D Nc)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    plaquetteHolonomy4D (canonicalFineField hNf W)
        (blockSite4D (Nf := Nf) X (fun _ ↦ false), pq) = 1 := by
  rw [plaquetteHolonomy4D_canonicalFineField hNf W X (fun _ ↦ false) pq]
  simp

example {G : Type*} [CommGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (W : Link4D Nc → G)
    (U : Link4D Nf → G) (p : Plaquette4D Nf) :
    plaquetteHolonomy4D (exitMove hNf W U) p =
      plaquetteHolonomy4D (canonicalFineField hNf W) p * plaquetteHolonomy4D U p :=
  plaquetteHolonomy4D_exitMove_of_central hNf (fun ℓ x ↦ mul_comm x (W ℓ)) U p

example {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W))) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦ β * ∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
              2 * s (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
                s (plaquetteHolonomy4D W (X, pq) *
                  plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq)) -
                s (plaquetteHolonomy4D W⁻¹ (X, pq) *
                  plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))
            else 0) :=
  stapled_integratedSlice_secondDifference_le_corners_of_comm G hNf hs a β W V
