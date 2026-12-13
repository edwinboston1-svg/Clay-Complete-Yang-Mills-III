import Aperanton.CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D
open Aperanton.CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D

/- KNOWN ANSWERS. -/

/-- The unit turn commutes with every loop: a side-wall plaquette is unchanged by its move. -/
theorem probe_unit_turn_exitFst {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = false) :
    plaquetteHolonomy4D (transMove hNf σ₀ (1 : Link4D Nc → G) U)
        (blockSite4D (Nf := Nf) X ξ, pq) =
      plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) :=
  plaquetteHolonomy4D_transMove_exitFst_of_commute hNf σ₀ 1 U X ξ pq ha hb
    (Commute.one_left _)

/-- THE COMMUTATIVE FOIL: in a commutative group every side-wall plaquette is unchanged by the
    transported move of every coarse field, in its first exit direction. -/
theorem probe_commGroup_exitFst {G : Type*} [CommGroup G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = false) :
    plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq) =
      plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) :=
  plaquetteHolonomy4D_transMove_exitFst_of_commute hNf σ₀ W U X ξ pq ha hb (Commute.all _ _)

/-- THE COMMUTATIVE FOIL, in the second exit direction. -/
theorem probe_commGroup_exitSnd {G : Type*} [CommGroup G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = false)
    (hb : ξ pq.1.2 = true) :
    plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq) =
      plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) :=
  plaquetteHolonomy4D_transMove_exitSnd_of_commute hNf σ₀ W U X ξ pq ha hb (Commute.all _ _)

/-- The cumulant inequality at the zero function. -/
theorem probe_cumulant_at_zero {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) :
    -Real.log (softFibreMean G s β κ (fun _ ↦ Real.exp (-(0 : ℝ)))) ≤
      softFibreMean G s β κ (fun _ ↦ (0 : ℝ)) - softFibreVar G s β κ (fun _ ↦ (0 : ℝ)) / 5 :=
  neg_log_softFibreMean_exp_neg_le_mean_sub_var hs β hκ hκpos (D := fun _ ↦ (0 : ℝ))
    continuous_const (fun _ ↦ by norm_num)

/- AXIOMS: each set must be inside `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms neg_log_softFibreMean_exp_neg_le_mean_sub_var
#print axioms ymExpect4D_eq_mul_softFibreMean_ratio_of_lift
#print axioms neg_log_ymExpect4D_sub_le_mean_sub_var_of_lift
#print axioms neg_log_ymExpect4D_secondDifference_le_mean_sub_var_of_lift
#print axioms softFibreMean_flowDerivSq_sq_le_var_mul_generatorSq
#print axioms transFirstDiff
#print axioms continuous_transFirstDiff
#print axioms stapled_integratedSlice_secondDifference_le_mean_sub_var_of_transMove
#print axioms softFibreVar_ge_flowDeriv_sq_div_scoreSq
#print axioms softFibreVar_transFirstDiff_ge_of_flowData
#print axioms frobNorm_rho_commutatorWord_sub_one
#print axioms abs_charPlaq_conj_commutatorWord_mul_sub_le
#print axioms abs_charPlaq_transMove_firstDifference_exitFst
#print axioms abs_charPlaq_transMove_firstDifference_exitSnd
#print axioms plaquetteHolonomy4D_transMove_exitFst_of_commute
#print axioms plaquetteHolonomy4D_transMove_exitSnd_of_commute
#print axioms probe_unit_turn_exitFst
#print axioms probe_commGroup_exitFst
#print axioms probe_commGroup_exitSnd
#print axioms probe_cumulant_at_zero
