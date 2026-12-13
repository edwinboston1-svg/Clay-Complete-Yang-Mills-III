import Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D

/- KNOWN ANSWERS. -/

/-- In a commutative group the right move by a fixed field commutes with every gauge change. -/
theorem probe_comm_rightMove_gauge {G : Type*} [CommGroup G] {N : Fin 4 → ℕ}
    (g : Site4D N → G) (S U : Link4D N → G) :
    configRightMul S (gaugeTransform4D g U) = gaugeTransform4D g (configRightMul S U) := by
  rw [configRightMul_gaugeTransform4D,
    endConj_eq_self_of_commute g S (fun e ↦ Commute.all _ _)]

/-- THE CONTROL: in the permutations of three points, the turn `(1 2)` conjugated by the gauge
    `(0 1)` at the end site is another turn, on every link of every torus. -/
theorem probe_s3_endConj_moves {N : Fin 4 → ℕ} (e : Link4D N) :
    endConj (fun _ : Site4D N ↦ Equiv.swap (0 : Fin 3) 1)
        (fun _ : Link4D N ↦ Equiv.swap (1 : Fin 3) 2) e ≠ Equiv.swap (1 : Fin 3) 2 := by
  rw [endConj_apply]
  decide

/-- At the unit field the mixed matrix of every plaquette is zero: the second difference of
    Wilson's action is the energy of the move. -/
theorem probe_plaqMixedMatrix_unit_field {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S : Link4D N → G) (p : Plaquette4D N) :
    plaqMixedMatrix R S (fun _ ↦ (1 : G)) p = 0 := by
  have h1 : configRightMul S (fun _ : Link4D N ↦ (1 : G)) = S := by
    funext e
    exact one_mul _
  have h2 : plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p = 1 := by
    simp [plaquetteHolonomy4D]
  unfold plaqMixedMatrix
  rw [h1, h2, R.ρ_one]
  abel

/- AXIOMS: each set must be inside `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms endConj
#print axioms endConj_apply
#print axioms endConj_of_eq_one
#print axioms endConj_eq_self_of_commute
#print axioms configRightMul_gaugeTransform4D
#print axioms wilsonAction4D_configRightMul_gaugeTransform4D
#print axioms treeGaugeConfig
#print axioms treeGaugeConfig_eq_one_of_mem_treeLinkFinset
#print axioms treeRightField
#print axioms treeRightMove
#print axioms gaugeTransform4D_treeRightMove
#print axioms continuous_intraBlockTreeGauge_apply
#print axioms continuous_treeGaugeConfig
#print axioms continuous_treeRightField
#print axioms continuous_treeRightMove
#print axioms measurePreserving_treeRightMove_linkHaar4D
#print axioms stapledLinkAct_gaugeTransform4D_of_coarseGauge_one
#print axioms stapledLinkAct_treeGaugeConfig
#print axioms stapledLinkAct_treeRightMove
#print axioms wilsonAction4D_treeGaugeConfig
#print axioms wilsonAction4D_treeRightMove
#print axioms MixClose
#print axioms mixClose_mul_right
#print axioms mixClose_mul
#print axioms mixClose_inv
#print axioms mixClose_plaquetteHolonomy4D_rightMove
#print axioms frobNorm_plaquette_rightMove_firstDifference_le
#print axioms PairMixClose
#print axioms frobNorm_add_eight_le
#print axioms pairMixClose_mul_right
#print axioms pairMixClose_mul
#print axioms pairMixClose_inv
#print axioms pairMixClose_plaquetteHolonomy4D_rightMove
#print axioms plaqMixedMatrix
#print axioms frobNorm_plaqMixedMatrix_le
#print axioms frobNorm_plaqMixedMatrix_pair_le
#print axioms abs_re_trace_plaqMixedMatrix_pair_le
#print axioms charPlaq_plaquette_rightMove_secondDifference_eq
#print axioms wilsonAction4D_rightMove_secondDifference_eq
#print axioms stapled_integratedSlice_secondDifference_le_of_treeRightMove
#print axioms frobNorm_rho_conj_sub_one
#print axioms frobNorm_rho_plaquette_treeGaugeConfig_sub_one
#print axioms probe_comm_rightMove_gauge
#print axioms probe_s3_endConj_moves
#print axioms probe_plaqMixedMatrix_unit_field
