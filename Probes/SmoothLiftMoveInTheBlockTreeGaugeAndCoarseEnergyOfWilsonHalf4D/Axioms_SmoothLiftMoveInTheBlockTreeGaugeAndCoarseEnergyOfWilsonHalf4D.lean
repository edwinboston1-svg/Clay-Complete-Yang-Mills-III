import Aperanton.SmoothLiftMoveInTheBlockTreeGaugeAndCoarseEnergyOfWilsonHalf4D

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
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.SmoothLiftMoveInTheBlockTreeGaugeAndCoarseEnergyOfWilsonHalf4D

/- KNOWN ANSWERS. -/

/-- At the unit field the mixed sum is zero: Wilson's half is the energy of the move. -/
theorem probe_mixedTraceSum_unit_field {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (S : Link4D N → G) : mixedTraceSum R β S (fun _ ↦ (1 : G)) = 0 := by
  have h0 : ∀ (T : Link4D N → G) (p : Plaquette4D N),
      plaqMixedMatrix R T (fun _ ↦ (1 : G)) p = 0 := fun T p ↦ by
    have h1 : configRightMul T (fun _ : Link4D N ↦ (1 : G)) = T := by
      funext e
      exact one_mul _
    have h2 : plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p = 1 := by
      simp [plaquetteHolonomy4D]
    unfold plaqMixedMatrix
    rw [h1, h2, R.ρ_one]
    abel
  unfold mixedTraceSum
  simp only [h0, add_zero, Matrix.trace_zero, Complex.zero_re, Finset.sum_const_zero,
    mul_zero]

/-- At the sharpness zero the kernel terms are zero. -/
theorem probe_rightMoveKernelTerm_zero_sharpness {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (S : Link4D Nf → G) (W : Link4D Nc → G) : rightMoveKernelTerm R 0 S W = 0 := by
  simp [rightMoveKernelTerm]

/- AXIOMS: each set must be inside `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms frobNorm_rho_plaquette_inv_sub_one_le
#print axioms half_sq_curls_pair_le
#print axioms sum_half_sq_curl_smoothField_le
#print axioms mixedTraceSum
#print axioms continuous_plaqMixedMatrix_left
#print axioms continuous_mixedTraceSum_left
#print axioms abs_mixedTraceSum_le
#print axioms rightMoveKernelTerm
#print axioms stapled_integratedSlice_secondDifference_le_of_treeRightMove_energy
#print axioms stapled_integratedSlice_secondDifference_le_of_smoothLift_coarseEnergy
#print axioms probe_mixedTraceSum_unit_field
#print axioms probe_rightMoveKernelTerm_zero_sharpness
