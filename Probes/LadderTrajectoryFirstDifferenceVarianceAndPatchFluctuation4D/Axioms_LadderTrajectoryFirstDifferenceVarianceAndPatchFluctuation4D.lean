import Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D

/- KNOWN ANSWERS. -/

/-- Along the identity move at the same coarsest field the first difference is `0`. -/
theorem probe_identity_move_firstDiff_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    trajFirstDiff G s aSeq β Nc r id V V ω = 0 := by
  unfold trajFirstDiff
  simp

/-- THE IDENTITY MOVES: the second difference of the effective action of the coarsest field at
    every depth, with the variances of the first differences of the lowest kernel kept. -/
theorem probe_ladder_identity_moves {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V Vp Vm : Link4D Nc → G)
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r id V Vp ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r id V Vm ω| ≤ 1) :
    -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r Vp) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r Vm) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r V) ≤
      iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r id V Vp) +
          iterTrajExpect G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r id V Vm) -
        (trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r id V Vp) +
          trajVar G s aSeq β Nc r V (trajFirstDiff G s aSeq β Nc r id V Vm)) / 5 :=
  neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var G hs aSeq β Nc r V Vp Vm
    (MeasurePreserving.id _) (MeasurePreserving.id _) hp1 hm1

/-- The ladder's mean at `SU(2)` is the Gibbs mean of its joint weight. -/
theorem probe_su2_ladder_mean_is_gibbs (s : SU2Group → ℝ) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → SU2Group)
    (Ψ : (TrajLink4D Nc r → SU2Group) → ℝ) :
    iterTrajExpect SU2Group s aSeq β Nc r V Ψ =
      Measure.gibbs (probHaar SU2Group) (iterTrajBoltzmann SU2Group s aSeq β Nc r V) Ψ :=
  iterTrajExpect_eq_gibbs SU2Group s aSeq β Nc r V Ψ

/- AXIOMS: each set must be inside `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms gibbsVar_eq_gibbs_sq_sub_sq
#print axioms neg_log_gibbs_exp_neg_le_gibbs_sub_gibbsVar
#print axioms integral_eq_mul_gibbs_ratio_of_measurePreserving
#print axioms neg_log_integral_sub_le_gibbs_sub_gibbsVar_of_measurePreserving
#print axioms neg_log_integral_secondDifference_le_gibbs_sub_gibbsVar_of_measurePreserving
#print axioms gibbsVar_ge_gibbs_patch_fluctuation
#print axioms exists_weight_of_continuous_pos
#print axioms exists_obs_of_continuous
#print axioms trajFirstDiff
#print axioms trajVar
#print axioms iterTrajExpect_eq_gibbs
#print axioms trajVar_eq_gibbsVar
#print axioms neg_log_iterTrajPartition_sub_le_mean_sub_var
#print axioms neg_log_iterTrajPartition_secondDifference_le_mean_sub_var
#print axioms neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var
#print axioms trajVar_ge_patch_fluctuation
#print axioms neg_log_iterTrajPartition_secondDifference_le_mean_sub_patch_fluctuation
#print axioms softFibreMean_eq_gibbs
#print axioms softFibreVar_eq_gibbsVar
#print axioms softFibreVar_ge_patch_fluctuation
#print axioms stapled_integratedSlice_secondDifference_le_mean_sub_patch_fluctuation_of_transMove
#print axioms probe_identity_move_firstDiff_zero
#print axioms probe_ladder_identity_moves
#print axioms probe_su2_ladder_mean_is_gibbs
