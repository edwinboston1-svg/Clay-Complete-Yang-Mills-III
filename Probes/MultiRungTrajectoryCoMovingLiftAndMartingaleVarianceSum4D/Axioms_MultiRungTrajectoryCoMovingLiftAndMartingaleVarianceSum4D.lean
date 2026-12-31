import Aperanton.MultiRungTrajectoryCoMovingLiftAndMartingaleVarianceSum4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.MultiRungTrajectoryCoMovingLiftAndMartingaleVarianceSum4D

/- KNOWN ANSWERS. -/

/-- At `SU(2)`: the level terms of a constant function sum to `0`, at every depth. -/
theorem probe_su2_levelSum_const_zero {s : SU2Group → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → SU2Group) (c : ℝ) :
    ∑ m ∈ Finset.range r,
        levelCondVarMean SU2Group s aSeq β Nc r V (fun _ ↦ c) m = 0 := by
  rw [← trajVar_eq_sum_levelAbove_trajCondVar hs aSeq β Nc r V
      (continuous_const : Continuous fun _ : TrajLink4D Nc r → SU2Group ↦ c),
    trajVar_eq_sq_sub_sq hs aSeq β Nc r V
      (continuous_const : Continuous fun _ : TrajLink4D Nc r → SU2Group ↦ c),
    iterTrajExpect_const SU2Group hs aSeq β Nc r V, iterTrajExpect_const SU2Group hs aSeq β Nc r V,
    sub_self]

/-- The recursion `κ ↦ 2 κ - 1` started at `2`: after three steps it is at least `2 + 3`. -/
theorem probe_doubling_three_steps :
    (2 : ℝ) + ((3 : ℕ) : ℝ) * (2 - 1) ≤ ((fun κ : ℝ ↦ 2 * κ - 1)^[3]) 2 :=
  doubling_recursion_linear_growth (by norm_num) 3

/- AXIOMS: each set must be inside `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms continuous_trajCondVar
#print axioms iterTrajExpect_add_cont
#print axioms iterTrajExpect_nonneg_of_nonneg
#print axioms trajVar_eq_sq_sub_sq
#print axioms trajCondVar_eq_centred
#print axioms trajCondVar_nonneg
#print axioms iterTrajExpect_trajCondExpect_eq
#print axioms iterTrajExpect_mul_sub_trajCondExpect_eq_zero
#print axioms iterTrajExpect_trajCondVar_eq
#print axioms trajVar_eq_add_trajCondVar
#print axioms iterTrajExpect_trajCondVar_nested_eq
#print axioms martingaleLevelProj_zero_eq
#print axioms martingaleLevelProj_top_eq
#print axioms trajVar_eq_sum_levelAbove_trajCondVar
#print axioms levelCondVarMean_nonneg
#print axioms continuous_trajFirstDiff
#print axioms neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_martingaleVarSum
#print axioms
  neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_sharp_martingaleVarSum
#print axioms sum_levelCondVarMean_le_sq
#print axioms neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_activeLevels
#print axioms sum_activeLevels_floors_le_two
#print axioms multiOctave_additive_stiffness_descent_across_ceiling
#print axioms card_activeOctaves_mul_drop_le_two_fifths
#print axioms doubling_recursion_linear_growth
#print axioms probe_su2_levelSum_const_zero
#print axioms probe_doubling_three_steps
