/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
import Aperanton.UniformRowAndColumnSumsOfTheCentredMapAndItsAdjoint4D

/-!
# The full weighted contraction on the Wilson background reading

Both nonconstant coefficients of both rectangular maps use the same
side-independent bound. The zero coefficient uses the plane-wave
estimate. A single positive weight works at every side and momentum.
-/
namespace Aperanton.UniformWeightedContractionOfTheActualCentredWilsonReadings4D

open Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.VariableSharpnessOfTheStapledJet4D
open Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D
open scoped Matrix.Norms.L2Operator
open Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
open Aperanton.RowAndColumnBoundsForTheCentredWilsonWalks4D
open Aperanton.UniformBoundsForTheStapledAndCentredJetAverages4D
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.AbsoluteJetBoundsForTheWilsonPathAndCentreWeights4D
open Aperanton.UniformRowAndColumnSumsOfTheCentredMapAndItsAdjoint4D

set_option autoImplicit false
noncomputable section

def matrixCost : ℝ := normalizationCost * (8 * readingCost)

theorem matrix_cost_nonneg : 0 ≤ matrixCost := by
  have h := reading_cost_nonneg
  unfold matrixCost normalizationCost
  positivity

theorem coefficient_pair_bound (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (p : Jet2 ℂ → ℂ)
    (hp : ∀ z, ‖p z‖ ≤ jetSize z) :
    ‖(normQ M c n2 n3 n4).map p‖ ≤ matrixCost ∧
    ‖(normQd M c n2 n3 n4).map p‖ ≤ matrixCost := by
  have hn : 0 ≤ normalizationCost := by unfold normalizationCost; positivity
  have r (i : Idx M) :
      (∑ j, normalizationCost * jetSize (centredP M c n2 n3 n4 i j)) ≤ matrixCost := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (reading_rows M c n2 n3 n4 i) hn
  have l (j : Idx (2 * M) × Fin 8) :
      (∑ i, normalizationCost * jetSize (centredP M c n2 n3 n4 i j)) ≤ matrixCost := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((reading_columns M c n2 n3 n4 j).trans
      (mul_le_mul_of_nonneg_right (by norm_num) reading_cost_nonneg)) hn
  constructor
  · refine opNorm_of_rows_columns _ matrix_cost_nonneg (fun i ↦ ?_) (fun j ↦ ?_)
    · exact le_trans (sum_le_sum fun j _ ↦ (hp _).trans
        (normalized_entries M c n2 n3 n4 i j).1) (r i)
    · exact le_trans (sum_le_sum fun i _ ↦ (hp _).trans
        (normalized_entries M c n2 n3 n4 i j).1) (l j)
  · refine opNorm_of_rows_columns _ matrix_cost_nonneg (fun j ↦ ?_) (fun i ↦ ?_)
    · exact le_trans (sum_le_sum fun i _ ↦ (hp _).trans
        (normalized_entries M c n2 n3 n4 i j).2) (l j)
    · exact le_trans (sum_le_sum fun j _ ↦ (hp _).trans
        (normalized_entries M c n2 n3 n4 i j).2) (r i)

theorem uniform_background_contraction :
    ∃ t : ℝ, 0 < t ∧ (35 / 72 : ℝ) * 2 < 1 ∧
      ∀ (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ),
        coefficientNorm t (normQ M c n2 n3 n4) *
          coefficientNorm t (normQd M c n2 n3 n4) ≤ 35 / 72 ∧
        coefficientNorm t (normQd M c n2 n3 n4) ≤ 1 := by
  refine ⟨commonWeight matrixCost, (weight_range matrix_cost_nonneg).1, by norm_num, ?_⟩
  intro M _ c n2 n3 n4
  have h1 := coefficient_pair_bound M c n2 n3 n4 Jet2.c1 fun z ↦ (size_coeff z).2.1
  have h2 := coefficient_pair_bound M c n2 n3 n4 Jet2.c2 fun z ↦ (size_coeff z).2.2
  exact (centred_weight_product M c n2 n3 n4 matrix_cost_nonneg h1.1 h2.1 h1.2 h2.2).2

end
end Aperanton.UniformWeightedContractionOfTheActualCentredWilsonReadings4D
