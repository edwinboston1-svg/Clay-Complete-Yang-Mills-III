/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformWeightedContractionOfTheActualCentredWilsonReadings4D
import Aperanton.RelabellingTheWilsonAliasIndicesPreservesTheWeightedNorm4D
import Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D

/-!
# The weighted product on every full level

Use a single positive weight for the entire tree at all depths.
Neither regrouping aliases nor adding blocks enlarges the common
coefficient bounds. Evaluate the product in the norm used by the
Gaussian convergence theorem.
-/
namespace Aperanton.OneWeightForTheCentredWilsonTowerAtAllDepths4D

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
open Matrix
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.UniformWeightedContractionOfTheActualCentredWilsonReadings4D
open Aperanton.AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D
open Aperanton.UniformOperatorBoundsOnAllWilsonAliasSums4D
open Aperanton.RelabellingTheWilsonAliasIndicesPreservesTheWeightedNorm4D
open Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D

set_option autoImplicit false
noncomputable section

def towerWeight := commonWeight matrixCost

theorem tower_weight_positive : 0 < towerWeight := (weight_range matrix_cost_nonneg).1

theorem paired_level_bounds (M : ℕ) [NeZero M] (c : Bool) (T : Triple) (j : ℕ) :
    let A := Matrix.blockDiagonal fun w ↦ oneQ (levelSide M j) c (wordTriple M T j w)
    let D := Matrix.blockDiagonal fun w ↦ oneQd (levelSide M j) c (wordTriple M T j w)
    coefficientNorm towerWeight A * coefficientNorm towerWeight D ≤ 35 / 72 ∧
    coefficientNorm towerWeight D ≤ 1 := by
  let N := levelSide M j
  have h₁ (w : Word j) := coefficient_pair_bound N c (wordTriple M T j w).1
    (wordTriple M T j w).2.1 (wordTriple M T j w).2.2 Jet2.c1 (fun z ↦ (size_coeff z).2.1)
  have h₂ (w : Word j) := coefficient_pair_bound N c (wordTriple M T j w).1
    (wordTriple M T j w).2.1 (wordTriple M T j w).2.2 Jet2.c2 (fun z ↦ (size_coeff z).2.2)
  exact alias_pair_contraction (fun w ↦ oneQ N c (wordTriple M T j w))
    (fun w ↦ oneQd N c (wordTriple M T j w))
    (fun _ ↦ normQd_c0 _ _ _ _ _)
    (fun _ ↦ opNorm_normQ_c0_mul_normQd_c0_le (levelSide M j) _ _ _ _)
    matrix_cost_nonneg (fun w ↦ (h₁ w).1) (fun w ↦ (h₂ w).1) (fun w ↦ (h₁ w).2)
    (fun w ↦ (h₂ w).2)

theorem tower_contraction (M : ℕ) [NeZero M] (c : Bool) (T : Triple) (j : ℕ) :
    let ν := opLevelNorm (levelIdx M)
    jn ν towerWeight j (j + 1) (allQ M c T j) * jn ν towerWeight (j + 1) j (allQd M c T j)
      ≤ 35 / 72 ∧ jn ν towerWeight (j + 1) j (allQd M c T j) ≤ 1 := by
  intro ν
  let A := Matrix.blockDiagonal fun w ↦ oneQ (levelSide M j) c (wordTriple M T j w)
  let D := Matrix.blockDiagonal fun w ↦ oneQd (levelSide M j) c (wordTriple M T j w)
  have ht := tower_weight_positive.le
  have ha : jn ν towerWeight j (j + 1) (allQ M c T j) ≤ coefficientNorm towerWeight A :=
    (amplitude_level_norm j ht (A.submatrix (Equiv.refl _) (splitAlias M j))).trans_eq
      (weighted_relabel A (Equiv.refl _) (splitAlias M j) _)
  have hd : jn ν towerWeight (j + 1) j (allQd M c T j) ≤ coefficientNorm towerWeight D :=
    (amplitude_level_norm j ht (D.submatrix (splitAlias M j) (Equiv.refl _))).trans_eq
      (weighted_relabel D (splitAlias M j) (Equiv.refl _) _)
  obtain ⟨h, hu⟩ := paired_level_bounds M c T j
  exact ⟨(mul_le_mul ha hd (jn_nonneg ν ht _) ((jn_nonneg ν ht _).trans ha)).trans h,
    hd.trans hu⟩


end
end Aperanton.OneWeightForTheCentredWilsonTowerAtAllDepths4D
