/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformOperatorBoundsOnAllWilsonAliasSums4D

/-!
# Equivariant bounds for the two ends of a reading

Grouping the current alias with the spatial coordinates identifies
the child label with a pair of indices of a block diagonal matrix.
Show this reordering preserves the weighted norm exactly.
-/
namespace Aperanton.RelabellingTheWilsonAliasIndicesPreservesTheWeightedNorm4D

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
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.UniformOperatorBoundsOnAllWilsonAliasSums4D

set_option autoImplicit false
noncomputable section

variable {m n u v : Type*} [Fintype m] [Fintype n] [Fintype u] [Fintype v]
  [DecidableEq n] [DecidableEq v]

theorem op_relabel_le (A : Matrix m n ℂ) (r : u ≃ m) (c : v ≃ n) :
    ‖A.submatrix r c‖ ≤ ‖A‖ := by
  refine opNorm_le_of_sum_normSq_le _ (norm_nonneg _) fun x ↦ ?_
  let y : n → ℂ := fun j ↦ x (c.symm j)
  have h (i : u) : (∑ j, A.submatrix r c i j * x j) =
      ∑ j, A (r i) j * y j := by
    simpa only [y, Matrix.submatrix_apply, Equiv.symm_apply_apply] using
      c.sum_comp (fun j ↦ A (r i) j * y j)
  have he : (∑ j, Complex.normSq (x j)) = ∑ j, Complex.normSq (y j) := by
    simpa only [y, Equiv.symm_apply_apply] using c.sum_comp (fun j ↦ Complex.normSq (y j))
  simp_rw [h]
  rw [r.sum_comp (fun i ↦ Complex.normSq (∑ j, A i j * y j)), he]
  exact length_of_bound A le_rfl y

theorem op_relabel (A : Matrix m n ℂ) (r : u ≃ m) (c : v ≃ n) :
    ‖A.submatrix r c‖ = ‖A‖ := by
  refine le_antisymm (op_relabel_le A r c) ?_
  have h := op_relabel_le (A.submatrix r c) r.symm c.symm
  have he : (A.submatrix r c).submatrix r.symm c.symm = A := by
    ext i j
    simp
  rwa [he] at h

theorem weighted_relabel (A : Matrix m n (Jet2 ℂ)) (r : u ≃ m) (c : v ≃ n) (t : ℝ) :
    coefficientNorm t (A.submatrix r c) = coefficientNorm t A := by
  have h (p : Jet2 ℂ → ℂ) : ‖(A.submatrix r c).map p‖ = ‖A.map p‖ :=
    op_relabel (A.map p) r c
  unfold coefficientNorm
  rw [h, h, h]

end
end Aperanton.RelabellingTheWilsonAliasIndicesPreservesTheWeightedNorm4D
