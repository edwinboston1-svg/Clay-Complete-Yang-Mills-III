/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RelabellingTheWilsonAliasIndicesPreservesTheWeightedNorm4D
import Aperanton.OperatorBoundsFromTheUnnormalisedWilsonPlaneWaves4D

/-!
# Matrices supported on a single momentum graph

A shift and a projection to parent frequencies obey the same product rule. A bijective
shift has the norm bound of its polarization blocks.
-/
namespace Aperanton.MatrixProductsOnTheGraphOfAWilsonMomentumShift4D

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
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.UniformOperatorBoundsOnAllWilsonAliasSums4D
open Aperanton.OperatorBoundsFromTheUnnormalisedWilsonPlaneWaves4D
open Aperanton.RelabellingTheWilsonAliasIndicesPreservesTheWeightedNorm4D

set_option autoImplicit false
noncomputable section

variable {P Q R m n l : Type*} [DecidableEq Q] [DecidableEq R]

def singleBand (σ : P → Q) (A : P → Matrix m n ℂ) : Matrix (m × Q) (n × P) ℂ :=
  Matrix.of fun i j ↦ if i.2 = σ j.2 then A j.2 i.1 j.1 else 0

theorem band_mul [Fintype Q] [Fintype n] (τ : Q → R) (σ : P → Q)
    (A : Q → Matrix m n ℂ) (B : P → Matrix n l ℂ) :
    singleBand τ A * singleBand σ B =
      singleBand (τ ∘ σ) (fun p ↦ A (σ p) * B p) := by
  refine Matrix.ext fun ⟨i, r⟩ ⟨j, p⟩ ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : r = τ (σ p) <;>
    simp [singleBand, mul_ite, h, Matrix.mul_apply]

theorem band_sub (σ : P → Q) (A B : P → Matrix m n ℂ) :
    singleBand σ A - singleBand σ B = singleBand σ (fun p ↦ A p - B p) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [singleBand, Matrix.sub_apply, Matrix.of_apply]
  split <;> simp

theorem band_smul (c : ℂ) (σ : P → Q) (A : P → Matrix m n ℂ) :
    c • singleBand σ A = singleBand σ (fun p ↦ c • A p) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [singleBand, Matrix.smul_apply, Matrix.of_apply]
  split <;> simp

variable [DecidableEq P]

theorem band_eq (σ : P ≃ Q) (A : P → Matrix m n ℂ) :
    singleBand σ A =
      (blockDiagonal A).submatrix (Equiv.prodCongr (Equiv.refl m) σ.symm) (Equiv.refl _) := by
  refine Matrix.ext fun ⟨i, q⟩ ⟨j, p⟩ ↦ ?_
  change (if q = σ p then A p i j else 0) =
    if σ.symm q = p then A (σ.symm q) i j else 0
  by_cases h : q = σ p
  · subst q
    simp
  · have hn : σ.symm q ≠ p := by
      intro he
      apply h
      rw [← he, Equiv.apply_symm_apply]
    simp only [h, hn, ↓reduceIte]

theorem band_norm [Fintype m] [Fintype n] [Fintype P] [Fintype Q] [DecidableEq n]
    (σ : P ≃ Q) (A : P → Matrix m n ℂ) {B : ℝ} (hb : 0 ≤ B) (h : ∀ p, ‖A p‖ ≤ B) :
    ‖singleBand σ A‖ ≤ B := by
  rw [band_eq σ, op_relabel]
  exact norm_alias_sum A hb h

theorem diagonal_band [DecidableEq m] (d : P → ℂ) :
    diagonal (fun j : m × P ↦ d j.2) =
      singleBand id (fun p ↦ d p • (1 : Matrix m m ℂ)) := by
  refine Matrix.ext fun ⟨i, q⟩ ⟨j, p⟩ ↦ ?_
  by_cases h : q = p
  · subst q
    by_cases hi : i = j <;> simp [singleBand, hi, Matrix.one_apply]
  · simp [singleBand, h]

theorem symbol_action [Fintype P] {U A X : Matrix P P ℂ} {z : ℂ}
    (hz : z ≠ 0) (hu : Uᴴ * U = z • (1 : Matrix P P ℂ))
    (ha : Uᴴ * A * U = z • X) : A * U = U * X := by
  have he := congrArg (fun Y ↦ z⁻¹ • (U * Y)) ha
  change z⁻¹ • (U * (Uᴴ * A * U)) = z⁻¹ • (U * (z • X)) at he
  rwa [← Matrix.mul_assoc U (Uᴴ * A) U, ← Matrix.mul_assoc U Uᴴ, wave_reverse hz hu,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    inv_mul_cancel₀ hz, one_smul, one_smul] at he

end
end Aperanton.MatrixProductsOnTheGraphOfAWilsonMomentumShift4D
