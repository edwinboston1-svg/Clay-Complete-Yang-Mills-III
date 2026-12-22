/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AliasEnergyAndFirstDifferenceOfTheCentredCornerAverage4D

/-!
# A coarse difference for the entire symbol

The correction already contains the difference of two cells.
The scalar term acquires a coarse difference after multiplying
by a square root of the fine dispersion. The constant uses the
same finite table of rows as the real-space Wilson reading.
-/
namespace Aperanton.TheCentredFourierMultiplierGainsTheParentDifference4D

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
open Aperanton.LatticeGaugeModel4D
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D
open Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
open Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D
open Aperanton.FourierSymbolOfTheCentredWilsonCellFromItsExactRows4D
open Aperanton.AliasEnergyAndFirstDifferenceOfTheCentredCornerAverage4D

set_option autoImplicit false
noncomputable section

def rowBudget : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ b : Cube 4, ‖(rowCoef μ b ν : ℂ)‖

theorem row_budget_nn : 0 ≤ rowBudget :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _

theorem polynomial_bound {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1) (μ ν : Fin 4) :
    ‖rowPolynomial z μ ν‖ ≤ rowBudget := by
  have he (b : Cube 4) : ‖bitPhase z b‖ = 1 := by
    rw [bitPhase, norm_prod]
    refine prod_eq_one fun i _ ↦ ?_
    rw [norm_pow, hz i, one_pow]
  let s := fun i j ↦ ∑ b : Cube 4, ‖(rowCoef i b j : ℂ)‖
  have hn (i j) : 0 ≤ s i j := sum_nonneg fun _ _ ↦ norm_nonneg _
  have h : s μ ν ≤ ∑ j, s μ j := single_le_sum (fun j _ ↦ hn μ j) (mem_univ ν)
  have h' : (∑ j, s μ j) ≤ rowBudget :=
    single_le_sum (f := fun i ↦ ∑ j, s i j) (fun i _ ↦ sum_nonneg fun j _ ↦ hn i j)
      (mem_univ μ)
  unfold rowPolynomial
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, he, mul_one]
  exact h.trans h'

theorem energy_nn (z : Fin 4 → ℂ) : 0 ≤ energy z :=
  sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem chord_le_root (z : Fin 4 → ℂ) (i : Fin 4) :
    ‖1 - z i‖ ≤ Real.sqrt (energy z) := by
  rw [Real.le_sqrt (norm_nonneg _) (energy_nn _), ← Complex.normSq_eq_norm_sq]
  exact single_le_sum (f := fun j ↦ Complex.normSq (1 - z j))
    (fun _ _ ↦ Complex.normSq_nonneg _) (mem_univ i)

theorem energy_ceiling {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    Real.sqrt (energy z) ≤ 4 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have h (i) : Complex.normSq (1 - z i) ≤ 2 ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans_eq
      (by rw [norm_one, hz]; norm_num)) _
  exact (sum_le_sum (s := Finset.univ) fun i _ ↦ h i).trans_eq (by norm_num)

theorem corner_root {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖cellAverage z‖ * Real.sqrt (energy z) ≤ Real.sqrt (energy (fun i ↦ z i ^ 2)) := by
  rw [Real.le_sqrt (by positivity) (energy_nn _), mul_pow, Real.sq_sqrt (energy_nn _)]
  exact corner_energy hz

theorem symbol_remainder {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1) (μ ν : Fin 4) :
    ‖cellSymbol z μ ν - cellAverage z * unitPol ν μ‖ ≤
      Real.sqrt (energy (fun i ↦ z i ^ 2)) * rowBudget := by
  rw [cellSymbol, add_sub_cancel_left, norm_mul]
  exact mul_le_mul (chord_le_root (fun i ↦ z i ^ 2) μ) (polynomial_bound hz μ ν)
    (norm_nonneg _) (Real.sqrt_nonneg _)

theorem symbol_gain {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1) (μ ν : Fin 4) :
    ‖cellSymbol z μ ν‖ * Real.sqrt (energy z) ≤
      (1 + 4 * rowBudget) * Real.sqrt (energy (fun i ↦ z i ^ 2)) := by
  have h0 := row_budget_nn
  have hu : ‖(unitPol ν μ : ℂ)‖ ≤ 1 := by unfold unitPol; split <;> simp
  have ha : ‖cellAverage z * unitPol ν μ‖ ≤ ‖cellAverage z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hu
  have h := (norm_le_norm_sub_add (cellSymbol z μ ν) (cellAverage z * unitPol ν μ)).trans
    (add_le_add (symbol_remainder hz μ ν) ha)
  refine (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans ?_
  rw [add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (energy_ceiling hz)
    (mul_nonneg (Real.sqrt_nonneg _) h0)) (corner_root hz)).trans_eq ?_
  ring

end
end Aperanton.TheCentredFourierMultiplierGainsTheParentDifference4D
