/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheCentredFourierMultiplierGainsTheParentDifference4D
import Aperanton.ActionOfTheCentredWilsonMatrixOnEverySingleAliasWave4D

/-!
# The interposed difference of the two dispersions

The signed difference gains four powers of the fine chord. The
reading gains one power of the parent chord. Together they leave
at most one power of the side after both propagators are applied.
-/
namespace Aperanton.LinearBoundForTheWilsonIntertwiningSymbolBetweenTwoFreeInverses4D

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
open Aperanton.ActionOfTheCentredWilsonMatrixOnEverySingleAliasWave4D
open Aperanton.AliasEnergyAndFirstDifferenceOfTheCentredCornerAverage4D
open Aperanton.TheCentredFourierMultiplierGainsTheParentDifference4D

set_option autoImplicit false
noncomputable section

def singleDefect (a b : ℝ) (v : ℂ) :=
  (b : ℂ)⁻¹ * ((b : ℂ) * v - 4 * (v * (a : ℂ))) * (a : ℂ)⁻¹

def defectConstant := ‖((Real.sqrt 8 : ℝ) : ℂ)⁻¹‖ * (1 + 4 * rowBudget)

theorem defect_constant_nn : 0 ≤ defectConstant := by
  have h := row_budget_nn
  unfold defectConstant
  positivity

theorem single_pole {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a - b ∈ Set.Icc 0 (a ^ 2)) (v : ℂ) :
    ‖singleDefect a b v‖ ≤ a * ‖v‖ / b := by
  unfold singleDefect
  rw [show (b:ℂ) * v - 4 * (v * a) = -((4 * a - b : ℝ) : ℂ) * v by push_cast; ring,
    norm_mul, norm_mul, norm_mul, norm_neg, norm_inv, norm_inv, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg h.1]
  calc
    _ ≤ b⁻¹ * (a ^ 2 * ‖v‖) * a⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)) (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem single_linear {a b N C : ℝ} {v : ℂ} (ha : 0 < a) (hN : 0 < N) (hc : 0 ≤ C)
    (h₁ : (4 / N) ^ 2 ≤ b) (h₂ : Real.sqrt a ≤ 4)
    (h₃ : 4 * a - b ∈ Set.Icc 0 (a ^ 2)) (hv : ‖v‖ * Real.sqrt a ≤ C * Real.sqrt b) :
    ‖singleDefect a b v‖ ≤ C * N := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) h₁
  have hs : 4 ≤ Real.sqrt b * N :=
    (div_le_iff₀ hN).mp ((Real.le_sqrt (by positivity) hb.le).mpr h₁)
  refine (single_pole ha hb h₃ v).trans ((div_le_iff₀ hb).mpr ?_)
  calc
    _ = Real.sqrt a * (‖v‖ * Real.sqrt a) := by
      rw [← mul_assoc, mul_comm (Real.sqrt a), mul_assoc, Real.mul_self_sqrt ha.le, mul_comm]
    _ ≤ 4 * (C * Real.sqrt b) := mul_le_mul h₂ hv (by positivity) (by norm_num)
    _ ≤ (Real.sqrt b * N) * (C * Real.sqrt b) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = C * N * b := by
      rw [show Real.sqrt b * N * (C * Real.sqrt b) = C * N * (Real.sqrt b) ^ 2 by ring,
        Real.sq_sqrt hb.le]

theorem symbol_linear {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    {M : ℕ} (hM : 0 < M) (n₂ n₃ n₄ q : ℕ)
    (h : (fun i ↦ z i ^ 2) = oddTuple M n₂ n₃ n₄ q) (μ ν : Fin 4) :
    ‖singleDefect (energy z) (dispersion M n₂ n₃ n₄ q) (normalizedSymbol z μ ν)‖ ≤
      defectConstant * M := by
  rw [← odd_energy, ← h]
  have h₁ := dispersion_floor M hM n₂ n₃ n₄ q
  rw [← odd_energy, ← h] at h₁
  have hd := (dispersion_defect z hz).2
  have hb : 0 < energy (fun i ↦ z i ^ 2) := lt_of_lt_of_le (by positivity) h₁
  have ha : 0 < energy z := by linarith only [hb, hd.1]
  refine single_linear ha (Nat.cast_pos.mpr hM) defect_constant_nn h₁ (energy_ceiling hz) hd ?_
  rw [normalizedSymbol, norm_mul, mul_assoc, defectConstant, mul_assoc]
  exact mul_le_mul_of_nonneg_left (symbol_gain hz μ ν) (norm_nonneg _)

end
end Aperanton.LinearBoundForTheWilsonIntertwiningSymbolBetweenTwoFreeInverses4D
