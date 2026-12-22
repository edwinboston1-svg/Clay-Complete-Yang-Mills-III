/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FourierSymbolOfTheCentredWilsonCellFromItsExactRows4D

/-!
# The scalar part on all sixteen children

The fourth direction of aliasing comes from the chain itself.
Sum the squared moduli over all sixteen signs. On each child a
fine difference combined with its own averaging factor gives
the corresponding coarse difference.
-/
namespace Aperanton.AliasEnergyAndFirstDifferenceOfTheCentredCornerAverage4D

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

set_option autoImplicit false
noncomputable section

def signedPhase (z : Fin 4 → ℂ) (b : Cube 4) (i : Fin 4) :=
  if b i then -z i else z i

theorem corner_factor (z : Fin 4 → ℂ) :
    cellAverage z = (1 / 8 : ℂ) * ∏ i, (1 + z i) := by
  have h := (Fintype.prod_sum
    (fun (i : Fin 4) (b : Bool) ↦ z i ^ (if b then 1 else 0 : ℕ))).symm
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, pow_one, pow_zero] at h
  unfold cellAverage bitPhase
  rw [h]
  simp only [add_comm _ (1 : ℂ)]

theorem corner_norm (z : Fin 4 → ℂ) :
    ‖cellAverage z‖ = 1 / 8 * ∏ i, ‖1 + z i‖ := by
  rw [corner_factor, norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_prod]

theorem corner_isometry {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    (∑ b : Cube 4, ‖cellAverage (signedPhase z b)‖ ^ 2) = 4 := by
  let t := fun (i : Fin 4) (b : Bool) ↦ ‖(1:ℂ) + (if b then -z i else z i)‖ ^ 2
  have h (i) : (∑ b, t i b) = 4 := by
    have hw := parallelogram_law_with_norm ℂ 1 (z i)
    rw [norm_one, hz] at hw
    simp only [Fintype.sum_bool, t, Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]
    linarith
  have he (b : Cube 4) : ‖cellAverage (signedPhase z b)‖ ^ 2 =
      (1 / 8 : ℝ) ^ 2 * ∏ i, t i (b i) := by
    rw [corner_norm, mul_pow, ← Finset.prod_pow]
    rfl
  simp_rw [he]
  rw [← Finset.mul_sum, ← Fintype.prod_sum t]
  simp only [h, Finset.prod_const, card_univ, Fintype.card_fin]
  norm_num

theorem corner_difference {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1) (i : Fin 4) :
    ‖cellAverage z‖ * ‖1 - z i‖ ≤ ‖1 - z i ^ 2‖ := by
  let u := fun j ↦ ‖1 + z j‖
  have hu (j) : u j ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, hz]
    norm_num
  have hp : (∏ j ∈ univ.erase i, u j) ≤ 8 := by
    refine (prod_le_prod₀ (fun j _ ↦ norm_nonneg (1 + z j)) (fun j _ ↦ hu j)).trans_eq ?_
    rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    norm_num
  have hw : ‖1 + z i‖ * ‖1 - z i‖ = ‖1 - z i ^ 2‖ := by
    rw [← norm_mul, show (1 + z i) * (1 - z i) = 1 - z i ^ 2 by ring]
  rw [corner_norm, ← Finset.mul_prod_erase _ _ (mem_univ i)]
  calc
    _ = (1 / 8 * ∏ j ∈ univ.erase i, u j) * ‖1 - z i ^ 2‖ := by rw [← hw]; unfold u; ring
    _ ≤ ‖1 - z i ^ 2‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hp])

theorem corner_energy {z : Fin 4 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖cellAverage z‖ ^ 2 * energy z ≤ energy (fun i ↦ z i ^ 2) := by
  rw [energy, energy, Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (corner_difference hz i) 2

end
end Aperanton.AliasEnergyAndFirstDifferenceOfTheCentredCornerAverage4D
