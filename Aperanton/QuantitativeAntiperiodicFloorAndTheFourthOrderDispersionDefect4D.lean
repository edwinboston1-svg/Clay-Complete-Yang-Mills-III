/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
import Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D

/-!
# Odd lattice phases and the quartic error of doubling

Each phase has N-th power minus one. Telescoping once around the
circle lower bounds its chord. Squaring the phases gives an exact
fourth-order formula for the dispersion error.
-/
namespace Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D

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
open Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D

set_option autoImplicit false
noncomputable section

def oddPhase (N k : ℕ) := (complexPhases N).e (2 * k + 1)

def dispersion (N n₂ n₃ n₄ q : ℕ) :=
  lamReal N (oddPhase N n₂) (oddPhase N n₃) (oddPhase N n₄) q

theorem chord_power (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    ‖1 - z ^ k‖ ≤ (k : ℝ) * ‖1 - z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 1 - z ^ k * z = (1 - z ^ k) + z ^ k * (1 - z) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih le_rfl

theorem odd_chord (N : ℕ) (hN : 0 < N) (k : ℕ) : 2 / (N : ℝ) ≤ ‖1 - oddPhase N k‖ := by
  have L := complexPhases_law N hN
  unfold oddPhase
  have h := chord_power _ (phase_unit N (2 * k + 1)) N
  rw [← L.e_mul, L.e_odd_mul_N, sub_neg_eq_add, one_add_one_eq_two, Complex.norm_ofNat] at h
  rwa [div_le_iff₀ (Nat.cast_pos.mpr hN), mul_comm]

theorem odd_chord_sq (N : ℕ) (hN : 0 < N) (k : ℕ) :
    (2 / (N : ℝ)) ^ 2 ≤ Complex.normSq (1 - oddPhase N k) := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (by positivity) (odd_chord N hN k) 2

theorem dispersion_floor (N : ℕ) (hN : 0 < N) (n₂ n₃ n₄ q : ℕ) :
    (4 / (N : ℝ)) ^ 2 ≤ dispersion N n₂ n₃ n₄ q := by
  change _ ≤ Complex.normSq (1 - oddPhase N q) + Complex.normSq (1 - oddPhase N n₂)
    + Complex.normSq (1 - oddPhase N n₃) + Complex.normSq (1 - oddPhase N n₄)
  rw [show (4 / (N : ℝ)) ^ 2 = (2 / (N : ℝ)) ^ 2 + (2 / (N : ℝ)) ^ 2 +
    (2 / (N : ℝ)) ^ 2 + (2 / (N : ℝ)) ^ 2 by ring]
  exact add_le_add (add_le_add (add_le_add (odd_chord_sq N hN q)
    (odd_chord_sq N hN n₂)) (odd_chord_sq N hN n₃)) (odd_chord_sq N hN n₄)

theorem reciprocal_dispersion (N : ℕ) (hN : 0 < N) (n₂ n₃ n₄ q : ℕ) :
    ‖(dispersion N n₂ n₃ n₄ q : ℂ)⁻¹‖ ≤ ((N : ℝ) / 4) ^ 2 := by
  have h := dispersion_floor N hN n₂ n₃ n₄ q
  have h0 : 0 < (4 / (N : ℝ)) ^ 2 := by positivity
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (h0.le.trans h)]
  simpa only [← inv_pow, inv_div] using inv_anti₀ h0 h

theorem gradient_reciprocal {d : ℂ} (N : ℕ) (hN : 0 < N) (n₂ n₃ n₄ q : ℕ)
    (hd : Complex.normSq d ≤ dispersion N n₂ n₃ n₄ q) :
    ‖d * (dispersion N n₂ n₃ n₄ q : ℂ)⁻¹‖ ≤ (N : ℝ) / 4 := by
  have h := dispersion_floor N hN n₂ n₃ n₄ q
  have h0 : 0 < dispersion N n₂ n₃ n₄ q := lt_of_lt_of_le (by positivity) h
  have e := reciprocal_dispersion N hN n₂ n₃ n₄ q
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le]
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le] at e
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, ← Complex.normSq_eq_norm_sq]
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [sq, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  exact e

theorem chord_double {z : ℂ} (hz : ‖z‖ = 1) :
    4 * Complex.normSq (1 - z) - Complex.normSq (1 - z ^ 2) =
      Complex.normSq (1 - z) ^ 2 := by
  have h := parallelogram_law_with_norm ℂ 1 z
  rw [norm_one, hz] at h
  rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, map_mul]
  simp only [Complex.normSq_eq_norm_sq]
  rw [show ‖1 + z‖ ^ 2 = 4 - ‖1 - z‖ ^ 2 by linarith]
  ring

def energy (z : Fin 4 → ℂ) := ∑ i, Complex.normSq (1 - z i)

def oddTuple (N n₂ n₃ n₄ q : ℕ) : Fin 4 → ℂ :=
  ![oddPhase N q, oddPhase N n₂, oddPhase N n₃, oddPhase N n₄]

theorem odd_energy (N n₂ n₃ n₄ q : ℕ) :
    energy (oddTuple N n₂ n₃ n₄ q) = dispersion N n₂ n₃ n₄ q := by
  simp [energy, oddTuple, Fin.sum_univ_succ, dispersion, lamReal, oddPhase, add_assoc]

theorem dispersion_defect (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    4 * energy z - energy (fun i ↦ z i ^ 2) = ∑ i, Complex.normSq (1 - z i) ^ 2 ∧
    4 * energy z - energy (fun i ↦ z i ^ 2) ∈ Set.Icc 0 (energy z ^ 2) := by
  have he : 4 * energy z - energy (fun i ↦ z i ^ 2) = ∑ i, Complex.normSq (1 - z i) ^ 2 := by
    rw [energy, energy, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ chord_double (hz i)
  refine ⟨he, ?_⟩
  rw [he]
  exact ⟨sum_nonneg fun _ _ ↦ sq_nonneg _, sum_sq_le_sq_sum_of_nonneg
    fun _ _ ↦ Complex.normSq_nonneg _⟩

end
end Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D
