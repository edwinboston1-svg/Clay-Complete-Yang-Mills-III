/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D

/-!
# Plane-wave multipliers in the Euclidean operator norm

Keep the unnormalised Fourier basis of the Wilson instrument.
The scale in its squared norm cancels the scale from the inverse.
This bound therefore has no factor of the chain length.
-/
namespace Aperanton.OperatorBoundsFromTheUnnormalisedWilsonPlaneWaves4D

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

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U A B : Matrix ι ι ℂ}
  {d e : ι → ℂ} {n : ℂ}

theorem wave_reverse (hn : n ≠ 0) (h : Uᴴ * U = n • (1 : Matrix ι ι ℂ)) :
    U * Uᴴ = n • (1 : Matrix ι ι ℂ) := by
  have hl : (n⁻¹ • Uᴴ) * U = 1 := by
    rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hr := mul_eq_one_comm.mp hl
  rw [Matrix.mul_smul] at hr
  rw [← hr, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem wave_action (hn : n ≠ 0) (hu : Uᴴ * U = n • (1 : Matrix ι ι ℂ))
    (ha : Uᴴ * A * U = n • diagonal d) :
    A * U = U * diagonal d := by
  have he := congrArg (fun X ↦ n⁻¹ • (U * X)) ha
  change n⁻¹ • (U * (Uᴴ * A * U)) = n⁻¹ • (U * (n • diagonal d)) at he
  rwa [← Matrix.mul_assoc U (Uᴴ * A) U, ← Matrix.mul_assoc U Uᴴ, wave_reverse hn hu,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    inv_mul_cancel₀ hn, one_smul, one_smul] at he

theorem multiplier_product (ha : A * U = U * diagonal d) (hb : B * U = U * diagonal e) :
    A * B * U = U * diagonal (fun i ↦ d i * e i) := by
  rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc, diagonal_mul_diagonal]

theorem multiplier_adjoint (hn : n ≠ 0) (hu : Uᴴ * U = n • (1 : Matrix ι ι ℂ))
    (ha : A * U = U * diagonal d) :
    Aᴴ * U = U * diagonal (fun i ↦ star (d i)) := by
  apply wave_action hn hu
  have hc := congrArg Matrix.conjTranspose ha
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at hc
  have hd : (diagonal d)ᴴ = diagonal (fun i ↦ star (d i)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h]
  rw [hc, hd, Matrix.mul_assoc, hu, Matrix.mul_smul, Matrix.mul_one]

theorem multiplier_inverse (ha : A * U = U * diagonal d) (hu : IsUnit A.det)
    (hd : ∀ i, d i ≠ 0) : A⁻¹ * U = U * diagonal (fun i ↦ (d i)⁻¹) := by
  have he := congrArg (fun X ↦ A⁻¹ * X * diagonal (fun i ↦ (d i)⁻¹)) ha
  change A⁻¹ * (A * U) * diagonal (fun i ↦ (d i)⁻¹) =
    A⁻¹ * (U * diagonal d) * diagonal (fun i ↦ (d i)⁻¹) at he
  rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
    Matrix.mul_assoc A⁻¹ (U * _), Matrix.mul_assoc U, diagonal_mul_diagonal] at he
  have hi : (fun i ↦ d i * (d i)⁻¹) = (fun _ ↦ (1 : ℂ)) :=
    funext fun i ↦ mul_inv_cancel₀ (hd i)
  rw [hi, diagonal_one, Matrix.mul_one] at he
  exact he.symm

theorem multiplier_norm (hn : n ≠ 0) (hu : Uᴴ * U = n • (1 : Matrix ι ι ℂ))
    (ha : A * U = U * diagonal d) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    ‖A‖ ≤ C := by
  have he : U * diagonal d * Uᴴ = n • A := by
    rw [← ha, Matrix.mul_assoc, wave_reverse hn hu, Matrix.mul_smul, Matrix.mul_one]
  have hus : ‖U‖ * ‖U‖ ≤ ‖n‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hu, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) opNorm_one_le
  have hdi : ‖diagonal d‖ ≤ C := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hC).mpr hd
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  calc
    ‖n‖ * ‖A‖ = ‖U * diagonal d * Uᴴ‖ := by rw [he, norm_smul]
    _ ≤ ‖U * diagonal d‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * C) * ‖Uᴴ‖ :=
      mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left hdi (norm_nonneg _))) (norm_nonneg _)
    _ = ‖U‖ * ‖U‖ * C := by rw [Matrix.l2_opNorm_conjTranspose]; ring
    _ ≤ ‖n‖ * C := mul_le_mul_of_nonneg_right hus hC

end
end Aperanton.OperatorBoundsFromTheUnnormalisedWilsonPlaneWaves4D
