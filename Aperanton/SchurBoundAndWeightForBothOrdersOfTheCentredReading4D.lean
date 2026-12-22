/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D

/-!
# Row and column control and a common jet weight

The operator norm is bounded by the common absolute row and column
bound. Use the exact zero-order contraction of the normalized reading
and a common bound for the four higher coefficient matrices to obtain
a strict product estimate with growth factor two.
-/
namespace Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D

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

set_option autoImplicit false
noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

theorem opNorm_of_rows_columns (A : Matrix m n ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ i, (∑ j, ‖A i j‖) ≤ B) (hc : ∀ j, (∑ i, ‖A i j‖) ≤ B) :
    ‖A‖ ≤ B := by
  refine opNorm_le_of_sum_normSq_le A hB fun w ↦ ?_
  have hi (i : m) : Complex.normSq (∑ j, A i j * w j) ≤
      B * ∑ j, ‖A i j‖ * Complex.normSq (w j) := by
    rw [Complex.normSq_eq_norm_sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun j ↦ ‖A i j * w j‖) (f := fun j ↦ ‖A i j‖)
      (g := fun j ↦ ‖A i j‖ * Complex.normSq (w j))
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ mul_nonneg (norm_nonneg _) (Complex.normSq_nonneg _))
      (fun j _ ↦ by rw [norm_mul, Complex.normSq_eq_norm_sq]; exact le_of_eq (by ring))
    exact hs.trans (mul_le_mul_of_nonneg_right (hr i)
      (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (Complex.normSq_nonneg _)))
  refine (sum_le_sum (fun i _ ↦ hi i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hc j) (Complex.normSq_nonneg _)

def commonWeight (B : ℝ) := (432 * (1 + B))⁻¹

theorem weight_range {B : ℝ} (hB : 0 ≤ B) :
    0 < commonWeight B ∧ commonWeight B ≤ 1 ∧ commonWeight B * B ≤ 1 / 432 := by
  have hp : 0 < 432 * (1 + B) := by positivity
  unfold commonWeight
  refine ⟨inv_pos.mpr hp, (inv_le_one_of_one_le₀ (by linarith)), ?_⟩
  rw [inv_mul_le_iff₀ hp]
  linarith

def coefficientNorm (t : ℝ) (A : Matrix m n (Jet2 ℂ)) :=
  ‖A.map Jet2.c0‖ + t * ‖A.map Jet2.c1‖ + t ^ 2 * ‖A.map Jet2.c2‖

theorem coefficient_bound (A : Matrix m n (Jet2 ℂ)) {B : ℝ} (hB : 0 ≤ B)
    (h1 : ‖A.map Jet2.c1‖ ≤ B) (h2 : ‖A.map Jet2.c2‖ ≤ B) :
    0 ≤ coefficientNorm (commonWeight B) A ∧
    coefficientNorm (commonWeight B) A ≤ ‖A.map Jet2.c0‖ + 1 / 216 := by
  obtain ⟨ht, ht1, h⟩ := weight_range hB
  have hsq := mul_le_of_le_one_right ht.le ht1
  rw [← sq] at hsq
  have hu := (mul_le_mul_of_nonneg_left h1 ht.le).trans h
  have hv := (mul_le_mul hsq h2 (norm_nonneg _) ht.le).trans h
  unfold coefficientNorm
  exact ⟨by positivity, by linarith⟩

theorem centred_weight_product (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hq1 : ‖(normQ M c n2 n3 n4).map Jet2.c1‖ ≤ B)
    (hq2 : ‖(normQ M c n2 n3 n4).map Jet2.c2‖ ≤ B)
    (hd1 : ‖(normQd M c n2 n3 n4).map Jet2.c1‖ ≤ B)
    (hd2 : ‖(normQd M c n2 n3 n4).map Jet2.c2‖ ≤ B) :
    let t := commonWeight B
    0 < t ∧ coefficientNorm t (normQ M c n2 n3 n4) *
      coefficientNorm t (normQd M c n2 n3 n4) ≤ 35 / 72 ∧
      coefficientNorm t (normQd M c n2 n3 n4) ≤ 1 := by
  intro t
  have he : ‖(normQd M c n2 n3 n4).map Jet2.c0‖ = ‖(normQ M c n2 n3 n4).map Jet2.c0‖ := by
    rw [normQd_c0, Matrix.l2_opNorm_conjTranspose]
  have hx := opNorm_normQ_c0_mul_normQd_c0_le M c n2 n3 n4
  rw [he] at hx
  have hu : ‖(normQ M c n2 n3 n4).map Jet2.c0‖ ≤ 3 / 4 := by nlinarith
  obtain ⟨hq, hqu⟩ := coefficient_bound _ hB hq1 hq2
  obtain ⟨hd, hdu⟩ := coefficient_bound _ hB hd1 hd2
  rw [he] at hdu
  exact ⟨(weight_range hB).1, (mul_le_mul hqu hdu hd (hq.trans hqu)).trans
    (by linarith only [hu, hx]), by unfold t; linarith only [hu, hdu]⟩

end
end Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
