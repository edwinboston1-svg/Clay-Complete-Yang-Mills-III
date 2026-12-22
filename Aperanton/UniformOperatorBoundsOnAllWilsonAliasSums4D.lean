/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D

/-!
# Norms of the direct sums of all the readings

The sum of squared lengths splits over the alias that selects the
parent momentum. Thus forming the direct sum costs no factor in the
number of parents. Apply the estimate separately to all three
coefficients of each map.
-/
namespace Aperanton.UniformOperatorBoundsOnAllWilsonAliasSums4D

open Finset Matrix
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

set_option autoImplicit false
noncomputable section

variable {m n o : Type*} [Fintype m] [Fintype n] [DecidableEq n]

theorem length_of_bound (A : Matrix m n ℂ) {B : ℝ} (h : ‖A‖ ≤ B) (v : n → ℂ) :
    (∑ i, Complex.normSq (∑ j, A i j * v j)) ≤ B ^ 2 * ∑ j, Complex.normSq (v j) := by
  let x := (EuclideanSpace.equiv n ℂ).symm v
  have e := pow_le_pow_left₀ (norm_nonneg _)
    ((Matrix.l2_opNorm_mulVec A x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at e
  simp only [Complex.normSq_eq_norm_sq]
  exact e

variable [Fintype o] [DecidableEq o]

omit [Fintype m] [DecidableEq n] in
theorem alias_sum (A : o → Matrix m n ℂ) (w : n × o → ℂ) (i : m) (k : o) :
    (∑ j, Matrix.blockDiagonal A (i,k) j * w j) = ∑ j, A k i j * w (j,k) := by
  rw [Fintype.sum_prod_type_right]
  simp only [Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [ite_eq_left rfl]
  · intro l _ h
    exact Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (Ne.symm h), zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ k)).elim

theorem norm_alias_sum (A : o → Matrix m n ℂ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ k, ‖A k‖ ≤ B) : ‖Matrix.blockDiagonal A‖ ≤ B := by
  refine opNorm_le_of_sum_normSq_le _ hb fun v ↦ ?_
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  simp only [alias_sum]
  exact sum_le_sum fun k _ ↦ length_of_bound (A k) (h k) (fun j ↦ v (j,k))

theorem alias_coefficient_bound (A : o → Matrix m n (Jet2 ℂ)) (p : Jet2 ℂ → ℂ)
    (h0 : p 0 = 0) {B : ℝ} (hb : 0 ≤ B) (h : ∀ k, ‖(A k).map p‖ ≤ B) :
    ‖(Matrix.blockDiagonal A).map p‖ ≤ B := by
  rw [Matrix.blockDiagonal_map _ _ h0]
  exact norm_alias_sum _ hb h

theorem alias_pair_contraction [DecidableEq m] (A : o → Matrix m n (Jet2 ℂ))
    (D : o → Matrix n m (Jet2 ℂ)) (hd : ∀ k, (D k).map Jet2.c0 = ((A k).map Jet2.c0)ᴴ)
    (hp : ∀ k, ‖(A k).map Jet2.c0‖ * ‖(D k).map Jet2.c0‖ ≤ 17 / 36)
    {B : ℝ} (hb : 0 ≤ B)
    (h1 : ∀ k, ‖(A k).map Jet2.c1‖ ≤ B) (h2 : ∀ k, ‖(A k).map Jet2.c2‖ ≤ B)
    (h3 : ∀ k, ‖(D k).map Jet2.c1‖ ≤ B) (h4 : ∀ k, ‖(D k).map Jet2.c2‖ ≤ B) :
    let t := commonWeight B
    coefficientNorm t (Matrix.blockDiagonal A) * coefficientNorm t (Matrix.blockDiagonal D)
      ≤ 35 / 72 ∧ coefficientNorm t (Matrix.blockDiagonal D) ≤ 1 := by
  intro t
  have hj (k) : ‖(D k).map Jet2.c0‖ = ‖(A k).map Jet2.c0‖ := by
    rw [hd, Matrix.l2_opNorm_conjTranspose]
  have hx (k) : ‖(A k).map Jet2.c0‖ ≤ 11 / 16 := by
    have h := hp k
    rw [hj] at h
    nlinarith
  have ha := alias_coefficient_bound A Jet2.c0 rfl (by norm_num : (0:ℝ) ≤ 11 / 16) hx
  have hd' := alias_coefficient_bound D Jet2.c0 rfl (by norm_num : (0:ℝ) ≤ 11 / 16)
    (fun k ↦ (hj k).le.trans (hx k))
  obtain ⟨hn, hu⟩ := coefficient_bound _ hb (alias_coefficient_bound A Jet2.c1 rfl hb h1)
    (alias_coefficient_bound A Jet2.c2 rfl hb h2)
  obtain ⟨hm, hv⟩ := coefficient_bound _ hb (alias_coefficient_bound D Jet2.c1 rfl hb h3)
    (alias_coefficient_bound D Jet2.c2 rfl hb h4)
  have up : coefficientNorm t (Matrix.blockDiagonal A) ≤ 25 / 36 := by unfold t; linarith
  have vp : coefficientNorm t (Matrix.blockDiagonal D) ≤ 25 / 36 := by unfold t; linarith
  exact ⟨(mul_le_mul up vp hm (by norm_num)).trans (by norm_num), vp.trans (by norm_num)⟩

end
end Aperanton.UniformOperatorBoundsOnAllWilsonAliasSums4D
