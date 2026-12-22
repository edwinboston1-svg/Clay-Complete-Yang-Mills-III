/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D

/-!
# The amplitude of the top field at every level

Substitution sends the three coefficients to themselves times
one, the scale and its square. In particular one weight on the
top field gives a decreasing sequence of weights on the local
fields. The substitution is compatible with the adjoint and both
terms in the coefficient of the logarithmic determinant.
-/
namespace Aperanton.AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D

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

set_option autoImplicit false
noncomputable section

def amplitudeJet (a : ℝ) : Jet2 ℂ →+* Jet2 ℂ where
  toFun z := ⟨z.c0, (a : ℂ) * z.c1, (a : ℂ) ^ 2 * z.c2⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp [mul_add]
  map_mul' z w := by ext <;> simp <;> ring

def levelAmplitude (j : ℕ) := (2 ^ j : ℝ)⁻¹

theorem level_range (j : ℕ) : 0 < levelAmplitude j ∧ levelAmplitude j ≤ 1 :=
  ⟨by unfold levelAmplitude; positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩

theorem level_succ (j : ℕ) : levelAmplitude (j + 1) = levelAmplitude j / 2 := by
  rw [levelAmplitude, levelAmplitude, pow_succ, mul_inv_rev, div_eq_inv_mul]

theorem amplitude_comp (a b : ℝ) (z : Jet2 ℂ) :
    amplitudeJet a (amplitudeJet b z) = amplitudeJet (a * b) z := by
  ext <;> simp [amplitudeJet] <;> ring

variable {m n o : Type*} (a : ℝ)

theorem amplitude_c0 (A : Matrix m n (Jet2 ℂ)) :
    (A.map (amplitudeJet a)).map Jet2.c0 = A.map Jet2.c0 := rfl

theorem amplitude_c1 (A : Matrix m n (Jet2 ℂ)) :
    (A.map (amplitudeJet a)).map Jet2.c1 = (a : ℂ) • (A.map Jet2.c1) := by
  ext i j
  rfl

theorem amplitude_c2 (A : Matrix m n (Jet2 ℂ)) :
    (A.map (amplitudeJet a)).map Jet2.c2 = (a : ℂ) ^ 2 • (A.map Jet2.c2) := by
  ext i j
  rfl

theorem amplitude_adjoint (A : Matrix m n (Jet2 ℂ)) :
    (jetAdjoint A).map (amplitudeJet a) = jetAdjoint (A.map (amplitudeJet a)) := by
  ext i j <;> simp [jetAdjoint, amplitudeJet, Jet2.map]

theorem amplitude_mul [Fintype n] (A : Matrix m n (Jet2 ℂ)) (B : Matrix n o (Jet2 ℂ)) :
    (A * B).map (amplitudeJet a) = A.map (amplitudeJet a) * B.map (amplitudeJet a) := by
  ext i j : 1
  simp [Matrix.mul_apply, map_sum, map_mul]

variable [Fintype n] [DecidableEq n]

theorem amplitude_logDet (A : Matrix n n (Jet2 ℂ)) :
    logDetJet2 (A.map (amplitudeJet a)) = (a : ℂ) ^ 2 * logDetJet2 A := by
  unfold logDetJet2
  rw [amplitude_c0, amplitude_c1, amplitude_c2]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

variable [Fintype m]

theorem amplitude_norm (ha : 0 ≤ a) (t : ℝ) (A : Matrix m n (Jet2 ℂ)) :
    coefficientNorm t (A.map (amplitudeJet a)) = coefficientNorm (t * a) A := by
  unfold coefficientNorm
  rw [amplitude_c0, amplitude_c1, amplitude_c2, norm_smul, norm_smul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg ha]
  ring

theorem amplitude_level_norm (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (A : Matrix m n (Jet2 ℂ)) :
    coefficientNorm t (A.map (amplitudeJet (levelAmplitude j))) ≤ coefficientNorm t A := by
  obtain ⟨ha, hu⟩ := level_range j
  rw [amplitude_norm _ ha.le]
  have h := mul_le_of_le_one_right ht hu
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (norm_nonneg _))

end
end Aperanton.AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D
