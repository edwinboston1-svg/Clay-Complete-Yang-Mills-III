/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D

/-!
# Uniform coefficient bounds for the elementary background transports

The absolute coefficient sum controls multiplication in the truncated
ring. The first two coefficients of the carrier half phase have
moduli at most four and eight. The signs at the seam and the momentum
phases cost exactly one.
-/
namespace Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D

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

def jetSize (z : Jet2 ℂ) := ‖z.c0‖ + ‖z.c1‖ + ‖z.c2‖

theorem size_nonneg (z : Jet2 ℂ) : 0 ≤ jetSize z := by unfold jetSize; positivity

theorem size_coeff (z : Jet2 ℂ) :
    ‖z.c0‖ ≤ jetSize z ∧ ‖z.c1‖ ≤ jetSize z ∧ ‖z.c2‖ ≤ jetSize z := by
  unfold jetSize
  exact ⟨by linarith [norm_nonneg z.c1, norm_nonneg z.c2],
    by linarith [norm_nonneg z.c0, norm_nonneg z.c2],
    by linarith [norm_nonneg z.c0, norm_nonneg z.c1]⟩

@[simp]
theorem size_zero : jetSize 0 = 0 := by simp [jetSize]

@[simp]
theorem size_one : jetSize 1 = 1 := by simp [jetSize]

@[simp]
theorem size_const (z : ℂ) : jetSize (constHom z) = ‖z‖ := by
  simp [jetSize, constHom]

@[simp]
theorem size_neg (z : Jet2 ℂ) : jetSize (-z) = jetSize z := by simp [jetSize]

@[simp]
theorem size_conj (z : Jet2 ℂ) :
    jetSize (Jet2.map (starRingEnd ℂ) z) = jetSize z := by simp [jetSize, Jet2.map]

theorem size_add (u v : Jet2 ℂ) : jetSize (u + v) ≤ jetSize u + jetSize v := by
  simp only [jetSize, Jet2.add_c0, Jet2.add_c1, Jet2.add_c2]
  linarith [norm_add_le u.c0 v.c0, norm_add_le u.c1 v.c1, norm_add_le u.c2 v.c2]

theorem size_sub (u v : Jet2 ℂ) : jetSize (u - v) ≤ jetSize u + jetSize v := by
  rw [sub_eq_add_neg]
  exact (size_add u (-v)).trans_eq (by rw [size_neg])

theorem size_mul (u v : Jet2 ℂ) : jetSize (u * v) ≤ jetSize u * jetSize v := by
  have h1 := norm_add_le (u.c0 * v.c1) (u.c1 * v.c0)
  have h2 := (norm_add_le (u.c0 * v.c2 + u.c1 * v.c1) (u.c2 * v.c0)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  simp only [jetSize, Jet2.mul_c0, Jet2.mul_c1, Jet2.mul_c2, norm_mul] at h1 h2 ⊢
  linarith only [h1, h2, mul_nonneg (norm_nonneg u.c1) (norm_nonneg v.c2),
    mul_nonneg (norm_nonneg u.c2) (norm_nonneg v.c1),
    mul_nonneg (norm_nonneg u.c2) (norm_nonneg v.c2)]

theorem size_mul_bound {u v : Jet2 ℂ} {A B : ℝ} (hu : jetSize u ≤ A)
    (hv : jetSize v ≤ B) : jetSize (u * v) ≤ A * B :=
  (size_mul _ _).trans (mul_le_mul hu hv (size_nonneg _) ((size_nonneg _).trans hu))

theorem size_sum {ι : Type*} (s : Finset ι) (f : ι → Jet2 ℂ) :
    jetSize (∑ i ∈ s, f i) ≤ ∑ i ∈ s, jetSize (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [sum_insert h, sum_insert h]
    exact (size_add _ _).trans (add_le_add le_rfl ih)

theorem size_recip {z : Jet2 ℂ} (hz : z.c0 = 1) {C : ℝ} (h : jetSize z ≤ C) :
    jetSize (Jet2.recip z) ≤ C + C ^ 2 := by
  have h1 := (size_coeff z).2.1.trans h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := norm_sub_le (z.c1 ^ 2) z.c2
  rw [norm_pow] at h3
  simp only [jetSize, Jet2.recip, hz, one_pow, inv_one, div_one, one_mul, norm_one,
    norm_neg] at h ⊢
  linarith only [h, h2, h3]

theorem phase_unit (N m : ℕ) : ‖(complexPhases N).e m‖ = 1 := by
  change ‖Complex.exp (Real.pi * Complex.I * m / N)‖ = 1
  rw [show (Real.pi * Complex.I * m / N : ℂ) =
    ((Real.pi * m / N : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp [Complex.norm_exp]

theorem phE_unit (M m : ℕ) : ‖phE M m‖ = 1 := phase_unit _ _

theorem cos_half_bound (N x : ℕ) : ‖cos2 (complexPhases N) x / 2‖ ≤ 1 := by
  have h := norm_add_le ((complexPhases N).e (2 * x))
    (starRingEnd ℂ ((complexPhases N).e (2 * x)))
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine h.trans_eq ?_
  rw [Complex.norm_conj, phase_unit]
  norm_num

theorem half_factor_bound {N : ℕ} (m : Bool) (ν : Fin 4) (x : Fin N) :
    jetSize (hlfFac m ν x) ≤ 13 := by
  unfold hlfFac
  split
  · have h := cos_half_bound N x.val
    have hh := mul_le_mul h h (norm_nonneg _) zero_le_one
    cases m <;> simp only [jetSize, jexp_c0, jexp_false_c1, jexp_true_c1, jexp_c2,
      norm_one, norm_neg, norm_mul, Complex.norm_I, Complex.norm_ofNat] <;>
      linarith only [h, hh]
  · rw [size_one]
    norm_num

theorem size_sgn {N : ℕ} (ν : Fin 4) (x : Fin N) : jetSize (sgnFac ν x) = 1 := by
  unfold sgnFac bd bdSign
  split_ifs <;> simp

theorem size_cst {E₂ E₃ E₄ : ℂ} (h2 : ‖E₂‖ = 1) (h3 : ‖E₃‖ = 1) (h4 : ‖E₄‖ = 1)
    (ν : Fin 4) : jetSize (cstFac E₂ E₃ E₄ ν) = 1 := by
  unfold cstFac
  split_ifs <;> simp [jetSize, Jet2.C, h2, h3, h4]

theorem adjoint_factor_bound {N : ℕ} (c m : Bool)
    {E₂ E₃ E₄ : ℂ} (h2 : ‖E₂‖ = 1) (h3 : ‖E₃‖ = 1) (h4 : ‖E₄‖ = 1)
    (ν : Fin 4) (x : Fin N) : jetSize (adjFac c m E₂ E₃ E₄ ν x) ≤ 169 := by
  have h := size_mul_bound (size_sgn ν x).le (size_cst h2 h3 h4 ν).le
  unfold adjFac
  split
  · have k := half_factor_bound m ν x
    exact (size_mul_bound h (size_mul_bound k k)).trans_eq (by norm_num)
  · rw [mul_one]
    exact h.trans (by norm_num)

end
end Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
