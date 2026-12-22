/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D

/-!
# Gain from differences on the actual inverse

Use the chain shifts, their antiperiodic signs and the physical
momentum multipliers. Each difference on a propagator removes one
power of the side length.
-/
namespace Aperanton.OneAndTwoDifferencesOnTheFreeVectorPropagator4D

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
open Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D
open Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
open Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D
open Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D
open Aperanton.OperatorBoundsFromTheUnnormalisedWilsonPlaneWaves4D
open Aperanton.FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D

set_option autoImplicit false
noncomputable section

def direction (N n₂ n₃ n₄ : ℕ) :=
  diffMat N (oddPhase N n₂) (oddPhase N n₃) (oddPhase N n₄)

def directionSymbol (N n₂ n₃ n₄ : ℕ) :=
  diffSym N (oddPhase N n₂) (oddPhase N n₃) (oddPhase N n₄)

def vectorK (N : ℕ) (c s : Bool) (n₂ n₃ n₄ : ℕ) :=
  ((vecOp (complexPhases N) N c s n₂ n₃ n₄).map Jet2.c0)⁻¹

theorem direction_le (N n₂ n₃ n₄ : ℕ) (α : Fin 4) (j : Idx N) :
    Complex.normSq (directionSymbol N n₂ n₃ n₄ α j) ≤ dispersion N n₂ n₃ n₄ j.2.val := by
  have he : (∑ ν, Complex.normSq (directionSymbol N n₂ n₃ n₄ ν j)) =
      dispersion N n₂ n₃ n₄ j.2.val := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [Complex.normSq_eq_conj_mul_self]
    exact sum_star_diffSym N (oddPhase N n₂) (oddPhase N n₃) (oddPhase N n₄) j
  rw [← he]
  exact single_le_sum (f := fun ν ↦ Complex.normSq (directionSymbol N n₂ n₃ n₄ ν j))
    (fun _ _ ↦ Complex.normSq_nonneg _) (mem_univ α)

theorem two_differences {u v : ℂ} {eigenvalue : ℝ} (h : 0 < eigenvalue)
    (hu : Complex.normSq u ≤ eigenvalue) (hv : Complex.normSq v ≤ eigenvalue) :
    ‖u * (eigenvalue : ℂ)⁻¹ * star v‖ ≤ 1 := by
  rw [norm_mul, norm_mul, norm_star, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le,
    mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ h, one_mul]
  rw [Complex.normSq_eq_norm_sq] at hu hv
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

theorem vector_differences (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n₂ n₃ n₄ : ℕ) (α β : Fin 4) :
    let K := vectorK N c s n₂ n₃ n₄
    let D := direction N n₂ n₃ n₄
    ‖D α * K‖ ≤ (N : ℝ) / 4 ∧ ‖K * (D β)ᴴ‖ ≤ (N : ℝ) / 4 ∧
    ‖D α * K * (D β)ᴴ‖ ≤ 1 := by
  intro K D
  have h : 0 < N := by omega
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hu := wave_sq 4 N h
  have ha (ν : Fin 4) : D ν * wave 4 N = wave 4 N * diagonal (directionSymbol N n₂ n₃ n₄ ν) :=
    diffMat_mul_planeU N h _ _ _ ν
  have hb := multiplier_adjoint hn hu (ha β)
  have hk : K * wave 4 N = wave 4 N * diagonal (invSymbol 4 N n₂ n₃ n₄) :=
    vector_inverse N hN c s n₂ n₃ n₄
  have hα := multiplier_product (ha α) hk
  refine ⟨multiplier_norm hn hu hα (by positivity) ?_,
    multiplier_norm hn hu (multiplier_product hk hb) (by positivity) ?_,
    multiplier_norm hn hu (multiplier_product hα hb) zero_le_one ?_⟩
  · exact fun j ↦ gradient_reciprocal N h n₂ n₃ n₄ j.2.val (direction_le N n₂ n₃ n₄ α j)
  · intro j
    rw [mul_comm, norm_mul, norm_star, ← norm_mul]
    exact gradient_reciprocal N h n₂ n₃ n₄ j.2.val (direction_le N n₂ n₃ n₄ β j)
  · intro j
    exact two_differences (lamReal_pos N h _ _ _ _) (direction_le N n₂ n₃ n₄ α j)
      (direction_le N n₂ n₃ n₄ β j)

end
end Aperanton.OneAndTwoDifferencesOnTheFreeVectorPropagator4D
