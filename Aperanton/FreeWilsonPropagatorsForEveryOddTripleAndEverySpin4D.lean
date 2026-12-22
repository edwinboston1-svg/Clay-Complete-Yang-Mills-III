/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D
import Aperanton.OperatorBoundsFromTheUnnormalisedWilsonPlaneWaves4D

/-!
# Quantitative free inverse bounds on the two operators

The eigenvalue formula holds for vector and ghost polarisations.
Use the reciprocal multiplier on the antiperiodic modes to bound
the inverse on the actual unnormalised Fourier basis.
-/
namespace Aperanton.FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D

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

set_option autoImplicit false
noncomputable section

def wave (K N : ℕ) : Matrix (Fin K × Fin N) (Fin K × Fin N) ℂ := planeU (complexPhases N) N

def invSymbol (K N n₂ n₃ n₄ : ℕ) (j : Fin K × Fin N) :=
  (dispersion N n₂ n₃ n₄ j.2.val : ℂ)⁻¹

theorem wave_sq (K N : ℕ) (hN : 0 < N) :
    (wave K N)ᴴ * wave K N = (N : ℂ) • (1 : Matrix (Fin K × Fin N) (Fin K × Fin N) ℂ) := by
  unfold wave
  rw [← planeUs_eq_conjTranspose]
  exact (complexPhases_law N hN).planeUs_mul_planeU hN

theorem wave_inverse {K N : ℕ} (hN : 0 < N) (n₂ n₃ n₄ : ℕ)
    {A : Matrix (Fin K × Fin N) (Fin K × Fin N) ℂ} (hp : PosRe A)
    (h : (wave K N)ᴴ * A * wave K N = (N : ℂ) •
      diagonal (fun j : Fin K × Fin N ↦ (dispersion N n₂ n₃ n₄ j.2.val : ℂ))) :
    A⁻¹ * wave K N = wave K N * diagonal (invSymbol K N n₂ n₃ n₄) := by
  have he := wave_action (Nat.cast_ne_zero.mpr hN.ne') (wave_sq K N hN) h
  refine multiplier_inverse he (isUnit_iff_ne_zero.mpr (det_ne_zero_of_posRe hp)) fun j ↦ ?_
  exact Complex.ofReal_ne_zero.mpr (lamReal_pos N hN _ _ _ _).ne'

theorem vector_inverse (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n₂ n₃ n₄ : ℕ) :
    ((vecOp (complexPhases N) N c s n₂ n₃ n₄).map Jet2.c0)⁻¹ * wave 4 N =
      wave 4 N * diagonal (invSymbol 4 N n₂ n₃ n₄) := by
  have hp : 0 < N := by omega
  refine wave_inverse hp n₂ n₃ n₄ (posRe_vecOp_c0 N hN c s n₂ n₃ n₄) ?_
  unfold wave
  rw [← planeUs_eq_conjTranspose]
  have L := complexPhases_law N hp
  refine L.planeUs_mul_c0_mul_planeU hp (by decide : 0 < 4)
    (fun c₀ c₁ ↦ vecTerms (complexPhases N) c s (oddPhase N n₂) (oddPhase N n₃)
      (oddPhase N n₄) c₀ c₁) (fun q ↦ (dispersion N n₂ n₃ n₄ q : ℂ))
    (fun q p q' p' ↦ vecTerms_isQuad _ c s _ _ _ q p q' p') ?_
  intro q p p'
  rw [dispersion, ← lamOf_complex_eq]
  exact L.vecTerms_feynman c s _ _ _ q p p'

theorem ghost_inverse (N : ℕ) (hN : 3 ≤ N) (n₂ n₃ n₄ : ℕ) :
    ((ghOp (complexPhases N) N n₂ n₃ n₄).map Jet2.c0)⁻¹ * wave 1 N =
      wave 1 N * diagonal (invSymbol 1 N n₂ n₃ n₄) := by
  have hp : 0 < N := by omega
  refine wave_inverse hp n₂ n₃ n₄ (posRe_ghOp_c0 N hN n₂ n₃ n₄) ?_
  unfold wave
  rw [← planeUs_eq_conjTranspose]
  refine (complexPhases_law N hp).planeUs_mul_c0_mul_planeU hp (by decide : 0 < 1)
    (fun c₀ _ ↦ ghTerms (complexPhases N) (oddPhase N n₂) (oddPhase N n₃)
      (oddPhase N n₄) c₀) (fun q ↦ (dispersion N n₂ n₃ n₄ q : ℂ))
    (fun q p q' p' ↦ ghTerms_isQuad _ _ _ _ q p q' p') ?_
  intro q p p'
  rw [dispersion, ← lamOf_complex_eq]
  exact ghTerms_feynman _ _ _ _ q p p'

theorem propagator_bound {K N : ℕ} (hN : 0 < N) (n₂ n₃ n₄ : ℕ)
    {A : Matrix (Fin K × Fin N) (Fin K × Fin N) (Jet2 ℂ)}
    (h : (A.map Jet2.c0)⁻¹ * wave K N = wave K N * diagonal (invSymbol K N n₂ n₃ n₄))
    (t : ℝ) :
    coefficientNorm t (freeProp A) ≤ ((N : ℝ) / 4) ^ 2 := by
  unfold coefficientNorm
  rw [map_c0_freeProp, map_c1_freeProp, map_c2_freeProp, norm_zero, mul_zero, mul_zero,
    add_zero, add_zero]
  exact multiplier_norm (Nat.cast_ne_zero.mpr hN.ne') (wave_sq K N hN) h
    (sq_nonneg _) fun j ↦ reciprocal_dispersion N hN n₂ n₃ n₄ j.2.val

theorem vector_propagator_bound (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n₂ n₃ n₄ : ℕ) (t : ℝ) :
    coefficientNorm t (freeProp (vecOp (complexPhases N) N c s n₂ n₃ n₄)) ≤
      ((N : ℝ) / 4) ^ 2 :=
  propagator_bound (by omega) n₂ n₃ n₄ (vector_inverse N hN c s n₂ n₃ n₄) t

theorem ghost_propagator_bound (N : ℕ) (hN : 3 ≤ N) (n₂ n₃ n₄ : ℕ) (t : ℝ) :
    coefficientNorm t (freeProp (ghOp (complexPhases N) N n₂ n₃ n₄)) ≤
      ((N : ℝ) / 4) ^ 2 :=
  propagator_bound (by omega) n₂ n₃ n₄ (ghost_inverse N hN n₂ n₃ n₄) t

end
end Aperanton.FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D
