/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D
import Aperanton.RelabellingTheWilsonAliasIndicesPreservesTheWeightedNorm4D

/-!
# Scaling and direct sums on the vector levels

Invert only at order zero, where each block is nonsingular. The amplitude acts on
the full error after the inverse has been taken.
-/
namespace Aperanton.ScalingAndDirectSumsOfTheActualWilsonPropagatorDefects4D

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
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D
open Aperanton.UniformOperatorBoundsOnAllWilsonAliasSums4D
open Aperanton.RelabellingTheWilsonAliasIndicesPreservesTheWeightedNorm4D
open Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D

set_option autoImplicit false
noncomputable section

variable {m n l o : Type*} [DecidableEq o] (a : ℝ)

def collect (A : o → Matrix m n (Jet2 ℂ)) :=
  (blockDiagonal A).map (amplitudeJet a)

theorem collect_sub (A B : o → Matrix m n (Jet2 ℂ)) :
    collect a A - collect a B = collect a (fun k ↦ A k - B k) := by
  unfold collect
  change _ = ((blockDiagonal (A - B)).map (amplitudeJet a))
  rw [blockDiagonal_sub, Matrix.map_sub _ (map_sub (amplitudeJet a))]

theorem collect_scale (z : ℂ) (A : o → Matrix m n (Jet2 ℂ)) :
    constHom z • collect a A = collect a (fun k ↦ constHom z • A k) := by
  have h : amplitudeJet a (constHom z) = constHom z := by
    ext <;> simp [amplitudeJet]
  unfold collect
  change _ = (blockDiagonal (constHom z • A)).map (amplitudeJet a)
  rw [blockDiagonal_smul]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, map_mul, h]

theorem collect_one [DecidableEq m] :
    (1 : Matrix (m × o) (m × o) (Jet2 ℂ)) = collect a (1 : o → Matrix m m (Jet2 ℂ)) := by
  rw [collect, blockDiagonal_one]
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable [Fintype o]

theorem collect_mul [Fintype n] (A : o → Matrix m n (Jet2 ℂ))
    (B : o → Matrix n l (Jet2 ℂ)) :
    collect a A * collect a B = collect a (fun k ↦ A k * B k) := by
  unfold collect
  rw [← amplitude_mul, ← blockDiagonal_mul]

variable [Fintype m] [DecidableEq m]

theorem collect_free (A : o → Matrix m m (Jet2 ℂ))
    (h : ∀ k, det ((A k).map Jet2.c0) ≠ 0) :
    freeProp (collect a A) = collect a (fun k ↦ freeProp (A k)) := by
  unfold collect freeProp
  rw [amplitude_c0, map_c0_blockDiagonal, inv_blockDiagonal _
    (fun k ↦ isUnit_iff_ne_zero.mpr (h k)), blockDiagonal_map _ _ (map_zero constHom)]
  refine Matrix.ext fun ⟨i, p⟩ ⟨j, q⟩ ↦ ?_
  simp only [Matrix.map_apply, blockDiagonal_apply]
  split
  · ext <;> simp [amplitudeJet]
  · simp

theorem collect_left (A : o → Matrix m m (Jet2 ℂ))
    (h : ∀ k, det ((A k).map Jet2.c0) ≠ 0) :
    1 - freeProp (collect a A) * collect a A =
      collect a (fun k ↦ 1 - freeProp (A k) * A k) := by
  rw [collect_free a A h, collect_mul, collect_one a]
  exact collect_sub a _ _

theorem collect_right (A : o → Matrix m m (Jet2 ℂ))
    (h : ∀ k, det ((A k).map Jet2.c0) ≠ 0) :
    1 - collect a A * freeProp (collect a A) =
      collect a (fun k ↦ 1 - A k * freeProp (A k)) := by
  rw [collect_free a A h, collect_mul, collect_one a]
  exact collect_sub a _ _

end
end Aperanton.ScalingAndDirectSumsOfTheActualWilsonPropagatorDefects4D
