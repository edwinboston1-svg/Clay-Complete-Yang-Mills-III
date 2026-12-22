/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D

/-!
# The actual Wilson reading on the full alias tree

A letter names one of the eight momentum triples joined in a step.
The leading letter names the newest alias. The remaining letters
select the parent block. Splitting off the leading letter is an
equivalence with the input indices of the direct sum of readings.
-/
namespace Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D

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
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D

set_option autoImplicit false
noncomputable section

abbrev Word (j : ℕ) := Fin j → Fin 8
abbrev Triple := ℕ × ℕ × ℕ

def levelSide (M : ℕ) : ℕ → ℕ
  | 0 => M
  | j+1 => 2 * levelSide M j

theorem level_side_eq (M j : ℕ) : levelSide M j = 2 ^ j * M := by
  induction j with
  | zero => simp [levelSide]
  | succ j ih => rw [levelSide, ih, pow_succ]; ring

theorem level_side_ge (M j : ℕ) : M ≤ levelSide M j := by
  rw [level_side_eq]
  exact Nat.le_mul_of_pos_left M (by positivity)

instance (M : ℕ) [NeZero M] (j : ℕ) : NeZero (levelSide M j) :=
  ⟨(lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne M)) (level_side_ge M j)).ne'⟩

def wordTriple (M : ℕ) (T : Triple) : (j : ℕ) → Word j → Triple
  | 0, _ => T
  | j+1, w =>
    let p := wordTriple M T j (Fin.tail w)
    aliasTriple (levelSide M j) p.1 p.2.1 p.2.2 (w 0)

abbrev levelIdx (M j : ℕ) := Idx (levelSide M j) × Word j

def splitAlias (M j : ℕ) :
    levelIdx M (j+1) ≃ (Idx (2 * levelSide M j) × Fin 8) × Word j :=
  (Equiv.prodCongr (Equiv.refl _) (Fin.consEquiv (fun _ : Fin (j+1) ↦ Fin 8)).symm).trans
    (Equiv.prodAssoc _ _ _).symm

def oneQ (N : ℕ) (c : Bool) (T : Triple) := normQ N c T.1 T.2.1 T.2.2

def oneQd (N : ℕ) (c : Bool) (T : Triple) := normQd N c T.1 T.2.1 T.2.2

def oneG (N : ℕ) (c s : Bool) (T : Triple) :=
  vecOp (complexPhases N) N c s T.1 T.2.1 T.2.2

def allQ (M : ℕ) (c : Bool) (T : Triple) (j : ℕ) :
    Matrix (levelIdx M j) (levelIdx M (j+1)) (Jet2 ℂ) :=
  ((Matrix.blockDiagonal (fun w ↦ oneQ (levelSide M j) c (wordTriple M T j w))).submatrix
    (Equiv.refl _) (splitAlias M j)).map (amplitudeJet (levelAmplitude j))

def allQd (M : ℕ) (c : Bool) (T : Triple) (j : ℕ) :
    Matrix (levelIdx M (j+1)) (levelIdx M j) (Jet2 ℂ) :=
  ((Matrix.blockDiagonal (fun w ↦ oneQd (levelSide M j) c (wordTriple M T j w))).submatrix
    (splitAlias M j) (Equiv.refl _)).map (amplitudeJet (levelAmplitude j))

def allG (M : ℕ) (c s : Bool) (T : Triple) (j : ℕ) :
    Matrix (levelIdx M j) (levelIdx M j) (Jet2 ℂ) :=
  (Matrix.blockDiagonal fun w ↦ oneG (levelSide M j) c s (wordTriple M T j w)).map
    (amplitudeJet (levelAmplitude j))

theorem all_adjoint (M : ℕ) (c : Bool) (T : Triple) (j : ℕ) :
    (allQd M c T j).map Jet2.c0 = ((allQ M c T j).map Jet2.c0)ᴴ := by
  let N := levelSide M j
  let A := fun w ↦ oneQ N c (wordTriple M T j w)
  let D := fun w ↦ oneQd N c (wordTriple M T j w)
  have hd : (Matrix.blockDiagonal D).map Jet2.c0 =
      ((Matrix.blockDiagonal A).map Jet2.c0)ᴴ := by
    rw [Matrix.blockDiagonal_map _ _ rfl, Matrix.blockDiagonal_map _ _ rfl,
      Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext fun w ↦ normQd_c0 _ _ _ _ _)
  rw [allQd, allQ, amplitude_c0, amplitude_c0]
  change ((Matrix.blockDiagonal D).map Jet2.c0).submatrix (splitAlias M j) (Equiv.refl _) =
    (((Matrix.blockDiagonal A).map Jet2.c0).submatrix (Equiv.refl _) (splitAlias M j))ᴴ
  rw [hd, Matrix.conjTranspose_submatrix]

theorem all_positive (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (T : Triple) (j : ℕ) :
    PosRe ((allG M c s T j).map Jet2.c0) := by
  rw [allG, amplitude_c0, map_c0_blockDiagonal]
  exact posRe_blockDiagonal _ fun w ↦
    posRe_vecOp_c0 _ (hM.trans (level_side_ge M j)) c s _ _ _

end
end Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D
