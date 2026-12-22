/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SixteenSignedChildrenOfEachAntiperiodicWilsonFrequency4D

/-!
# Direct sum over the parent momenta

Reindex the columns of the fine transform without changing its
rows. The result intertwines the actual block map and a direct
sum of four by sixty-four matrices. The transforms on opposite
sides have squared norms M and 2M.
-/
namespace Aperanton.BlockDiagonalActionOfTheCentredWilsonReadingInFrequencySpace4D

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
open Aperanton.LatticeGaugeModel4D
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D
open Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
open Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D
open Aperanton.FourierSymbolOfTheCentredWilsonCellFromItsExactRows4D
open Aperanton.OperatorBoundsFromTheUnnormalisedWilsonPlaneWaves4D
open Aperanton.FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D
open Aperanton.ActionOfTheCentredWilsonMatrixOnEverySingleAliasWave4D
open Aperanton.AliasEnergyAndFirstDifferenceOfTheCentredCornerAverage4D
open Aperanton.SixteenSignedChildrenOfEachAntiperiodicWilsonFrequency4D

set_option autoImplicit false
noncomputable section

abbrev Children := Fin 2 × Fin 8
abbrev Column := Fin 4 × Children
abbrev Fine (M : ℕ) := Idx (2 * M) × Fin 8

def regroup (M : ℕ) : (Column × Fin M) ≃ Fine M where
  toFun p := ((p.1.1, fineIndex p.2 p.1.2), p.1.2.2)
  invFun i := ((i.1.1, ((finProdFinEquiv.symm i.1.2).1, i.2)),
    (finProdFinEquiv.symm i.1.2).2)
  left_inv := by
    rintro ⟨⟨ν, b, k⟩, q⟩
    simp [fineIndex]
  right_inv := by
    rintro ⟨⟨ν, q⟩, k⟩
    change ((ν, finProdFinEquiv (finProdFinEquiv.symm q)), k) = ((ν, q), k)
    rw [Equiv.apply_symm_apply]

def waves (M : ℕ) : Matrix (Fine M) (Fine M) ℂ :=
  blockDiagonal (fun _ : Fin 8 ↦ wave 4 (2 * M))

def childWaves (M : ℕ) : Matrix (Fine M) (Column × Fin M) ℂ :=
  (waves M).submatrix id (regroup M)

def phases (M n₂ n₃ n₄ : ℕ) (q : Fin M) (p : Children) :=
  childPhase M n₂ n₃ n₄ (fineIndex q p).val p.2

def localBlock (M n₂ n₃ n₄ : ℕ) (q : Fin M) : Matrix (Fin 4) Column ℂ :=
  Matrix.of fun μ j ↦ normalizedSymbol (phases M n₂ n₃ n₄ q j.2) μ j.1

variable {M : ℕ} [NeZero M]

theorem waves_sq (M : ℕ) [NeZero M] :
    (waves M)ᴴ * waves M = ((2 * M : ℕ) : ℂ) • (1 : Matrix (Fine M) (Fine M) ℂ) := by
  unfold waves
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp_rw [wave_sq 4 (2 * M) (NeZero.pos _)]
  exact (blockDiagonal_smul ((2 * M : ℕ) : ℂ)
    (1 : Fin 8 → Matrix (Idx (2 * M)) (Idx (2 * M)) ℂ)).trans
    (congrArg (((2 * M : ℕ) : ℂ) • ·) blockDiagonal_one)

theorem child_waves_reverse (M : ℕ) [NeZero M] :
    childWaves M * (childWaves M)ᴴ = ((2 * M : ℕ) : ℂ) • (1 : Matrix (Fine M) (Fine M) ℂ) := by
  unfold childWaves
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  have hn : ((2 * M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  exact wave_reverse hn (waves_sq M)

omit [NeZero M] in
theorem child_waves_col (q : Fin M) (j : Column) (i : Fine M) :
    childWaves M i (j, q) = pureWave M (j.1, fineIndex q j.2) j.2.2 i := rfl

theorem parent_row (U : Fin M → Matrix (Fin 4) Column ℂ)
    (μ : Fin 4) (x q : Fin M) (j : Column) :
    (wave 4 M * blockDiagonal U) (μ, x) (j, q) = (oddPhase M q.val) ^ x.val * U q μ j := by
  have L := complexPhases_law M (NeZero.pos _)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [wave, planeU, unitPol, blockDiagonal_apply, oddPhase, ← L.e_mul]

theorem block_action (c : Bool) (n₂ n₃ n₄ : ℕ) :
    (normQ M c n₂ n₃ n₄).map Jet2.c0 * childWaves M =
      wave 4 M * blockDiagonal (localBlock M n₂ n₃ n₄) := by
  refine Matrix.ext fun ⟨μ, x⟩ ⟨j, q⟩ ↦ ?_
  rw [parent_row, Matrix.mul_apply]
  simp only [Matrix.map_apply, child_waves_col]
  rw [normalized_alias_action]
  have h := congrFun (fibre_parent n₂ n₃ n₄ q j.2) 0
  have h' : phE M (fineIndex q j.2).val ^ 2 = oddPhase M q.val := h
  rw [h']
  rfl

end
end Aperanton.BlockDiagonalActionOfTheCentredWilsonReadingInFrequencySpace4D
