/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D
import Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D

/-!
# The coarse difference in the centred Fourier symbol

Evaluate the exact rows of the centred reading at a single
polarisation. The row correction has a coarse difference as a
factor even at a boundary. The corner average is scalar.
-/
namespace Aperanton.FourierSymbolOfTheCentredWilsonCellFromItsExactRows4D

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
open Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D

set_option autoImplicit false
noncomputable section

def boxPhase {N : ℕ} [NeZero N] (z : Fin 4 → ℂ) (x : Torus4D (fun _ ↦ N)) :=
  ∏ i, z i ^ (x i).val

def bitPhase (z : Fin 4 → ℂ) (b : Cube 4) := ∏ i, z i ^ (if b i then 1 else 0 : ℕ)

def cellAverage (z : Fin 4 → ℂ) := (1 / 8 : ℂ) * ∑ b, bitPhase z b

def rowPolynomial (z : Fin 4 → ℂ) (μ ν : Fin 4) :=
  ∑ b : Cube 4, (rowCoef μ b ν : ℂ) * bitPhase z b

def cellSymbol (z : Fin 4 → ℂ) (μ ν : Fin 4) :=
  cellAverage z * unitPol ν μ + (1 - z μ ^ 2) * rowPolynomial z μ ν

variable {M : ℕ} [NeZero M]

theorem cell_coordinate (y : Torus4D (fun _ ↦ M)) (b : Cube 4) (i : Fin 4) :
    (blockSiteEquiv (y,b) i).val = 2 * (y i).val + if b i then 1 else 0 := by
  have hi : (y i).val < M := ZMod.val_lt _
  simp only [blockSiteEquiv, Equiv.coe_fn_mk, blockCoord1D, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by split <;> omega)

theorem box_phase_block (z : Fin 4 → ℂ) (y : Torus4D (fun _ ↦ M)) (b : Cube 4) :
    boxPhase z (blockSiteEquiv (y,b)) = boxPhase (fun i ↦ z i ^ 2) y * bitPhase z b := by
  unfold boxPhase bitPhase
  rw [← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [cell_coordinate, pow_add, pow_mul]

theorem box_phase_step {z : Fin 4 → ℂ} (hz : ∀ i, z i ^ (2 * M) = 1)
    (y : Torus4D (fun _ ↦ 2 * M)) (μ : Fin 4) :
    boxPhase z (stepTorus y μ) = boxPhase z y * z μ := by
  have h (i : Fin 4) : z i ^ (stepTorus y μ i).val =
      z i ^ (y i).val * if i = μ then z μ else 1 := by
    by_cases hi : i = μ
    · subst i
      simp only [stepTorus, Function.update_self, ↓reduceIte]
      exact pow_val_add_one (hz μ) (y μ)
    · simp [stepTorus, hi]
  simp only [boxPhase, h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ↓reduceIte]

theorem complex_cell_rows (F : LinkTorus4D (fun _ ↦ 2 * M) → ℂ)
    (y : Torus4D (fun _ ↦ M)) (μ : Fin 4) :
    boxRead (N := fun _ ↦ M) F y μ =
      (1 / 8 : ℂ) * ∑ b : Cube 4, F (blockSiteEquiv (y,b), μ) +
        ∑ b : Cube 4, ∑ ν : Fin 4, (rowCoef μ b ν : ℂ) *
          (F (blockSiteEquiv (y,b), ν) - F (blockSiteEquiv (stepTorus y μ,b), ν)) := by
  let X := fun e ↦ (Matrix.of fun _ _ ↦ F e : Matrix (Fin 1) (Fin 1) ℂ)
  have he := (centredReading_apply_boxRead X y μ 0 0).symm.trans (centredReading_apply X y μ 0 0)
  simpa only [X, Matrix.of_apply, rowCoef, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using he

theorem box_symbol {z : Fin 4 → ℂ} (hz : ∀ i, z i ^ (2 * (2 * M)) = 1)
    (y : Torus4D (fun _ ↦ 2 * M)) (μ ν : Fin 4) :
    boxRead (N := fun _ ↦ 2 * M) (fun e ↦ boxPhase z e.1 * unitPol ν e.2) y μ =
      boxPhase (fun i ↦ z i ^ 2) y * cellSymbol z μ ν := by
  have hh (i : Fin 4) : (z i ^ 2) ^ (2 * M) = 1 := by rw [← pow_mul, hz]
  rw [complex_cell_rows]
  simp only [box_phase_block, box_phase_step (z := fun i ↦ z i ^ 2) hh]
  unfold cellSymbol cellAverage rowPolynomial
  let w := boxPhase (fun i ↦ z i ^ 2) y
  have he (b : Cube 4) :
      (∑ ρ : Fin 4, (rowCoef μ b ρ : ℂ) *
        (w * bitPhase z b * unitPol ν ρ - w * z μ ^ 2 * bitPhase z b * unitPol ν ρ)) =
        w * (1 - z μ ^ 2) * ((rowCoef μ b ν : ℂ) * bitPhase z b) := by
    rw [Finset.sum_eq_single ν]
    · simp only [unitPol, ↓reduceIte]; ring
    · intro ρ _ hr
      simp [unitPol, hr]
    · exact fun h ↦ (h (mem_univ ν)).elim
  unfold w at he
  simp only [he, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end
end Aperanton.FourierSymbolOfTheCentredWilsonCellFromItsExactRows4D
