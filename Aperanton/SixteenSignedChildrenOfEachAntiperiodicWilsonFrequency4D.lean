/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ActionOfTheCentredWilsonMatrixOnEverySingleAliasWave4D
import Aperanton.AliasEnergyAndFirstDifferenceOfTheCentredCornerAverage4D

/-!
# Frequencies joined by one Wilson block

One bit comes from the fine chain, and three come from the
alias index. The full fibre consists of all sixteen sign
choices. Its energy identity uses the actual averaging stencil.
-/
namespace Aperanton.SixteenSignedChildrenOfEachAntiperiodicWilsonFrequency4D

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
open Aperanton.ActionOfTheCentredWilsonMatrixOnEverySingleAliasWave4D
open Aperanton.AliasEnergyAndFirstDifferenceOfTheCentredCornerAverage4D

set_option autoImplicit false
noncomputable section

def codeBits (p : Fin 2 × Fin 8) : Cube 4 :=
  ![decide (p.1.val = 1), decide (p.2.val % 2 = 1),
    decide (p.2.val / 2 % 2 = 1), decide (p.2.val / 4 = 1)]

def signEquiv : (Fin 2 × Fin 8) ≃ Cube 4 := Equiv.ofBijective codeBits (by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [codeBits] at h0 h1 h2 h3
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · simp [Cube])

theorem phase_double (M n : ℕ) :
    (complexPhases (2 * M)).e n ^ 2 = (complexPhases M).e n := by
  simp only [complexPhases, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [div_mul_eq_div_div]
  ring

theorem phase_square (M n : ℕ) : phE M n ^ 2 = oddPhase M n :=
  phase_double M (2 * n + 1)

theorem sign_bit {M : ℕ} (hM : 0 < M) (n b : ℕ) (hb : b < 2) :
    oddPhase (2 * M) (n + M * b) =
      if decide (b = 1) then -oddPhase (2 * M) n else oddPhase (2 * M) n := by
  change phE M (n + M * b) = if decide (b = 1) then -phE M n else phE M n
  rw [phE_alias M hM]
  interval_cases b <;> simp

variable {M : ℕ} [NeZero M]

def fineIndex (q : Fin M) (p : Fin 2 × Fin 8) := finProdFinEquiv (p.1, q)

theorem fibre_signs (n₂ n₃ n₄ : ℕ) (q : Fin M) (p : Fin 2 × Fin 8) :
    childPhase M n₂ n₃ n₄ (fineIndex q p).val p.2 =
      signedPhase (oddTuple (2 * M) n₂ n₃ n₄ q.val) (signEquiv p) := by
  funext i
  have hM := NeZero.pos M
  have hx : (fineIndex q p).val = q.val + M * p.1.val := rfl
  change _ = signedPhase _ (codeBits p) i
  rw [hx]
  fin_cases i
  · exact sign_bit hM q.val p.1.val p.1.isLt
  · exact sign_bit hM n₂ (p.2.val % 2) (by omega)
  · exact sign_bit hM n₃ (p.2.val / 2 % 2) (by omega)
  · exact sign_bit hM n₄ (p.2.val / 4) (by omega)

theorem fibre_parent (n₂ n₃ n₄ : ℕ) (q : Fin M) (p : Fin 2 × Fin 8) :
    (fun i ↦ childPhase M n₂ n₃ n₄ (fineIndex q p).val p.2 i ^ 2) =
      oddTuple M n₂ n₃ n₄ q.val := by
  rw [fibre_signs]
  funext i
  have h : (oddTuple (2 * M) n₂ n₃ n₄ q.val i) ^ 2 = oddTuple M n₂ n₃ n₄ q.val i := by
    fin_cases i <;> exact phase_square M _
  unfold signedPhase
  split <;> simp only [neg_sq, h]

theorem fibre_average_mass (n₂ n₃ n₄ : ℕ) (q : Fin M) :
    (∑ p : Fin 2 × Fin 8,
      ‖cellAverage (childPhase M n₂ n₃ n₄ (fineIndex q p).val p.2)‖ ^ 2) = 4 := by
  simp_rw [fibre_signs]
  rw [Equiv.sum_comp signEquiv (fun b ↦
    ‖cellAverage (signedPhase (oddTuple (2 * M) n₂ n₃ n₄ q.val) b)‖ ^ 2)]
  apply corner_isometry
  intro i
  fin_cases i <;> exact phase_unit _ _

end
end Aperanton.SixteenSignedChildrenOfEachAntiperiodicWilsonFrequency4D
