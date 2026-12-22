/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FourierSymbolOfTheCentredWilsonCellFromItsExactRows4D
import Aperanton.FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D

/-!
# A single alias wave of the centred Wilson matrix

For one child momentum and polarisation the antiperiodic sign
recovers the corresponding periodic wave on the doubled box.
Evaluate its reading on the chain. This gives the exact symbol
of the normalized matrix at zero background.
-/
namespace Aperanton.ActionOfTheCentredWilsonMatrixOnEverySingleAliasWave4D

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
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
open Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D
open Aperanton.FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D
open Aperanton.FourierSymbolOfTheCentredWilsonCellFromItsExactRows4D

set_option autoImplicit false
noncomputable section

variable {M : ℕ} [NeZero M]

def childPhase (M n₂ n₃ n₄ q : ℕ) (k : Fin 8) :=
  let T := aliasTriple M n₂ n₃ n₄ k
  oddTuple (2 * M) T.1 T.2.1 T.2.2 q

def pureWave (M : ℕ) (p : Idx (2 * M)) (k : Fin 8) (i : Idx (2 * M) × Fin 8) : ℂ :=
  if i.2 = k then wave 4 (2 * M) i.1 p else 0

omit [NeZero M] in
theorem child_phase_norm (n₂ n₃ n₄ q : ℕ) (k : Fin 8) (i : Fin 4) :
    ‖childPhase M n₂ n₃ n₄ q k i‖ = 1 := by
  fin_cases i <;> simp [childPhase, oddTuple, oddPhase, phase_unit]

theorem child_period (n₂ n₃ n₄ q : ℕ) (k : Fin 8) (i : Fin 4) :
    childPhase M n₂ n₃ n₄ q k i ^ (2 * (2 * M)) = 1 := by
  fin_cases i <;> dsimp [childPhase, oddTuple] <;> exact phE_pow M (NeZero.pos _) _

theorem signed_power {z : ℂ} (hz : z ^ M = -1) (x : Site4D (fun _ ↦ 2 * M)) :
    halfSign x * z ^ (chainPos x).val = z ^ (x 0).val := by
  have h0 : (x 0).val < 2 * M := ZMod.val_lt _
  by_cases h : (x 0).val < M
  · simp [halfSign, h, chainPos, Nat.mod_eq_of_lt h]
  · have hv : (x 0).val % M = (x 0).val - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [halfSign, h, ↓reduceIte, chainPos, hv]
    conv_rhs => rw [show (x 0).val = M + ((x 0).val - M) by omega, pow_add, hz]

theorem pure_plane (n₂ n₃ n₄ : ℕ) (p : Idx (2 * M)) (k : Fin 8)
    (e : Link4D (fun _ ↦ 2 * (2 * M))) :
    planeField M n₂ n₃ n₄ (pureWave M p k) e =
      boxPhase (childPhase M n₂ n₃ n₄ p.2.val k) e.1 * unitPol p.1 e.2 := by
  have L := complexPhases_law (2 * M) (NeZero.pos _)
  have hv : oddPhase (2 * M) p.2.val ^ (2 * M) = -1 := by
    unfold oddPhase
    rw [← L.e_mul, L.e_odd_mul_N]
  have he := signed_power hv e.1
  unfold planeField
  rw [Finset.sum_eq_single k]
  · simp only [pureWave, ↓reduceIte, wave, planeU, Matrix.of_apply, L.e_mul (2 * p.2.val + 1),
      boxPhase, Fin.prod_univ_four]
    let T := aliasTriple M n₂ n₃ n₄ k
    let w := oddPhase (2 * M) p.2.val
    let u := phE M T.1 ^ (e.1 1).val
    let v := phE M T.2.1 ^ (e.1 2).val
    let t := phE M T.2.2 ^ (e.1 3).val
    change halfSign e.1 * u * v * t *
        (unitPol p.1 e.2 * w ^ (chainPos e.1).val) =
      w ^ (e.1 0).val * u * v * t * unitPol p.1 e.2
    rw [show w ^ (e.1 0).val = halfSign e.1 * w ^ (chainPos e.1).val from he.symm]
    ring
  · intro j _ h
    simp [pureWave, h]
  · exact fun h ↦ (h (mem_univ _)).elim

def axisSite (M : ℕ) (x : Fin M) : Site4D (fun _ ↦ 2 * M) :=
  fun i ↦ if i = 0 then (x.val : ZMod (2 * M)) else 0

omit [NeZero M] in
theorem axis_value (x : Fin M) : (axisSite M x 0).val = x.val := by
  simp only [axisSite, ↓reduceIte, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by omega)

theorem axis_position (x : Fin M) : chainPos (axisSite M x) = x := by
  apply Fin.ext
  simp only [chainPos, axis_value, Nat.mod_eq_of_lt x.isLt]

theorem axis_phase (n₂ n₃ n₄ : ℕ) (x : Fin M) :
    planePhase (phE M n₂) (phE M n₃) (phE M n₄)
      (dblSite4D (Nf := fun _ ↦ 2 * (2 * M)) (axisSite M x)) = 1 := by
  have h : 2 * (axisSite M x 0).val < 2 * M := by rw [axis_value]; omega
  simp only [planePhase, halfSign, val_dbl, h, ↓reduceIte]
  simp [axisSite]

theorem box_axis (z : Fin 4 → ℂ) (x : Fin M) :
    boxPhase z (axisSite M x) = z 0 ^ x.val := by
  rw [boxPhase, Fin.prod_univ_four, axis_value]
  simp [axisSite]

theorem single_alias_action (c : Bool) (n₂ n₃ n₄ : ℕ) (p : Idx (2 * M)) (k : Fin 8)
    (μ : Fin 4) (x : Fin M) :
    (∑ i, (centredP M c n₂ n₃ n₄ (μ,x) i).c0 * pureWave M p k i) =
      (phE M p.2.val ^ 2) ^ x.val *
        cellSymbol (childPhase M n₂ n₃ n₄ p.2.val k) μ p.1 := by
  have h := boxRead_planeField M c n₂ n₃ n₄ (pureWave M p k) (axisSite M x) μ
  rw [funext (pure_plane n₂ n₃ n₄ p k), box_symbol (child_period n₂ n₃ n₄ p.2.val k),
    box_axis, axis_phase, one_mul, axis_position] at h
  exact h.symm

def normalizedSymbol (z : Fin 4 → ℂ) (μ ν : Fin 4) :=
  ((Real.sqrt 8 : ℝ) : ℂ)⁻¹ * cellSymbol z μ ν

theorem normalized_alias_action (c : Bool) (n₂ n₃ n₄ : ℕ) (p : Idx (2 * M)) (k : Fin 8)
    (μ : Fin 4) (x : Fin M) :
    (∑ i, (normQ M c n₂ n₃ n₄ (μ,x) i).c0 * pureWave M p k i) =
      (phE M p.2.val ^ 2) ^ x.val *
        normalizedSymbol (childPhase M n₂ n₃ n₄ p.2.val k) μ p.1 := by
  change (∑ i, ((normQ M c n₂ n₃ n₄).map Jet2.c0) (μ,x) i * pureWave M p k i) = _
  rw [normQ_c0]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, mul_assoc, ← Finset.mul_sum]
  rw [single_alias_action]
  unfold normalizedSymbol
  ring

end
end Aperanton.ActionOfTheCentredWilsonMatrixOnEverySingleAliasWave4D
