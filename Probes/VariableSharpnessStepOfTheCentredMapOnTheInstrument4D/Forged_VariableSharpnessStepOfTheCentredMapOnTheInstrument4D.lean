/-
  A forged claim on the module VariableSharpnessStepOfTheCentredMapOnTheInstrument4D: the floor
  of the fluctuation operator is said to be min(1, a, 7/37); the staked proof term is
  floor_centred_variable_rung.  The kernel must refuse it with one error, a type mismatch.
-/
import Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.VariableSharpnessOfTheStapledJet4D
open Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D

namespace Aperanton.CentredVariableStepForged

theorem forged (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    min 1 (min a (7 / 37)) * nsq w
      ≤ reForm (((Matrix.blockDiagonal fun k ↦ vecOp (complexPhases (2 * M)) (2 * M) c s
              (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
              (aliasTriple M n2 n3 n4 k).2.2)
            + jetAdjoint (centredP M c n2 n3 n4) * penalty M a * centredP M c n2 n3 n4).map
          Jet2.c0) w :=
  floor_centred_variable_rung M hM c s n2 n3 n4 ha w

end Aperanton.CentredVariableStepForged
