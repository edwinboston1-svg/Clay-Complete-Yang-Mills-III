/-
  Known answers of the module VariableSharpnessStepOfTheCentredMapOnTheInstrument4D.
  KA1: the floor at the side 2, the sharpness 1, the charged family, the triple (0, 0, 0).
  KA2: the number of that floor is 6/37.
  KA3: at the same values the fluctuation operator has a form of positive real part at zero
       amplitude.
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

namespace Aperanton.CentredVariableStepProbe

/-- KA1. -/
theorem ka1 (w : (Fin 4 × Fin (2 * 2)) × Fin 8 → ℂ) :
    min 1 (min 1 (6 / 37)) * nsq w
      ≤ reForm (((Matrix.blockDiagonal fun k ↦ vecOp (complexPhases (2 * 2)) (2 * 2) true true
              (aliasTriple 2 0 0 0 k).1 (aliasTriple 2 0 0 0 k).2.1
              (aliasTriple 2 0 0 0 k).2.2)
            + jetAdjoint (centredP 2 true 0 0 0) * penalty 2 1 * centredP 2 true 0 0 0).map
          Jet2.c0) w :=
  floor_centred_variable_rung 2 (le_refl 2) true true 0 0 0 zero_le_one w

/-- KA2. -/
theorem ka2 : min 1 (min (1 : ℝ) (6 / 37)) = 6 / 37 := by
  rw [min_eq_right (by norm_num : (6 / 37 : ℝ) ≤ 1),
    min_eq_right (by norm_num : (6 / 37 : ℝ) ≤ 1)]

/-- KA3. -/
theorem ka3 :
    PosRe (((Matrix.blockDiagonal fun k ↦ vecOp (complexPhases (2 * 2)) (2 * 2) true true
          (aliasTriple 2 0 0 0 k).1 (aliasTriple 2 0 0 0 k).2.1 (aliasTriple 2 0 0 0 k).2.2)
        + jetAdjoint (centredP 2 true 0 0 0) * penalty 2 1 * centredP 2 true 0 0 0).map
      Jet2.c0) :=
  (centred_vector_step 2 (le_refl 2) true true 0 0 0 (a := 1) one_pos).1

end Aperanton.CentredVariableStepProbe

#print axioms Aperanton.CentredVariableStepProbe.ka1
#print axioms Aperanton.CentredVariableStepProbe.ka2
#print axioms Aperanton.CentredVariableStepProbe.ka3
