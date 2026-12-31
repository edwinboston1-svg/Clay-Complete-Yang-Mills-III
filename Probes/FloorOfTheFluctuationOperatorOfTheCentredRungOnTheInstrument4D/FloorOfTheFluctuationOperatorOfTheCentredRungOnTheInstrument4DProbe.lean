/-
  Known answers of the module FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D.
  KA1: the covariant forward difference of the vector zero is zero.
  KA2: at the phases one the squared moduli of the four numbers add up to the denominator of
       the propagator at the phases one.
  KA3: the form of the free vector operator at the side 3 is zero at the vector zero.
  KA4: the floor at the side 2, the sharpness 1, the charged family with its magnetic-moment
       terms and the triple (0, 0, 0).
  KA5: at the sharpness 1 the floor is 6/37.
-/
import Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D (reForm nsq)
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D (lamReal)
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D (aliasTriple jetAdjoint)
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D

namespace Aperanton.FloorOfTheFluctuationOperatorProbe

/-- KA1. -/
theorem ka1 (N : ℕ) (E2 E3 E4 : ℂ) (α : Fin 4) (i : Fin 4 × Fin N) :
    (diffMat N E2 E3 E4 α *ᵥ fun _ ↦ 0) i = 0 := by
  rw [diffMat_mulVec]
  simp

/-- KA2. -/
theorem ka2 (N : ℕ) (j : Fin 4 × Fin N) :
    ∑ α : Fin 4, star (diffSym N 1 1 1 α) j * diffSym N 1 1 1 α j
      = ((lamReal N 1 1 1 j.2.val : ℝ) : ℂ) :=
  sum_star_diffSym N 1 1 1 j

/-- KA3. -/
theorem ka3 : reForm ((vecOp (complexPhases 3) 3 true true 0 0 0).map Jet2.c0) (fun _ ↦ 0)
    = 0 := by
  rw [reForm_vecOp_c0 3 (le_refl 3)]
  simp

/-- KA4. -/
theorem ka4 (w : (Fin 4 × Fin (2 * 2)) × Fin 8 → ℂ) :
    min 1 (min 1 (6 / 37)) * nsq w
      ≤ reForm (((Matrix.blockDiagonal fun k ↦ vecOp (complexPhases (2 * 2)) (2 * 2) true true
              (aliasTriple 2 0 0 0 k).1 (aliasTriple 2 0 0 0 k).2.1 (aliasTriple 2 0 0 0 k).2.2)
            + constHom ((1 : ℝ) : ℂ)
              • (jetAdjoint (centredP 2 true 0 0 0) * centredP 2 true 0 0 0)).map
          Jet2.c0) w :=
  floor_rungOp_centredP 2 (le_refl 2) true true 0 0 0 zero_le_one w

/-- KA5. -/
theorem ka5 : min (1 : ℝ) (min 1 (6 / 37)) = 6 / 37 := by
  rw [min_eq_right (by norm_num : (6 / 37 : ℝ) ≤ 1), min_eq_right (by norm_num : (6 / 37 : ℝ) ≤ 1)]

end Aperanton.FloorOfTheFluctuationOperatorProbe

#print axioms Aperanton.FloorOfTheFluctuationOperatorProbe.ka1
#print axioms Aperanton.FloorOfTheFluctuationOperatorProbe.ka2
#print axioms Aperanton.FloorOfTheFluctuationOperatorProbe.ka3
#print axioms Aperanton.FloorOfTheFluctuationOperatorProbe.ka4
#print axioms Aperanton.FloorOfTheFluctuationOperatorProbe.ka5
