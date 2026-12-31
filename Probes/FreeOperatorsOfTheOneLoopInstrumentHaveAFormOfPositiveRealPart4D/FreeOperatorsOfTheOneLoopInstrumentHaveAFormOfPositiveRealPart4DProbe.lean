/-
  Known answers of root 1510,
  FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D.
  KA1: with `U = 1`, `n = 1` and every `λ_j = 1`, `posRe_of_eigenbasis` gives the form of the
       identity matrix positive.
  KA2: the propagator's denominator is positive at side 4 at the momentum index 0 with the
       three other phases one.
  KA3: at side 4, at the momentum triple `(0, 0, 0)`, the determinant at zero amplitude of the
       charged vector operator with its magnetic-moment terms is not zero, by the form of
       positive real part: the statement root 1247 holds as `vecOp_det_c0_ne_zero`, on a
       second road.
  KA4: the same for the ghost operator.
  KA5: the telescope of one block step on the charged vector operator at side 4 with the zero
       map to one coarse mode.
-/
import Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D

namespace Aperanton.FreeOperatorsProbe

/-- KA1. -/
theorem ka1 : PosRe (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  posRe_of_eigenbasis 1 1 one_pos (fun _ ↦ 1) (fun _ ↦ one_pos)
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul, Complex.ofReal_one, one_smul])
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul, Complex.ofReal_one,
      one_smul, Matrix.diagonal_one])

/-- KA2. -/
theorem ka2 : 0 < lamReal 4 1 1 1 0 := lamReal_pos 4 (by norm_num) 1 1 1 0

/-- KA3. -/
theorem ka3 : det ((vecOp (complexPhases 4) 4 true true 0 0 0).map Jet2.c0) ≠ 0 :=
  det_ne_zero_of_posRe (posRe_vecOp_c0 4 (by norm_num) true true 0 0 0)

/-- KA4. -/
theorem ka4 : det ((ghOp (complexPhases 4) 4 0 0 0).map Jet2.c0) ≠ 0 :=
  det_ne_zero_of_posRe (posRe_ghOp_c0 4 (by norm_num) 0 0 0)

/-- KA5. -/
theorem ka5 :
    logDetJet2 (vecOp (complexPhases 4) 4 true true 0 0 0)
      = logDetJet2 (vecOp (complexPhases 4) 4 true true 0 0 0
          + constHom (((1 : ℝ)) : ℂ)
            • ((0 : Matrix (Idx 4) (Fin 1) (Jet2 ℂ)) * (0 : Matrix (Fin 1) (Idx 4) (Jet2 ℂ))))
        + logDetJet2 (constHom (((1 : ℝ)) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) (Jet2 ℂ))
            - constHom ((((1 : ℝ)) : ℂ) ^ 2)
              • ((0 : Matrix (Fin 1) (Idx 4) (Jet2 ℂ))
                * (vecOp (complexPhases 4) 4 true true 0 0 0
                  + constHom (((1 : ℝ)) : ℂ)
                    • ((0 : Matrix (Idx 4) (Fin 1) (Jet2 ℂ))
                      * (0 : Matrix (Fin 1) (Idx 4) (Jet2 ℂ))))⁻¹
                * (0 : Matrix (Idx 4) (Fin 1) (Jet2 ℂ)))) :=
  logDetJet2_vecOp_telescope 4 (by norm_num) true true 0 0 0
    (0 : Matrix (Fin 1) (Idx 4) (Jet2 ℂ)) (0 : Matrix (Idx 4) (Fin 1) (Jet2 ℂ)) one_pos
    (by
      have h1 : (0 : Matrix (Idx 4) (Fin 1) (Jet2 ℂ)).map Jet2.c0 = 0 := by
        ext i j
        rfl
      have h2 : (0 : Matrix (Fin 1) (Idx 4) (Jet2 ℂ)).map Jet2.c0 = 0 := by
        ext i j
        rfl
      rw [h1, h2, Matrix.conjTranspose_zero])

end Aperanton.FreeOperatorsProbe

#print axioms Aperanton.FreeOperatorsProbe.ka1
#print axioms Aperanton.FreeOperatorsProbe.ka2
#print axioms Aperanton.FreeOperatorsProbe.ka3
#print axioms Aperanton.FreeOperatorsProbe.ka4
#print axioms Aperanton.FreeOperatorsProbe.ka5
