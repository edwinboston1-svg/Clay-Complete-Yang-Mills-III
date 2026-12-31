/-
  Known answers of root 1513, TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D.
  KA1: the formal logarithm of the jet one is zero.
  KA2: the block-diagonal matrix of two identity blocks has a form of positive real part.
  KA3: the second-order coefficient of the block-diagonal matrix of two copies of the ghost
       operator at side 4, triple `(0, 0, 0)`, is the sum of the two coefficients.
  KA4: the telescope on the direct sum, at side 4, for the family of one triple `(0, 0, 0)` of
       the charged vector operator with the zero map to one coarse mode, is an instance of the
       statement.
-/
import Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D

namespace Aperanton.DirectSumTelescopeProbe

/-- KA1. -/
theorem ka1 : jetLog2 (1 : Jet2 ℂ) = 0 := jetLog2_one

theorem posRe_one : PosRe (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro w hw
  unfold reForm
  rw [Matrix.one_mulVec, re_star_dotProduct_self]
  exact nsq_pos hw

/-- KA2. -/
theorem ka2 :
    PosRe (Matrix.blockDiagonal fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  posRe_blockDiagonal _ fun _ ↦ posRe_one

/-- KA3. -/
theorem ka3 :
    logDetJet2 (Matrix.blockDiagonal fun _ : Fin 2 ↦ ghOp (complexPhases 4) 4 0 0 0)
      = ∑ _k : Fin 2, logDetJet2 (ghOp (complexPhases 4) 4 0 0 0) :=
  logDetJet2_blockDiagonal _ fun _ ↦ ghOp_det_c0_ne_zero 4 (by norm_num) 0 0 0

/-- KA4. -/
theorem ka4 : True := by
  have hPd : (0 : Matrix (Idx 4 × Fin 1) (Fin 1) (Jet2 ℂ)).map Jet2.c0
      = ((0 : Matrix (Fin 1) (Idx 4 × Fin 1) (Jet2 ℂ)).map Jet2.c0)ᴴ := by
    have h1 : (0 : Matrix (Idx 4 × Fin 1) (Fin 1) (Jet2 ℂ)).map Jet2.c0 = 0 := by
      ext i j
      rfl
    have h2 : (0 : Matrix (Fin 1) (Idx 4 × Fin 1) (Jet2 ℂ)).map Jet2.c0 = 0 := by
      ext i j
      rfl
    rw [h1, h2, Matrix.conjTranspose_zero]
  have _h := sum_logDetJet2_vecOp_eq_telescope 4 (by norm_num) true true
    (fun _ : Fin 1 ↦ ((0 : ℕ), (0 : ℕ), (0 : ℕ)))
    (0 : Matrix (Fin 1) (Idx 4 × Fin 1) (Jet2 ℂ)) 0 one_pos hPd
  trivial

end Aperanton.DirectSumTelescopeProbe

#print axioms Aperanton.DirectSumTelescopeProbe.ka1
#print axioms Aperanton.DirectSumTelescopeProbe.ka2
#print axioms Aperanton.DirectSumTelescopeProbe.ka3
#print axioms Aperanton.DirectSumTelescopeProbe.ka4
