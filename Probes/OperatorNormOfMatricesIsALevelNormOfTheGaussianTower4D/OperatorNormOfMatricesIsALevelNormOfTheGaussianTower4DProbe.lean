/-
  Known answers of the module OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D.
  KA1: an entry of a two-by-three matrix is at most its operator norm.
  KA2: the weighted bound of the unit at the top level with the weight 1/10.
  KA3: the contraction 17/36 at the side 2, the charged family, the triple (0, 0, 0).
-/
import Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D

namespace Aperanton.OperatorLevelNormProbe

/-- KA1. -/
theorem ka1 (A : Matrix (Fin 2) (Fin 3) ℂ) : ‖A 1 2‖ ≤ ‖A‖ := norm_entry_le_opNorm A 1 2

/-- KA2. -/
theorem ka2 (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] :
    jn (opLevelNorm κ) (1 / 10) 0 0 (1 : Matrix (κ 0) (κ 0) (Jet2 ℂ)) ≤ 1 :=
  jn_opNorm_one_le κ (1 / 10) 0

/-- KA3. -/
theorem ka3 :
    ‖((Real.sqrt 8 : ℝ) : ℂ)⁻¹ • (centredP 2 true 0 0 0).map Jet2.c0‖
        * ‖(((Real.sqrt 8 : ℝ) : ℂ)⁻¹ • (centredP 2 true 0 0 0).map Jet2.c0)ᴴ‖
      ≤ 17 / 36 :=
  opNorm_normalised_centredP_mul_adjoint_le 2 true 0 0 0

end Aperanton.OperatorLevelNormProbe

#print axioms Aperanton.OperatorLevelNormProbe.ka1
#print axioms Aperanton.OperatorLevelNormProbe.ka2
#print axioms Aperanton.OperatorLevelNormProbe.ka3
