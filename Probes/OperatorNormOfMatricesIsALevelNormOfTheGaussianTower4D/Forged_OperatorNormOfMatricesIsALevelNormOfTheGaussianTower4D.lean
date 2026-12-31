/-
  A forged claim on the module OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D: the
  centred map at zero amplitude is said to have the operator norm at most the square root of
  8 times 16/36; the staked proof term is opNorm_centredP_c0_le.  The kernel must refuse it
  with one error, a type mismatch.
-/
import Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D

namespace Aperanton.OperatorLevelNormForged

theorem forged (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ) :
    ‖(centredP M c n2 n3 n4).map Jet2.c0‖ ≤ Real.sqrt (8 * (16 / 36)) :=
  opNorm_centredP_c0_le M c n2 n3 n4

end Aperanton.OperatorLevelNormForged
