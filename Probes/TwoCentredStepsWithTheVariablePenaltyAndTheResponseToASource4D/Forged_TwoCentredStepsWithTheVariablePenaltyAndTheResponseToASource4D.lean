/-
  A forged claim on the module TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D:
  the product of the norms of the two maps of the tower at zero amplitude is said to be at
  most 16/36; the staked proof term is opNorm_normQ_c0_mul_normQd_c0_le.  The kernel must
  refuse it with one error, a type mismatch.
-/
import Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
namespace Aperanton.TwoCentredStepsForged

open Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D

theorem forged (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ) :
    ‖(normQ M c n2 n3 n4).map Jet2.c0‖ * ‖(normQd M c n2 n3 n4).map Jet2.c0‖ ≤ 16 / 36 :=
  opNorm_normQ_c0_mul_normQd_c0_le M c n2 n3 n4

end Aperanton.TwoCentredStepsForged
