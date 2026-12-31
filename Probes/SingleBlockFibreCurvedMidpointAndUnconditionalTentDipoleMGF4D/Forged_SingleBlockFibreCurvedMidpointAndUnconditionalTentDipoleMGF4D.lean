import Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D

/-! A control that MUST FAIL, and on its claim: at sharpness `a = 0` the coercivity constant of
the block fibre is `0`, so the statement below (`= 1`) is false and its proof term has the type
`sharpNonTreeCoercivityConst 0 = 0`. The scratch control of the session f0b73852 failed on an
unknown identifier instead. Expected: `LEAN_RC=1` with a type mismatch. -/

set_option autoImplicit false

open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D

theorem forged_zero_a_coercivity_one :
    sharpNonTreeCoercivityConst 0 = 1 :=
  (kappaBlockFibre_pos_and_zero_a_foil
    Aperanton.ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup).2.1
