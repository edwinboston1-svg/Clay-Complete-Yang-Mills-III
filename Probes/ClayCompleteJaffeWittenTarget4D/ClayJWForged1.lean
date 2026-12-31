import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton.ClayMillenniumSpec4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 1: Tries to treat narrow 1-scalar `GroundedYangMills4D SU3Group` as already inhabiting
-- the widened 4-clause `ClayCompleteYangMills4D SU3Group`.
noncomputable def forged_narrow_is_clay_complete
    (G0 : GroundedYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup) :
    ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup :=
  G0
