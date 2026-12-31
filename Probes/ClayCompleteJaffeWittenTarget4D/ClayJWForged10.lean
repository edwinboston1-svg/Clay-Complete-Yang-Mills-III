import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 10 (Section 70.4c & Section 83.1, CP-1): Tries to pass `ClayYangMillsStatement4D` (`∃ L`)
-- directly where `ClayYangMillsUniformCarrierStatement4D` (`∀ L`) is demanded.
theorem forged_exists_carrier_is_uniform_carrier
    (h : ClayYangMillsStatement4D) :
    ClayYangMillsUniformCarrierStatement4D :=
  h
