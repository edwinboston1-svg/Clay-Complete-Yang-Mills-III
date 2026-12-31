import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 13 (Section 103, CP-9): Tries to pass `u2_refused_by_cp9_faithful` (`≠`) where an
-- equality `C.rep.ρ = fun u ↦ u.1` witnessing U(2)'s defining rep in `FaithfulGaugeCarrier` is demanded.
theorem forged_u2_defining_inhabits_cp9_faithful
    (C : FaithfulGaugeCarrier (Matrix.unitaryGroup (Fin 2) ℂ) 2) :
    C.rep.ρ = fun u ↦ u.1 :=
  u2_refused_by_cp9_faithful C
