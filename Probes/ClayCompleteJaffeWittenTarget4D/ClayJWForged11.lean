import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton.ClayMillenniumSpec4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 11 (Section 76.2 & Section 83.1, CP-10): Tries to pass `discontinuousDegenerateTube_refused_by_cp10`
-- (`¬ ∃ ...`) as a degenerate `U_tube 0 y = 0` (`y ∈ ForwardCone4D`) witness in `ClayCompleteYangMills4D`.
theorem forged_discontinuous_degenerate_tube_clay_complete :
    ∃ Q : ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup,
      ∀ y ∈ ForwardCone4D, Q.U_tube 0 y = 0 :=
  (discontinuousDegenerateTube_refused_by_cp10 su3IsCompactConnectedSimpleLieGroup).2
