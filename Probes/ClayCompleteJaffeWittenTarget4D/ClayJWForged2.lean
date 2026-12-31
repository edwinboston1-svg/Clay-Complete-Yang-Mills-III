import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton.ClayMillenniumSpec4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 2: Tries to pass `zeroWightmanMixed_refused_by_jw1` (`¬ ∃ ...`) as an inhabitant
-- filling `wightman_mixed 2 ![pseudoscalar0mp, pseudoscalar0mp]` with `0`.
theorem forged_zero_wightman_mixed_satisfies_jw1
    (core : GroundedYangMills4DCore SU3Group su3IsCompactConnectedSimpleLieGroup) :
    ∃ jw1 : MultiChannelCurvatureFieldSystem4D SU3Group su3IsCompactConnectedSimpleLieGroup core,
      jw1.wightman_mixed 2 ![jw1.embedTag .pseudoscalar0mp, jw1.embedTag .pseudoscalar0mp] = 0 :=
  zeroWightmanMixed_refused_by_jw1 core
