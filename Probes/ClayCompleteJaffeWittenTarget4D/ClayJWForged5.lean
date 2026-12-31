import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton.ClayMillenniumSpec4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 5: Tries to pass `zeroOPECorrelator_refused_by_jw4` (`¬ ∃ ...`) as a ShortDistanceWilsonOPEClause4D
-- witness when `schwinger_mixed 2 ![scalar0pp, scalar0pp] = 0`.
theorem forged_zero_correlator_satisfies_jw4
    (base : GroundedYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup)
    (jw1 : MultiChannelCurvatureFieldSystem4D SU3Group su3IsCompactConnectedSimpleLieGroup
      base.toGroundedYangMills4DCore)
    (jw2 : ShortDistanceAsymptoticFreedomClause4D SU3Group su3IsCompactConnectedSimpleLieGroup
      base.toGroundedYangMills4DCore) :
    ∃ _ : ShortDistanceWilsonOPEClause4D SU3Group su3IsCompactConnectedSimpleLieGroup base jw1 jw2,
      jw1.schwinger_mixed 2 ![jw1.embedTag .scalar0pp, jw1.embedTag .scalar0pp] = 0 :=
  zeroOPECorrelator_refused_by_jw4 base jw1 jw2
