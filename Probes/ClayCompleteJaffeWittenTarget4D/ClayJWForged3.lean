import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton.ClayMillenniumSpec4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 3: Tries to pass `freePowerLaw_r_neg8_refused_by_jw2` (`¬ ∃ ...`) as a pure `c_free / r^8`
-- power-law witness without asymptotic-freedom logarithmic scaling.
theorem forged_free_r_neg8_satisfies_jw2
    (core : GroundedYangMills4DCore SU3Group su3IsCompactConnectedSimpleLieGroup) :
    ∃ (jw2 : ShortDistanceAsymptoticFreedomClause4D SU3Group su3IsCompactConnectedSimpleLieGroup core)
      (c_free : ℝ),
      ∀ r : ℝ, 0 < r → r ^ 8 * jw2.twoPointRadial r = c_free :=
  freePowerLaw_r_neg8_refused_by_jw2 core
