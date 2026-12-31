import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton.ClayMillenniumSpec4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 4: Tries to pass `gaussianWick_and_zeroIdentityOPE_refused` (`¬ ∃ ...`) as a Gaussian
-- Wick (`ursellCumulant4 = 0`) inhabitant of `ClayCompleteYangMills4D`.
theorem forged_gaussian_wick_clay_complete :
    ∃ Q : ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup,
      ∀ T : SeparatedTestQuadruple4D, ursellCumulant4 Q.schwinger T = 0 :=
  (gaussianWick_and_zeroIdentityOPE_refused su3IsCompactConnectedSimpleLieGroup).1
