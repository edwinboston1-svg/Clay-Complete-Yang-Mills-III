import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 12 (Section 69.3, Section 81, & Section 83.1, CP-6): Tries to pass `finiteRankChannelTower_refused_by_jw1`
-- (`¬ ∃ ...`) as a finite-rank (`m = 6`) single-plaquette subspace spanning all `embedPoly` channels.
theorem forged_six_dim_channel_tower_satisfies_jw1
    (core : GroundedYangMills4DCore SU3Group su3IsCompactConnectedSimpleLieGroup) :
    ∃ (jw1 : MultiChannelCurvatureFieldSystem4D SU3Group su3IsCompactConnectedSimpleLieGroup core)
      (B : Fin 6 → (SchwartzMap Spacetime4 ℂ →L[ℂ] jw1.H_full)),
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        jw1.channelState (jw1.embedPoly w) ∈ Submodule.span ℂ (Set.range B) :=
  (finiteRankChannelTower_refused_by_jw1 core 6).1
