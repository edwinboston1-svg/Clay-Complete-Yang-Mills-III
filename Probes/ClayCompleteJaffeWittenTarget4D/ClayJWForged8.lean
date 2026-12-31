import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Aperanton.ClayMillenniumSpec4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 8 (Section 66.4 & Section 81): Tries to pass `deadPolyTower_refused_by_jw1` (`¬ ∃ ...`) as an
-- inhabitant of `MultiChannelCurvatureFieldSystem4D` whose proper `embedPoly [(0, 0, 1)]` channel vanishes.
theorem forged_dead_poly_tower_satisfies_jw1
    (core : GroundedYangMills4DCore SU3Group su3IsCompactConnectedSimpleLieGroup) :
    ∃ jw1 : MultiChannelCurvatureFieldSystem4D SU3Group su3IsCompactConnectedSimpleLieGroup core,
      jw1.wightman_mixed 2
        ![jw1.embedPoly [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))],
          jw1.embedPoly [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))]] = 0 :=
  (deadPolyTower_refused_by_jw1 core
    [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))] ⟨List.cons_ne_nil _ _, by simp⟩).2
