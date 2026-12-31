/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

/-!
# Forged control 2: the lower bound of `SPQV3` with the small-field bound reversed

`onePlaq_axialTree_secondDeriv_lower` asks `1 - (plaqBaseHolonomy U).a0 ≤ ε_sf`. Here it is
given the reversed inequality.
-/

set_option autoImplicit false

namespace Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4DForged2

open Finset
open Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

theorem forged2_lower_bound_with_reversed_small_field
    (U : Fin 4 → Quat4) (hU : ∀ l : Fin 4, qnormSq4 (U l) = 1)
    (ξ : Fin 4 → Fin 3 → ℝ) (ε_sf : ℝ) (hε0 : 0 ≤ ε_sf) (hε1 : ε_sf ≤ 1)
    (hplaq_bad : ε_sf ≤ 1 - (plaqBaseHolonomy U).a0)
    (hax0 : qchord4 (U 0) ≤ 3 * Real.sqrt (2 * ε_sf))
    (hax3 : qchord4 (U 3) ≤ 3 * Real.sqrt (2 * ε_sf)) :
    (1 - ε_sf) * qnormSq3 (plaqFlatCurl ξ) -
        44 * Real.sqrt (2 * ε_sf) * ∑ l : Fin 4, qnormSq3 (ξ l) ≤
      (plaqBaseHolonomy U).a0 * qnormSq3 (plaqCovCurl U ξ) +
        2 * qdot3 (qvec3 (plaqBaseHolonomy U)) (plaqCrossSum (plaqTransportedZ U ξ)) :=
  onePlaq_axialTree_secondDeriv_lower U hU ξ ε_sf hε0 hε1 hplaq_bad hax0 hax3

end Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4DForged2
