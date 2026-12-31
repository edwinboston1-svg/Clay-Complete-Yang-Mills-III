/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

/-!
# Forged control 4: gauge invariance for gauge elements of norm at most one

`plaqDeficitCurve_gauge_invariant` asks `qnormSq4 (g k) = 1` at every vertex. Here it is given
`qnormSq4 (g k) ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4DForged4

open Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

theorem forged4_gauge_invariance_at_norm_le_one
    (U g : Fin 4 → Quat4) (hU : ∀ l : Fin 4, qnormSq4 (U l) = 1)
    (hg_bad : ∀ k : Fin 4, qnormSq4 (g k) ≤ 1)
    (ξ : Fin 4 → Fin 3 → ℝ) (t : ℝ) :
    plaqDeficitCurve (plaqGaugeTransformU g U) (plaqGaugeTransformXi g ξ) t =
      plaqDeficitCurve U ξ t :=
  plaqDeficitCurve_gauge_invariant U g hU hg_bad ξ t

end Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4DForged4
