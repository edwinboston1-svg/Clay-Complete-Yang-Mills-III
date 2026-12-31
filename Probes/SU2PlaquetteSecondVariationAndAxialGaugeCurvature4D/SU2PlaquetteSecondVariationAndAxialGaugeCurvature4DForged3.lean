/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

/-!
# Forged control 3: the thresholds of `SPQV3` below the coupling they ask

`spqv_rational_sqrt_thresholds` asks `14000000000 ≤ β_std`. Here it is given the reversed
inequality.
-/

set_option autoImplicit false

namespace Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4DForged3

open Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

theorem forged3_tail_below_threshold (β_std : ℝ) (hβ_bad : β_std ≤ 14000000000) :
    96 * (16 * Real.exp (-(3 / 4) * β_std * ((1 : ℝ) / 800000000))) <
      1 / (80 * Real.exp 1) :=
  (spqv_rational_sqrt_thresholds β_std hβ_bad).2.2.2

end Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4DForged3
