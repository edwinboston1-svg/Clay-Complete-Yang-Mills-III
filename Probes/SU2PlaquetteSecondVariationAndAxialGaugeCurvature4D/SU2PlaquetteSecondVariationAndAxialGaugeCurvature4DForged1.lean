/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

/-!
# Forged control 1: the isometry of `Ad` for a quaternion of norm at most one

`qad3_normSq_eq` asks `qnormSq4 Q = 1`. Here it is given `qnormSq4 Q ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4DForged1

open Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

theorem forged1_isometry_at_norm_le_one (Q : Quat4) (hQ_bad : qnormSq4 Q ≤ 1)
    (v : Fin 3 → ℝ) : qnormSq3 (qad3 Q v) = qnormSq3 v :=
  qad3_normSq_eq Q hQ_bad v

end Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4DForged1
