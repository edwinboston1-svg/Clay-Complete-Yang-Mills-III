/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

/-!
# Forged Control 2 (`|t| ≤ r₀` weakened to the one-sided `t ≤ r₀` in `SCFE1`)

`convexCosExt_eq_one_sub_cos_of_abs_le` says the clamped angle is the angle itself when
`|t| ≤ r₀`. Countermodel for the one-sided hypothesis: `r₀ = 1`, `t = -10`:
`clampedAngle 1 (-10) = max (-1) (min (-10) 1) = -1`, which is not `-10`.
Lean must refuse the application at that one argument.

(Written on 2026-11-27 in the place of the control found here, which weakened
`r₀ ≤ π / 2` to `r₀ ≤ π` in the midpoint inequality: for `r₀` past `π / 2` the modulus
`Real.cos r₀` is negative and the inequality asked is weaker, so it was not shown that the
bent statement is false. That text is kept in
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-27/probes_asfound/`.)
-/

set_option autoImplicit false

namespace Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4DForged2

open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

theorem forged2_angle_bounded_on_one_side {r₀ t : ℝ} (hr₀ : 0 ≤ r₀) (ht_one_sided : t ≤ r₀) :
    clampedAngle r₀ t = t :=
  (convexCosExt_eq_one_sub_cos_of_abs_le (r₀ := r₀) (t := t) hr₀ ht_one_sided).1

end Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4DForged2
