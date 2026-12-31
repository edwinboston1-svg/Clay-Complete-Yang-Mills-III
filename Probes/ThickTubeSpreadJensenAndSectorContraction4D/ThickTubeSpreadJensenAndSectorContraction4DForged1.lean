/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

/-!
# Control 1 of `ThickTubeSpreadJensenAndSectorContraction4D`

Weakens `4 ≤ K_tubes * w ^ 2` (`θ ≤ π / 2`) to `1 ≤ K_tubes * w ^ 2` (`θ = 2π`, where
`sunCartanDiag n (2π)` is central with `0` deficit, violating the `16((n - 1)/n)` lower bound).
-/

set_option autoImplicit false

namespace Aperanton.ThickTubeSpreadJensenAndSectorContraction4DForged1

open Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

theorem forged1 {n A_perp K_tubes w : ℕ} {β : ℝ} (hn : 1 ≤ n) (hβ : 0 ≤ β)
    (hKw_bad : 1 ≤ K_tubes * w ^ 2) :
    16 * (((n : ℝ) - 1) / (n : ℝ)) * (β * (A_perp : ℝ) / ((K_tubes : ℝ) * (w : ℝ) ^ 2)) ≤
      sunTubeSpreadDeficit n β A_perp K_tubes w :=
  (sunTubeSpreadDeficit_two_sided_bracket.2.1 (n := n) (A_perp := A_perp) (K_tubes := K_tubes)
    (w := w) (β := β) hn hβ hKw_bad).1

end Aperanton.ThickTubeSpreadJensenAndSectorContraction4DForged1
