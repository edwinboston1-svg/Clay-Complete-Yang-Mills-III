/-
  PerfectDecimationForged3.lean -- the third forgery of the stake (EXOTHEN II, section 31):
  `turan_upper` asked with `4 + κ ^ 2` under the root in the place of `4 + 2 / 3 * κ ^ 2`.  With
  `turan_lower` it would make the two Turán inequalities an equality at every `κ`.
  Predicted: NOT COMPILED, a type mismatch at the term `turan_upper hκ`.
-/
import Aperanton.PerfectDecimation

set_option autoImplicit false

open Aperanton.Su2OneLinkSharpRow4D

example {κ : ℝ} (hκ : 0 ≤ κ) :
    (2 + Real.sqrt (4 + κ ^ 2)) * hbJ 4 κ ≤ 3 * hbJ 2 κ :=
  turan_upper hκ
