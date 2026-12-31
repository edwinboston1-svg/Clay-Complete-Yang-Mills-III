/- Forged2: the abstract bound is handed `-1 ≤ boxDefect g i s` where `0 ≤ boxDefect g i s` is
   asked. Expected: one type mismatch at `hpos_bad`. -/
import Aperanton.CubicColdBoxCriterion4D

set_option linter.style.header false
set_option autoImplicit false

open SwapDefectSpine (Box boxDefect box4)
open Aperanton.CubicColdBoxCriterion4D

example (g : Box 4 → ℝ) (hpos_bad : ∀ (i : Fin 4) (s : Box 4), -1 ≤ boxDefect g i s) :
    boxDefect g 3 (box4 1 1 1 0) ≤ 16 * g (box4 0 0 0 0) - g (box4 1 1 1 1) :=
  boxDefect_le_cubic g hpos_bad
