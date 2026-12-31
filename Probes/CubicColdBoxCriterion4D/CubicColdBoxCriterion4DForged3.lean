/- Forged3: the abstract bound is claimed with the far box `box4 2 2 2 2` in the place of the
   doubled cube `box4 1 1 1 1`. Expected: one type mismatch at the term. -/
import Aperanton.CubicColdBoxCriterion4D

set_option linter.style.header false
set_option autoImplicit false

open SwapDefectSpine (Box boxDefect box4)
open Aperanton.CubicColdBoxCriterion4D

example (g : Box 4 → ℝ) (hpos : ∀ (i : Fin 4) (s : Box 4), 0 ≤ boxDefect g i s) :
    boxDefect g 3 (box4 1 1 1 0) ≤ 16 * g (box4 0 0 0 0) - g (box4 2 2 2 2) :=
  boxDefect_le_cubic g hpos
