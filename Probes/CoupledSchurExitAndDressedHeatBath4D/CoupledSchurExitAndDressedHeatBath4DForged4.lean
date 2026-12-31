/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-! # Negative Control `Forged4` for `Aperanton.CoupledSchurExitAndDressedHeatBath4D` -/

set_option autoImplicit false

namespace Aperanton.CoupledSchurExitAndDressedHeatBath4DForged4

open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D

/-- `Forged4`: Claims `-1 ≤ ((W.1.1).trace).re` directly from
    `su3_trace_re_ge_neg_three_halves W` (`ω • 1 ∈ SU(3)` has `Re tr = -3 / 2`). -/
theorem forged_su3_trace_re_neg_one (W : SU3Group) :
    (-1 : ℝ) ≤ ((W.1.1 : Matrix (Fin 3) (Fin 3) ℂ).trace).re :=
  su3_trace_re_ge_neg_three_halves W

end Aperanton.CoupledSchurExitAndDressedHeatBath4DForged4
