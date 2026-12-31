/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiMapSecondMomentTwist4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MultiMapSecondMomentTwist4D

/-! Forged probe 1: weakens `W_diag <= 21` to `W_diag <= 22` in benchmark. -/

example {ρ W_diag : ℝ} (hρ : 0 < ρ) (hWd_bad : W_diag ≤ 22)
    (hquad : 1 ≤ (1 - 1 / (200 : ℝ)) * ρ ^ 2 + (W_diag / (200 : ℝ)) * ρ) :
    (9 / 10 : ℝ) ≤ ρ :=
  multiMap_beats_singleMap_jensen_benchmark (W_diag := W_diag) hρ hWd_bad hquad
