/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

/-!
# Control 2 of `AxisSwapSymmetryGapAndKlineGradedKPDischarge4D`

Weakens `1 ≤ N₀` to `0 ≤ N₀` in `electricToronSeamCov_tZero_refutes_L7_and_integral_recovers_L7`
(`N₀ = 0` creates a non-integrable double pole `(-2 * t + 2)^(-2)` at `t = 1` where RHS is `0`).
-/

set_option autoImplicit false

namespace Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged2

open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

theorem forged2 (N₀ : ℕ) (hN₀_bad : 0 ≤ N₀) :
    (∫ t in (0 : ℝ)..1, electricToronSeamCov 1 3 N₀ 1 1 t) =
      ((1 : ℝ) ^ 2 * ((3 : ℕ) : ℝ)) / (256 * (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 6 * (N₀ : ℝ)) :=
  electricToronSeamCov_tZero_refutes_L7_and_integral_recovers_L7.2.1 1 1 3 N₀ 1 hN₀_bad

end Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged2
