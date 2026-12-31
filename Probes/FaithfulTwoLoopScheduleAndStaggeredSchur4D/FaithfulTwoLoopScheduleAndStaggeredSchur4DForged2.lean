/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

-- Forged2: hands `c_1 <= beta_cross` where `2 * c_1 <= beta_cross` is required in FTS3b.
example (m : ℕ) (β_cross : ℝ)
    (hβc_bad : faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_cross) :
    let F := sunFaithfulGaugeCarrier 2 le_rfl
    let c₁ := faithfulOneLoopSlope F
    ∑ j ∈ Finset.range m,
      |faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) (j + 1) -
          faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) j - c₁ * Real.log 2 -
          ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) /
            faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) (j + 1)| ≤
        4 * c₁ / Real.sqrt (β_cross / c₁) :=
  (faithfulTwoLoop_step_drift_telescope (sunFaithfulGaugeCarrier 2 le_rfl) hβc_bad m).2.1
