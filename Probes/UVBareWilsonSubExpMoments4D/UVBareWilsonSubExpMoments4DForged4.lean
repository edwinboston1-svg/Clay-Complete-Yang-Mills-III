/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVBareWilsonSubExpMoments4D

set_option autoImplicit false

namespace Aperanton.UVBareWilsonSubExpMoments4DForged4

open Filter Topology
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVBareWilsonSubExpMoments4D

/-- Forged4: weakens `0 < c₁` to `0 ≤ c₁` (`hc1_bad`) in
    `su2_large_beta_subexp_decay_vs_unrescaled_16m_foils`. Must fail with `LEAN_RC=1` and
    `0` `?m`. -/
theorem forged_bareWilson_16m_zero_slope
    {c₁ : ℝ} (hc1_bad : 0 ≤ c₁) :
    Tendsto (fun m : ℕ ↦ canonicalCubeScale 1 (twoLoopSpacing 1 2) m *
      ((1 + Real.log (max 1 (1 + c₁ * (m : ℝ)))) / max 1 (1 + c₁ * (m : ℝ))))
      atTop atTop := by
  have hf := su2_large_beta_subexp_decay_vs_unrescaled_16m_foils.2
    (c_R := 1) (ℓ_conf := 1) (c₁ := c₁) (β₀ := 1) (M₁ := 2)
  have hf1 := fun h ↦ hf one_pos one_pos (by decide : 0 < 2) h zero_le_one
  exact hf1 hc1_bad

end Aperanton.UVBareWilsonSubExpMoments4DForged4
