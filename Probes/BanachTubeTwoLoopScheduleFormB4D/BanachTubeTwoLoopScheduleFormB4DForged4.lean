/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BanachTubeTwoLoopScheduleFormB4D

/-!
# Forgery 4 (`BTTF`): Weakens `0 < c_inst` to `0 ≤ c_inst`.
-/

set_option autoImplicit false

open Filter Topology
open Aperanton.BanachTubeTwoLoopScheduleFormB4D

namespace Aperanton.Probes.BanachTubeTwoLoopScheduleFormB4D

theorem forged4_zero_cinst
    (k₁ : ℕ → ℕ) (β_min φ w : ℕ → ℝ)
    {C₀ C_kp c_inst C_w0 C_6 : ℝ}
    (hc_weak : 0 ≤ c_inst)
    (hk₁_top : Tendsto k₁ atTop atTop) (hβ_top : Tendsto β_min atTop atTop)
    (hφ_nn : ∀ m : ℕ, 0 ≤ φ m)
    (hφ_le : ∀ m : ℕ,
      φ m ≤ C₀ * (1 / 2 : ℝ) ^ (k₁ m) + 2 * C_kp * Real.exp (-(c_inst * β_min m)))
    (hw_le : ∀ m : ℕ, |w m| ≤ C_w0 * (β_min m)⁻¹ + C_6 * (1 / 2 : ℝ) ^ (k₁ m)) :
    Tendsto φ atTop (𝓝 0) ∧ Tendsto (fun m ↦ |w m|) atTop (𝓝 0) :=
  mesoscopic_dyadicL2_polymer_and_aniso_tendsto_zero k₁ β_min φ w
    (C₀ := C₀) (C_kp := C_kp) (c_inst := c_inst) (C_w0 := C_w0) (C_6 := C_6)
    hc_weak hk₁_top hβ_top hφ_nn hφ_le hw_le

end Aperanton.Probes.BanachTubeTwoLoopScheduleFormB4D
