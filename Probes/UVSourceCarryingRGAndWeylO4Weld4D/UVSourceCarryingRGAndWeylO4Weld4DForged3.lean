/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

set_option autoImplicit false

namespace Aperanton.UVSourceCarryingRGAndWeylO4Weld4DForged3

open scoped BigOperators
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

/-- Forged3: weakens `0 < α` to `0 ≤ α` (`hα_bad`) in `weyl_anomalous_dim_contraction_le_rpow`.
    Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_weyl_zero_anomalous_dim {α : ℝ} (hα_bad : 0 ≤ α)
    (hα_le : α ≤ (((0 + 1 : ℕ) : ℝ))) (m : ℕ) :
    (∏ s ∈ Finset.Ico 0 m, weylStepFactor α 1 s) ≤
      Real.rpow (((0 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) α := by
  have hf := @weyl_anomalous_dim_contraction_le_rpow α
  exact (hf hα_bad (s_shift := 1) (s₀ := 0) (m := m) le_rfl hα_le (Nat.zero_le m)).2

end Aperanton.UVSourceCarryingRGAndWeylO4Weld4DForged3
