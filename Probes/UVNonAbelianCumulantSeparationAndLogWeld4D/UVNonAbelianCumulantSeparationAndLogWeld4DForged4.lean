/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

/-!
# Forged Control 4 (`UNCS4`): Weakening `0 < α` to `0 ≤ α` on Logarithmic-Rate `hrot`

Must fail to typecheck (`LEAN_RC=1`, `0` `?m`): weakens `0 < α` to `0 ≤ α` in
`tendsto_one_add_abs_log_twoLoopSpacing_neg_rpow` (at `α = 0`, `(1 + |log a_m|)^0 = 1 ↛ 0`).
-/

set_option autoImplicit false

namespace UVNonAbelianCumulantSeparationAndLogWeld4DForged4

open Filter Topology
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

noncomputable section

theorem forged_log_spacing_nonneg_exponent
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {α : ℝ} (hα_bad : 0 ≤ α) :
    Tendsto
      (fun m : ℕ ↦ (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α))
      atTop (𝓝 0) :=
  tendsto_one_add_abs_log_twoLoopSpacing_neg_rpow hℓ (M₀ := M₀) hα_bad

end

end UVNonAbelianCumulantSeparationAndLogWeld4DForged4
