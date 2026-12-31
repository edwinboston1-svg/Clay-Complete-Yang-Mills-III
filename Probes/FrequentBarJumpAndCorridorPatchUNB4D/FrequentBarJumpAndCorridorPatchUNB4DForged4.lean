/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrequentBarJumpAndCorridorPatchUNB4D

/-!
# Forged Control 4 for `Aperanton.FrequentBarJumpAndCorridorPatchUNB4D`

Countermodel: bends `4 * (4 * (r₀ + 1)^8) + 2 * v < θ` in
`exists_mesoscopic_patch_side_for_positive_tb_gap` to `0 < θ`. At `r₀ = 2`, `v = 0`, `σ_bar = 1`,
and `θ = 1 < 4 * (4 * 3^8)`, `1 - (4 * D_r + 2 * v) / θ < 0` so `taperedRoughSetGap4D 2 m_patch
1 1 0 < 0` for every `m_patch : ℕ`.

## What this file does not prove

Negative forged control (`LEAN_RC=1`, `1` error, `0` warnings); must fail to compile.
-/

set_option autoImplicit false

namespace Aperanton.FrequentBarJumpAndCorridorPatchUNB4DForged4

open Aperanton.FrequentBarJumpAndCorridorPatchUNB4D

theorem forged_weak_drift_positive_tb_gap
    {θ : ℝ} (hθ_bad : 0 < θ) :
    ∃ m_patch : ℕ, 2 < m_patch ∧ 0 < taperedRoughSetGap4D 2 m_patch 1 θ 0 :=
  exists_mesoscopic_patch_side_for_positive_tb_gap (Nat.le_refl 2)
    one_pos le_rfl hθ_bad

end Aperanton.FrequentBarJumpAndCorridorPatchUNB4DForged4
