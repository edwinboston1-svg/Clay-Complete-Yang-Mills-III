/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D

/-!
# Forged Probe 2 (`CTEW1` — Zero Coupling Refusal)

Weakens `(hβ : 0 < β)` to `(hβ_bad : 0 ≤ β)` in `u1ZeroMode_os_defect_exact_4D`.
Must fail (`LEAN_RC=1`, 1 error, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4DForged2

open Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D

theorem forged2_zero_beta_rejected
    {T L : ℕ} (hT : 1 ≤ T) (hL : 1 ≤ L) {β : ℝ} (hβ_bad : 0 ≤ β) :
    0 < u1ZeroModePartition1D T L β ∧
    0 < u1ZeroModePartition1D (2 * T) L β ∧
    u1ZeroModePartition1D T L β =
      Real.sqrt ((L : ℝ) / (T : ℝ)) / (Real.sqrt (2 * Real.pi * β)) ^ (T - 1) ∧
    Real.log (((u1ZeroModePartition1D T L β) ^ 3) ^ 2 /
      (u1ZeroModePartition1D (2 * T) L β) ^ 3) =
      (3 / 2 : ℝ) * Real.log (4 * Real.pi * β * (L : ℝ) / (T : ℝ)) :=
  u1ZeroMode_os_defect_exact_4D (T := T) (L := L) hT hL (β := β) hβ_bad

end Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4DForged2
