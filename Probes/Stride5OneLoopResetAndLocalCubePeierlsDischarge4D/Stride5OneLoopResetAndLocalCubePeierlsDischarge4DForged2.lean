/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

set_option autoImplicit false

-- Forged2 (open `oneLoop_step` `O(1 / β_f)` suppression bend on `(UNB)` row `SLRP2b.1`, unbent copy
-- `unbent_forged2` in `Probe.lean`): weakens `+ C_stride / β_f` to un-suppressed `+ C_stride` on
-- `SUNGroup 3`. Fails in row application (`mvars = 0`).
namespace Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D.Forged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.UnboundedCold
open Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D
open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

theorem forged2_oneLoop_unb_unsuppressed_step
    (L : IsCompactConnectedSimpleLieGroup (SUNGroup 3))
    {M₀ b_step : ℕ} {β_floor β_reset Δ C_stride : ℝ}
    (hM₀ : 0 < M₀) (hb : 1 ≤ b_step) (hΔ : 0 < Δ) (hCs : 0 ≤ C_stride)
    (hbase : ∀ (γ : ℝ), β_floor ≤ γ →
      γ ≤ max (β_floor + 2 * Δ) (max (max 1 β_reset) ((720 / 7) * C_stride)) →
      swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → max 1 β_reset ≤ β_f →
      ∃ β_c : ℝ, β_f - 2 * Δ ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq β_f (b_step * N) ≤
          swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq β_c N + C_stride) :
    UnboundedCold (swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq) :=
  (selfResettingSystem_and_unboundedCold_of_oneLoopStep.1
    (SUNGroup 3) L (M₀ := M₀) (b_step := b_step) (β_floor := β_floor) (β_reset := β_reset)
    (Δ := Δ) (C_stride := C_stride) hM₀ hb hΔ hCs hbase hstep).2

end Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D.Forged2
