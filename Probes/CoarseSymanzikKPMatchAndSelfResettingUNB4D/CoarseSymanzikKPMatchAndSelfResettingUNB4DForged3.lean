/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

set_option autoImplicit false

-- Forged3 (open `reset_step` slack bend in curried `(UNB)` row `CSKP2b.1`, unbent copy
-- `unbent_forged3` in `Probe.lean`): weakens `+ 7 / 720` to `+ 1 / 40` (`1 / 80 + 1 / 40 =
-- 3 / 80 > 1 / 45`) on `SUNGroup 3`. Fails in row application (`mvars = 0`).
namespace Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D.Forged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.UnboundedCold
open Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

theorem forged3_selfResetting_unb_excess_step_slack
    (L : IsCompactConnectedSimpleLieGroup (SUNGroup 3))
    {M₀ b_step : ℕ} {β_floor β_IR Δ : ℝ}
    (hM₀ : 0 < M₀) (hb : 1 ≤ b_step) (hΔ : 0 < Δ) (hgap : β_floor + 2 * Δ ≤ β_IR)
    (hbase : ∀ (γ : ℝ), β_floor ≤ γ → γ ≤ β_IR →
      swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq γ M₀ ≤ 1 / 80)
    (hreset : ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → β_IR ≤ β_f →
      ∃ β_c : ℝ, β_f - 2 * Δ ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq β_f (b_step * N) ≤
          swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq β_c N + 1 / 40) :
    UnboundedCold (swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq) :=
  (unboundedCold_of_selfResettingStep_without_summability (SUNGroup 3) L).1
    (M₀ := M₀) (b_step := b_step) (β_floor := β_floor) (β_IR := β_IR) (Δ := Δ)
    hM₀ hb hΔ hgap hbase hreset

end Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D.Forged3
