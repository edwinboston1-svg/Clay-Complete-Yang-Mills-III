/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# Forged control 2: `S2` with the cold boxes of its schedule at `1 / 40`

`S2` asks `swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80` at every
`m`: a hypothesis on the lattice measure. Here the bar is `1 / 40`.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4DForged2

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LatticeGaugeModel4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

noncomputable section

theorem forged_s2_cold_bar_weakened (N : ℕ) (hN : 2 ≤ N)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_top : Tendsto β_lat atTop atTop)
    (hcold_bad : ∀ m : ℕ,
      swapDefect4D (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq
        (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 40) :
    True := by
  have _ := (groundedYangMills4D_of_coldSchedule_minimal_four_walls (SUNGroup N)
    (sunIsCompactConnectedSimpleLieGroup N hN) (ℓ_conf := ℓ_conf) hℓ (M₀ := M₀)
    β_lat hβ_pos hβ_top hcold_bad)
  trivial

end

end Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4DForged2
