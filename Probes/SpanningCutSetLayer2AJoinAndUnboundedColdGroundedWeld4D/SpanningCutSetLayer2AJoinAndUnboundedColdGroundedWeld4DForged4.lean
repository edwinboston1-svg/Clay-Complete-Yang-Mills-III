/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# Forged control 4: `J2` with the cover's cold boxes at `1 / 40`

`J2` keeps the hypothesis `hcold_sc` of the master weld: a swap defect at most `1 / 80` at every
step of the faithful two-loop schedule on the cover. Here the bar is `1 / 40`: a hypothesis on
the lattice measure, bent.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4DForged4

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LatticeGaugeModel4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

noncomputable section

theorem forged_j2_cover_cold_bar_weakened
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier (SUNGroup 2) d_sc)
    (L_sc L : IsCompactConnectedSimpleLieGroup (SUNGroup 2))
    (π_G : SUNGroup 2 →* SUNGroup 2)
    (hπG_ker_fin : (π_G.ker : Set (SUNGroup 2)).Finite)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_bad : ∀ m : ℕ,
      swapDefect4D (SUNGroup 2) F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 40) :
    True := by
  have _ := (spanningCutSet_fourLayer_clayComplete4D L_sc F_sc L π_G hπG_ker_fin
    (ℓ_conf := ℓ_conf) hℓ (M₀ := M₀) (β_sc₀ := β_sc₀) hβ_sc₀
    (δβ_sc := δβ_sc) hδ_sc_lo hδ_sc_zero hcold_bad)
  trivial

end

end Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4DForged4
