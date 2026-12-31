/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D

/-!
# Forged control 3: `IC3` with the cold boxes at `1 / 40`

`IC3` asks a swap defect at most `1 / 80` at every step of the faithful two-loop schedule: a
hypothesis on the lattice measure. Here the bar is `1 / 40`.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.UVOctaveScales4D Aperanton.QuotientContinuumUniversality4D
open Aperanton.LatticeGaugeModel4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D

noncomputable section

theorem forged_ic3_cold_bar_weakened (N : ℕ) (hN : 2 ≤ N)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier N hN) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier N hN) ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_bad : ∀ m : ℕ,
      swapDefect4D (SUNGroup N) (sunFaithfulGaugeCarrier N hN).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier N hN) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 40) :
    True := by
  have _ := (spanningCutSet_clayComplete4D_of_simplyConnected
    (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN) rfl rfl
    (ℓ_conf := ℓ_conf) hℓ (M₀ := M₀) (β_sc₀ := β_sc₀) hβ_sc₀
    (δβ_sc := δβ_sc) hδ_sc_lo hδ_sc_zero hcold_bad)
  trivial

end

end Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4DForged3
