/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedSchurClusterAndCutoffComparison4D

/-!
# Forged Control 4 for `Aperanton.IteratedSchurClusterAndCutoffComparison4D`

Weakens `(hsl : faithfulOneLoopSlope F * δ < 4)` to `(hsl_bad : faithfulOneLoopSlope F * δ ≤ 4)` in
`twoLoop_global_union_diverges_of_slope_mul_lt_four` (at the marginal slope `c₁ * δ = 4` where the
sub-leading two-loop `-(51 / 121) * c₁ * δ * log u` factor bends the sequence downward instead of
diverging). Must fail with `LEAN_RC=1` and a single `Application type mismatch` error with zero
`?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.IteratedSchurClusterAndCutoffComparison4D

open Filter
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D

theorem forged4_marginal_slope_le_four_in_twoLoop_divergence
    (G : Type*) [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)]
    {β_cross δ : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
    (hδ_nn : 0 ≤ δ) (hsl_bad : faithfulOneLoopSlope F * δ ≤ 4) :
    Tendsto (fun s : ℕ ↦
      (Fintype.card (Site4D (dyadicTorusSeq N₀ s)) : ℝ) *
        Real.exp (-(faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) s * δ)))
      atTop atTop :=
  twoLoop_global_union_diverges_of_slope_mul_lt_four.1
    (G := G) (d := d) F N₀ (β_cross := β_cross) (δ := δ) hβc hδ_nn hsl_bad

end Aperanton.Probes.IteratedSchurClusterAndCutoffComparison4D
