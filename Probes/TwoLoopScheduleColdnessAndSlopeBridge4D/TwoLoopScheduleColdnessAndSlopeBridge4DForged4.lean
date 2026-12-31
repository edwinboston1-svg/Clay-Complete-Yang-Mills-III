/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-!
# Forged Control 4 of `TwoLoopScheduleColdnessAndSlopeBridge4D`

Weakens `DownwardColdFromLastCold` in `hcold_sc_of_lastColdOf_gain_and_downwardCold` from
`swapDefect4D ≤ 1 / 80` to `swapDefect4D ≤ 1 / 40` on `[0, lastColdOf]`.
Real countermodel: `f(β) = (1 / 40) * sin^2(π β)` on `[0, 1]` has `f(0) = f(1) = 0 ≤ 1 / 80` (so
`sSup {β ∈ [0, 1] | f(β) ≤ 1 / 80} = 1` and `f(β) ≤ 1 / 40` everywhere below `1`), yet at
`β = 1 / 2 < 1` we have `f(1 / 2) = 1 / 40 > 1 / 80`.
Expected: `LEAN_RC=1`, single application type mismatch at `hdown_bad`.
-/

set_option autoImplicit false

namespace Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

theorem forged4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (M₀ : ℕ)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (h0 : faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0 ≤ lastColdOf G L M₀)
    (hgain : ∀ m : ℕ,
      lastColdOf G L (dyadicConfBase M₀ m) + faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤
        lastColdOf G L (dyadicConfBase M₀ (m + 1)))
    (hdown_bad : ∀ (m : ℕ) (β : ℝ), 0 ≤ β → β ≤ lastColdOf G L (dyadicConfBase M₀ m) →
      swapDefect4D G L.carrier.wilsonPlaq β (dyadicConfBase M₀ m) ≤ 1 / 40) :
    ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
  hcold_sc_of_lastColdOf_gain_and_downwardCold L F_sc hplaq M₀ hβ_sc₀ hδ_sc_lo h0 hgain hdown_bad

end Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4DForged4
