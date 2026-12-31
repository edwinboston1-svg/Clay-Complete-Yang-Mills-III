/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-!
# Forged Control 1 of `TwoLoopScheduleColdnessAndSlopeBridge4D`

Bends the `swapDefect4D` sublevel bar in `hcold_sc_of_sublevel_slope` from `1 / 75` to `1 / 80`.
Real countermodel: starting at `f(b₀) = 1 / 80`, a smooth profile with `f'(b₀) = K` and
`f'(b) = 10 K` as soon as `f(b) > 1 / 80` satisfies `f'(b) ≤ K` everywhere on `{f ≤ 1 / 80} = {b₀}`
yet exits `1 / 75` before `b₀ + 1 / (1200 K)`.
Expected: `LEAN_RC=1`, single application type mismatch at `hslope`.
-/

set_option autoImplicit false

namespace Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4DForged1

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Klitys Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

theorem forged1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hcold₀ : swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ 1 / 80)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (K : ℕ → ℝ) (hK : ∀ m : ℕ, 0 < K m)
    (hbudget : ∀ m : ℕ, 1200 * K m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤ 1)
    (hslope : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ 1 / 80 →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ K m) :
    ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
  hcold_sc_of_sublevel_slope F_sc hM₀ hβ_sc₀ hδ_sc_lo hcold₀ hstep_nn K hK hbudget hslope

end Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4DForged1
