/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-!
# Forged Control 2 of `TwoLoopScheduleColdnessAndSlopeBridge4D`

Drops the `68` doubling factor in `hcold_sc_of_twoBar_logSlope`, replacing `68 * a' ^ 2 ≤ a` with
`a' ^ 2 ≤ a`.
Real countermodel: at `a = 1 / 100` and `a' = 1 / 80`, `a'^2 = 1 / 6400 ≤ 1 / 100 = a` holds,
whereas `68 * a'^2 = 17 / 1600 > 1 / 100 = a`, so a profile saturating `A(2N) = 68 A(N)^2` at `a'`
violates `A(β_sc 1, 2 M₀) ≤ a`.
Expected: `LEAN_RC=1`, single application type mismatch at `h68_bad`.
-/

set_option autoImplicit false

namespace Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4DForged2

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Klitys Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

theorem forged2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    {a a' : ℝ} (ha : 0 < a) (haa' : a ≤ a') (ha'80 : a' ≤ 1 / 80) (h68_bad : a' ^ 2 ≤ a)
    (hbar₀ : swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ a)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (c : ℕ → ℝ) (hc : ∀ m : ℕ, 0 < c m)
    (hbudget : ∀ m : ℕ,
      c m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤
        Real.log (Real.log (1 / a) / Real.log (1 / a')))
    (hslope : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      0 < swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) →
      swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ a' →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤
        c m * swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) *
          Real.log (1 / swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m))) :
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ a) ∧
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) :=
  hcold_sc_of_twoBar_logSlope F_sc hM₀ hβ_sc₀ hδ_sc_lo ha haa' ha'80 h68_bad hbar₀ hstep_nn c hc
    hbudget hslope

end Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4DForged2
