/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-!
# Forged Control 3 of `TwoLoopScheduleColdnessAndSlopeBridge4D`

Drops the universal Caswell-Jones `51 / 121` two-loop log-log term from `hasymp` in
`faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold`.
Real countermodel: the pure one-loop schedule `β_lat(m) = c₁ * log (1 / (Λ * a_m))` satisfies the
one-loop difference `β_lat(m) / c_R - (11 / (24 π^2)) * log (1 / (Λ * a_m)) = 0 → 0`, yet its
remainder against `faithfulTwoLoopBetaSchedule` diverges as `-c₁ * (51 / 121) * log m → -∞`,
violating both `Tendsto δβ_sc atTop (𝓝 0)` and `-c₁ ≤ δβ_sc m`.
Expected: `LEAN_RC=1`, single application type mismatch at `hasymp_bad`.
-/

set_option autoImplicit false

namespace Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4DForged3

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

theorem forged3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {Λ : ℝ} (hΛ : 0 < Λ) (β_lat : ℕ → ℝ)
    (hasymp_bad : Tendsto
      (fun m : ℕ ↦
        β_lat m / F.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)))
      atTop (𝓝 0))
    (hcold_ev : ∀ᶠ m in atTop,
      swapDefect4D G F.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80) :
    ∃ (m₀ : ℕ) (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ),
      2 * faithfulOneLoopSlope F ≤ β_sc₀ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ_sc m) ∧
      Tendsto δβ_sc atTop (𝓝 0) ∧
      faithfulTransmutedLambdaYM F ℓ_conf (dyadicConfBase M₀ m₀) β_sc₀ = Λ ∧
      (∀ m : ℕ,
        faithfulTwoLoopBetaSchedule F β_sc₀ δβ_sc m = β_lat (m + m₀)) ∧
      (∀ m : ℕ,
        swapDefect4D G F.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F β_sc₀ δβ_sc m)
          (dyadicConfBase (dyadicConfBase M₀ m₀) m) ≤ 1 / 80) :=
  faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold F hℓ hM₀ hΛ β_lat hasymp_bad hcold_ev

end Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4DForged3
