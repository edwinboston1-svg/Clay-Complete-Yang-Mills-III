/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantWeld4D

/-!
# Forged Probe 4: Linear `1 / β` Drift Instead of Two-Loop `1 / β²` Drift in Jacobian Enclosure
# (`LEAN_RC=1`)

Hands `hε_bad : ∀ j < r, |ε j| ≤ C_Z / faithfulTwoLoopBetaSchedule ... (s₁ + j)` where quadratic
`/ (...) ^ 2` decay is required in `faithful_uv_jacobian_prod_enclosure` (a `1 / β` drift diverges
logarithmically as `r → ∞`; must fail with a type mismatch at `hε_bad`).
-/

set_option autoImplicit false

open Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVPlanarSquareCumulantWeld4D

theorem forged4_linear_drift_jacobian_enclosure
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {β_sc : ℝ} (hβ_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    {s₁ : ℕ} (hs₁_pos : 1 ≤ s₁)
    (hs₁_large : 1024 * C_Z ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ))
    (r : ℕ) (ε : ℕ → ℝ)
    (hε_bad : ∀ j < r,
      |ε j| ≤ C_Z / faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc (s₁ + j)) :
    let ζ := ∏ j ∈ Finset.range r, (1 + ε j)
    (63 / 64 : ℝ) ≤ ζ ∧ ζ ≤ (65 / 64 : ℝ) ∧ |ζ ^ 4 - 1| ≤ 1 / 16 :=
  faithful_uv_jacobian_prod_enclosure L_sc F_sc hβ_sc hδ_sc_lo hC_Z hs₁_pos hs₁_large r ε hε_bad
