/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

/-!
# Forged Control 2 (`IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged2`)

Relaxes `euclidNorm4 z ≤ movingOctaveRadiusCap ℓ_conf M₁` to `0 ≤ euclidNorm4 z` in
`movingOctave_powerLog_scaling_and_beta_poly_bound`. Must fail to compile (`LEAN_RC=1`, `errors=1`,
`warnings=0`, `mvars=0`); refuted by `p5b_forged2_countermodel` in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged2

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

theorem forged_movingOctave_without_radiusCap
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} (hM₁ : 0 < M₁) (q_uv : ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} (B_δ : ℝ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ max 0 B_δ)
    {z : Spacetime4} (hz_pos : 0 < euclidNorm4 z) (hz_nn : 0 ≤ euclidNorm4 z) :
    0 < movingOctaveRadiusCap ℓ_conf M₁ ∧
    1 + Real.log 2 ≤ 1 + |Real.log (euclidNorm4 z)| :=
  let h := movingOctave_powerLog_scaling_and_beta_poly_bound
    (G_sc := G_sc) (d_sc := d_sc) (ℓ_conf := ℓ_conf) (M₁ := M₁)
    (β_cross := β_cross) (δβ := δβ) (z := z)
    F_sc hℓ hM₁ q_uv hβc B_δ hδ_lo hδ_abs hz_pos hz_nn
  ⟨h.1, h.2.1⟩

end Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged2
