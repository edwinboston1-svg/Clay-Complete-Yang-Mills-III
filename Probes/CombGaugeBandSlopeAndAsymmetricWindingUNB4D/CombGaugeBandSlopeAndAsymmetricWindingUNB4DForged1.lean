/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

/-!
# Forged Control 1 (`Rule 15.6` `swapDefect4D` Seed Bend on `CGBA3a`) for
# `Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D`

Countermodel (`Rule 15.6` binding `swapDefect4D`, paired with unbent copy `probe_unbent_forged1`):
weakens `hseed : swapDefect4D (SUNGroup 3) ... β₀ M₀ ≤ 1 / 80` to `≤ 1 / 40` in
`unboundedCold_of_weakCoupling_band_wrapShift` (`1 / 40 > 1 / 75`, breaking dyadic trapping).
Must fail with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D.Forged1

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

theorem forged_bend_seed_swapDefect4D_in_band_wrapShift
    {β₀ : ℝ} {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hseed_forged : swapDefect4D (SUNGroup 3)
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β₀ M₀ ≤ 1 / 40)
    {C_wrap : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β₀ ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β₀ B, C_wrap β ≤ c_B)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k : ℕ, 0 < ψ k)
    (hψ_div : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / ψ k) atTop atTop)
    (hwrap_band : ∀ (k : ℕ) [NeZero (2 ^ k * M₀)] (β : ℝ),
      β₀ ≤ β →
      lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (2 ^ k * M₀) ≤ β →
      swapDefect4D (SUNGroup 3)
        su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M₀) ≤ 1 / 75 →
      ∃ c_bulk : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ,
        (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |ymExpect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (boxHalf4D (2 ^ k * M₀))
              (fun U ↦ su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                (plaquetteHolonomy4D U ((0 : Site4D (boxHalf4D (2 ^ k * M₀))), pq))) -
            c_bulk pq| ≤
            (C_wrap β * ψ k) / (β * ((2 ^ k * M₀ : ℕ) : ℝ) ^ 4)) ∧
        (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |ymExpect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
              (boxFull4D (2 ^ k * M₀))
              (fun U ↦ su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                (plaquetteHolonomy4D U ((0 : Site4D (boxFull4D (2 ^ k * M₀))), pq))) -
            c_bulk pq| ≤
            (C_wrap β * ψ k) / (β * ((2 ^ k * M₀ : ℕ) : ℝ) ^ 4))) :
    (∀ k : ℕ, β₀ ≤ lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (2 ^ k * M₀)) ∧
    (∀ (N : ℕ), 0 < N → ∀ β : ℝ,
      swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N ≤
        1 / 75 →
      β ≤ lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (2 * N)) ∧
    UnboundedCold
      (swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unboundedCold_of_weakCoupling_band_wrapShift
    (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup hM₀ hseed_forged hC_bdd hψ_pos hψ_div
    hwrap_band

end Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D.Forged1
