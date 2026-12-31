/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

/-! # Forged control 1 of `CoarseBallPropagatorSumAndBetaBallWeld4D`: the coarse-ball bound
`hcoarse_kir` is weakened to twice the tolerance; the application must be refused there. -/

set_option autoImplicit false

namespace Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4DForged1

open Filter Set Topology Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D

theorem forged_coarse_bound_doubled
    {N_lat : ℕ → ℕ} {a_lat : ℕ → ℝ}
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (C_seq : ℕ → SpacetimeN 2 → ℝ)
    {c_AF : ℝ}
    (hcoarse_kir : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (K_ir r_max : ℝ),
      2 ≤ q_uv ∧ 8 ≤ K_ir ∧ 0 < r_max ∧
      ∀ {r : ℝ}, 0 < r → r ≤ r_max →
      ∀ {m : ℕ}, a_lat m ≤ 2 ^ (-(q_uv : ℤ)) * r →
        K_ir * r ≤ (N_lat m : ℝ) * a_lat m →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |C_seq m x - twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ 2 * ε) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |C_seq m x - twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε
    :=
  coarseBall_kir_propagator_weld_to_hLat_af ha_zero hIR C_seq hcoarse_kir

end Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4DForged1
