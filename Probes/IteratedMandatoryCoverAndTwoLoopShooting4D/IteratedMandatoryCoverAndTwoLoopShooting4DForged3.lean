/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

/-!
# Forged Control 3 for `Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D`

Weakens `(hδ_odd : δ_odd ≤ 1 / 3)` to `(hδ_bad : δ_odd ≤ 1)` in
`parity_cumulant_second_order_drop_vs_inv_sqrt_div.2`. Must fail with `LEAN_RC=1` and a single
`Application type mismatch` error with zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.IteratedMandatoryCoverAndTwoLoopShooting4D

open MeasureTheory
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D

theorem forged3_weakened_odd_fluct_bound
    {S : Set (Fin 1 → ℝ)}
    (hS_meas : MeasurableSet S) (hS_symm : ∀ ξ : Fin 1 → ℝ, ξ ∈ S → -ξ ∈ S)
    {W₀ V_odd V_even : (Fin 1 → ℝ) → ℝ} {δ_odd δ_even : ℝ}
    (hW_nn : ∀ ξ : Fin 1 → ℝ, 0 ≤ W₀ ξ)
    (hW_even : ∀ ξ : Fin 1 → ℝ, W₀ (-ξ) = W₀ ξ)
    (hW_int : IntegrableOn W₀ S volume)
    (hZ_pos : 0 < (∫ ξ in S, W₀ ξ))
    (hodd : ∀ ξ : Fin 1 → ℝ, V_odd (-ξ) = -V_odd ξ)
    (heven : ∀ ξ : Fin 1 → ℝ, V_even (-ξ) = V_even ξ)
    (hVo_bd : ∀ ξ ∈ S, |V_odd ξ| ≤ δ_odd)
    (hVe_bd : ∀ ξ ∈ S, |V_even ξ| ≤ δ_even)
    (hδ_bad : δ_odd ≤ 1)
    (hδe_le : δ_even ≤ 1 / 4)
    (hint_exp : IntegrableOn (fun ξ ↦ Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) S volume)
    (hint_quad : IntegrableOn (fun ξ ↦ (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ) S volume) :
    |Real.log ((∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) / (∫ ξ in S, W₀ ξ))| ≤
      δ_odd ^ 2 / 2 + δ_even ∧
    |Real.log ((∫ ξ in S, Real.exp (V_odd ξ + V_even ξ) * W₀ ξ) / (∫ ξ in S, W₀ ξ)) -
        (∫ ξ in S, (V_odd ξ ^ 2 / 2 + V_even ξ) * W₀ ξ) / (∫ ξ in S, W₀ ξ)| ≤
      12 * (δ_odd ^ 4 + δ_even ^ 2) :=
  parity_cumulant_second_order_drop_vs_inv_sqrt_div.2 (I := Fin 1) (S := S)
    hS_meas hS_symm (W₀ := W₀) (V_odd := V_odd) (V_even := V_even)
    (δ_odd := δ_odd) (δ_even := δ_even)
    hW_nn hW_even hW_int hZ_pos hodd heven hVo_bd hVe_bd hδ_bad hδe_le hint_exp hint_quad

end Aperanton.Probes.IteratedMandatoryCoverAndTwoLoopShooting4D
