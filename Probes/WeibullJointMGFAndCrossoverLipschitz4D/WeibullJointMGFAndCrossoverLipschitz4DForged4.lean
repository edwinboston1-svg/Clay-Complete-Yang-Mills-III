/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

set_option autoImplicit false

namespace Aperanton.Probes.WeibullJointMGFAndCrossoverLipschitz4D

open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

/-- Forged probe 4 (`WJMC4` control): weakens `0 < δ_uv` to `0 ≤ δ_uv` in
    `unboundedCold_crossing_of_uvStep_and_lipschitzGrid`. Must fail with 1 error and `0 ?m`. -/
theorem forged4_weakens_delta_uv_pos_to_nonneg
    {β_gkpd β_UV δ_uv δ_win L_fib η_grid : ℝ} {n : ℕ} (pts : Fin n → ℝ)
    (β_next : ℝ → ℝ)
    (hδ_uv_weak : 0 ≤ δ_uv) (hδ_win : 0 < δ_win) (hL_nn : 0 ≤ L_fib)
    (huv_drop : ∀ ⦃β : ℝ⦄, β_UV ≤ β → β_next β ≤ β - δ_uv)
    (hlip : ∀ ⦃b₁ b₂ : ℝ⦄, b₁ ∈ Set.Icc β_gkpd β_UV → b₂ ∈ Set.Icc β_gkpd β_UV →
      |β_next b₁ - β_next b₂| ≤ L_fib * |b₁ - b₂|)
    (hcov : ∀ β ∈ Set.Icc β_gkpd β_UV, ∃ i : Fin n, |β - pts i| ≤ η_grid)
    (hpts_mem : ∀ i : Fin n, pts i ∈ Set.Icc β_gkpd β_UV)
    (hpts_drop : ∀ i : Fin n, β_next (pts i) ≤ pts i - δ_win)
    (hgrid_fine : (1 + L_fib) * η_grid ≤ δ_win / 2)
    (β_bare : ℝ) :
    ∃ k : ℕ, (β_next^[k] β_bare) < β_gkpd :=
  unboundedCold_crossing_of_uvStep_and_lipschitzGrid
    (β_gkpd := β_gkpd) (β_UV := β_UV) (δ_uv := δ_uv) (δ_win := δ_win)
    (L_fib := L_fib) (η_grid := η_grid) (n := n)
    pts β_next hδ_uv_weak hδ_win hL_nn huv_drop hlip hcov hpts_mem hpts_drop hgrid_fine β_bare

end Aperanton.Probes.WeibullJointMGFAndCrossoverLipschitz4D
