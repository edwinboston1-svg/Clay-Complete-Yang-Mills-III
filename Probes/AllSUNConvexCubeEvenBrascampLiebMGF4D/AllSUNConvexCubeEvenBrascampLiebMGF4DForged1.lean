/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

/-!
# Control `Forged1` (`Pass 133.3` Sum-Ball vs `L^∞` Cube Control) for
# `Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D`

Replaces the per-coordinate `L^∞` cube hypothesis `∀ i : Fin 96, |x i| ≤ r_sf` in
`nonabelian_plaquette_bch_hessian_floor_on_cube` with `Pass 133.3`'s `96`-plaquette `ℓ_1`-sum ball
`∑ i : Fin 96, |x i| ≤ 96 * r_sf` (mathematically falsified by Part 3 of `CCBL2`, which exhibits
eigenvalue `-23 / 18 < 0` on the sum ball at `r_sf = 1 / 72 < 1 / 36`). Lean must refuse
`hx_sumball` with `LEAN_RC=1` and zero metavariables (`0 ?m.`).
-/

set_option autoImplicit false

namespace Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4DForged1

open scoped BigOperators
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

theorem forged1_sumball_replaces_linf_cube_in_bch_floor
    (x : Fin 96 → ℝ) (hx_sumball : (∑ i : Fin 96, |x i|) ≤ 96 * (1 / 72 : ℝ))
    (Q_flat R_bch : (Fin 96 → ℝ) → (Fin 96 → ℝ) → ℝ) (v : Fin 96 → ℝ)
    (hQ : (1 / 18 : ℝ) * (∑ i : Fin 96, (v i) ^ 2) ≤ Q_flat x v)
    (hR : ∀ z : Fin 96 → ℝ, (∀ i : Fin 96, |z i| ≤ (1 / 72 : ℝ)) →
      |R_bch z v| ≤ (1 : ℝ) * (1 / 72 : ℝ) * ∑ i : Fin 96, (v i) ^ 2) :
    ((1 : ℝ) / 36) * (∑ i : Fin 96, (v i) ^ 2) ≤ (1 : ℝ) * (Q_flat x v + R_bch x v) :=
  (@nonabelian_plaquette_bch_hessian_floor_on_cube 96 (1 : ℝ) (1 : ℝ) (1 / 72 : ℝ)
    one_pos one_pos (by norm_num) x hx_sumball).1 Q_flat R_bch v hQ hR

end Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4DForged1
