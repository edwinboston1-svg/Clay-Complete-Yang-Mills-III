/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiMapSecondMomentTwist4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MultiMapSecondMomentTwist4D

/-! Forged probe 3: passing `0 <= ε` instead of `0 < ε` to elongated-slab limit. -/

example (β : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (N₀ N₁ : ℕ) [NeZero N₀] [NeZero N₁], M₀ ≤ N₀ * N₁ →
      let N : Fin 4 → ℕ := ![N₀, N₁, 2, 2]
      let _ : ∀ μ, NeZero (N μ) := fun μ ↦ by fin_cases μ <;> dsimp [N] <;> infer_instance
      1 - ε ≤ stack01TwistRatio4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β N :=
  (su2_4d_disjointStack_twistRatio_quadratic β).2 2 2 hε
