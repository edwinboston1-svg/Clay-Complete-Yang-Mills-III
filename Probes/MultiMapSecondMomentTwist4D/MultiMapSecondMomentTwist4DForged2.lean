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

/-! Forged probe 2: omitting `hs_odd` in `fourDim_disjointStack_twistRatio_quadratic`. -/

example (β : ℝ) :
    let N : Fin 4 → ℕ := fun _ ↦ 2
    let s := charPlaq (SUNGroup 2) (sunFundRep 2)
    let ρ : ℝ := stack01TwistRatio4D (SUNGroup 2) s β N
    let W_diag : ℝ := stack01DiagWeight4D (SUNGroup 2) s β N
    1 ≤ (1 - 1 / ((2 * 2 : ℕ) : ℝ)) * ρ ^ 2 + (W_diag / ((2 * 2 : ℕ) : ℝ)) * ρ :=
  (fourDim_disjointStack_twistRatio_quadratic (SUNGroup 2)
    su2NegOneSUN_center su2NegOneSUN_mul_self
    (continuous_charPlaq (SUNGroup 2) (sunFundRep 2)) β (fun _ ↦ 2)).2.2.1
