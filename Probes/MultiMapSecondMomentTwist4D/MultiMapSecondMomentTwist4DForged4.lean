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

/-! Forged probe 4: omitting `ρ <= 1` in `1 / (1 + (W_diag - 1) / M) <= ρ`. -/

example {M : ℕ} (hM : 0 < M) {ρ W_diag : ℝ} (hρ : 0 < ρ) (hWd : 0 < W_diag)
    {R : Fin M → Fin M → ℝ}
    (hdiag : ∀ m : Fin M, R m m ≤ W_diag)
    (hoff : ∀ m k : Fin M, m ≠ k → R m k ≤ ρ)
    (hsm : ((M : ℝ) ^ 2) ≤ ρ * ∑ m : Fin M, ∑ k : Fin M, R m k) :
    1 / (1 + (W_diag - 1) / (M : ℝ)) ≤ ρ :=
  (multiMap_uniform_selfConsistent_quadratic_and_lowerBound hM hρ hWd hdiag hoff hsm).2.2
