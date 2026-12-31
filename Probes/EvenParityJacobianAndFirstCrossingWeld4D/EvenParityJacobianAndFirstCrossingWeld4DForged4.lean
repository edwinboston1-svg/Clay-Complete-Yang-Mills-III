/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

/-!
# Negative Control `Forged4` (`γ₀ = 0` Poincaré Collapse Guard) for
`Aperanton.EvenParityJacobianAndFirstCrossingWeld4D`

Weakens `(hγ₀ : 0 < γ₀)` to `(hγ_bad : 0 ≤ γ₀)` in `exists_exitSide_for_generalRange_heatBath_gap`.
Must fail with `LEAN_RC=1` (`errors=1`, `warnings=0`, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.EvenParityJacobianAndFirstCrossingWeld4DForged4

open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

theorem forged4_zero_poincare_gap
    (d r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    (B_Φ β_max C_rect γ₀ : ℝ)
    (hBΦ : 0 ≤ B_Φ) (hβ_max : 0 ≤ β_max) (hC_rect : 0 ≤ C_rect)
    (hγ_bad : 0 ≤ γ₀) :
    ∃ M_min : ℕ,
      8 * r₀ ≤ M_min ∧
      3 * r₀ + 1 ≤ M_min ∧
      ∀ {M₀ : ℕ}, M_min ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, |β_eff| ≤ β_max → |c_rect| ≤ C_rect →
        500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
        1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ₀ :=
  exists_exitSide_for_generalRange_heatBath_gap d r₀ hr₀
    (B_Φ := B_Φ) (β_max := β_max) (C_rect := C_rect) (γ₀ := γ₀)
    hBΦ hβ_max hC_rect hγ_bad

end Aperanton.EvenParityJacobianAndFirstCrossingWeld4DForged4
