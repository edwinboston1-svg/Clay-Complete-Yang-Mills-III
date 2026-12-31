/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

/-!
# Forged control 2: `PUCF2a'` at a curvature that is only nonnegative

`truncated_cube_anderson_subgaussian_mgf` asks `0 < κ`. Here it is given `0 ≤ κ`.
-/

set_option autoImplicit false

namespace Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.Forged2

open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

theorem forged2_anderson_at_nonneg_curvature {ι : Type*} [Fintype ι]
    {r₀ κ : ℝ} (hr₀ : 0 < r₀) (hκ_bad : 0 ≤ κ) (g : ι → ℝ) :
    (∏ i : ι, ∫ x in (-r₀)..r₀, Real.exp (g i * x - (κ / 2) * x ^ 2)) ≤
      Real.exp ((∑ i : ι, (g i) ^ 2) / (2 * κ)) *
        (∏ _i : ι, ∫ x in (-r₀)..r₀, Real.exp (-(κ / 2) * x ^ 2)) :=
  truncated_cube_anderson_subgaussian_mgf hr₀ hκ_bad g

end Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.Forged2
