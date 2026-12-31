/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedSchurSaddlePushforward4D

/-!
# Forged Control 3 for `Aperanton.CurvedSchurSaddlePushforward4D`

Claims `haarChartConst H hCl ^ (49 * ∏ μ, boxHalf4D M₀ μ) = haarChartConst H hCl ^ (49 * ∏ μ,
boxFull4D M₀ μ)` (omitting `^ 2`) directly from `haarChartConst_nonTree_doubled_cover_sq_eq`. Must
fail with `LEAN_RC=1` and a single `Type mismatch` error.
-/

set_option autoImplicit false

namespace Aperanton.Probes.CurvedSchurSaddlePushforward4D

open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CurvedSchurSaddlePushforward4D

theorem forged3_omitted_square_haarChartConst
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) [CompactSpace H]
    (M₀ : ℕ) :
    haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, boxHalf4D M₀ μ) =
      haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, boxFull4D M₀ μ) :=
  haarChartConst_nonTree_doubled_cover_sq_eq H hCl M₀

end Aperanton.Probes.CurvedSchurSaddlePushforward4D
