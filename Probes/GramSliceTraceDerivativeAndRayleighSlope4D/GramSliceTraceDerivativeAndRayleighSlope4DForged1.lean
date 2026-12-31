/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

/-!
# Forged Control 1 for `Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D`

Countermodel: on the `1 × 1` family `T(b) = !![1 + b]` at `n = 2`, `β = 0`, `(T(b)^2).trace =
(1 + b)^2` has derivative `2` at `0`, NOT `1 = (T(0)^1 * T').trace`. Forges dropping the factor
`n •` in `hasDerivAt_matrix_pow_trace_eq_nsmul` (`GSTR1a`). Must fail with 1 error and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D.Forged1

open Matrix
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

theorem forged_drop_nsmul_factor
    (T : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T' : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ)
    (hderiv : ∀ i j : Fin 2, HasDerivAt (fun b ↦ T b i j) (T' i j) β) :
    HasDerivAt (fun b ↦ (T b ^ 2).trace) ((T β ^ 1 * T').trace) β := by
  let i1 : RCLike ℝ := inferInstance
  let i2 : Fintype (Fin 2) := inferInstance
  let i3 : DecidableEq (Fin 2) := inferInstance
  exact @hasDerivAt_matrix_pow_trace_eq_nsmul ℝ i1 (Fin 2) i2 i3 T T' β hderiv 2

end Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D.Forged1
