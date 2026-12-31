/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GlobalAllArityTubePolyBound4D

set_option autoImplicit false

namespace Aperanton.GlobalAllArityTubePolyBound4DForged3

open Aperanton.GlobalAllArityTubePolyBound4D
open Aperanton.OSWightmanBoundaryAndLocality4D

/-- Forged3: falsely claims global `HasTubePolyBound 1` for `exp(-i ζ₀⁰)` (refuted by `GATP3`). -/
theorem forged3_exp_neg_I_global_bound :
    HasTubePolyBound 1 (fun ζ : Fin 1 → Fin 4 → ℂ ↦ Complex.exp (-Complex.I * ζ 0 0)) :=
  exp_neg_I_boundedIm_refutes_global_tubePolyBound.2.2

end Aperanton.GlobalAllArityTubePolyBound4DForged3
