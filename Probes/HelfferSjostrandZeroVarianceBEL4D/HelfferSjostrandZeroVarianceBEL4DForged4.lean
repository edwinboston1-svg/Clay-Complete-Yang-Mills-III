/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HelfferSjostrandZeroVarianceBEL4D

/-!
# Forged Probe 4 (`HSBL2` — Non-Positive Boltzmann Weight Refusal)

Weakens `(hW0_pos : ∀ ω, 0 < W0 ω)` to `(hW0_bad : ∀ ω, 0 ≤ W0 ω)` in
`helfferSjostrand_oneLoop_zeroVariance_and_exactAttainment`.
Must fail (`LEAN_RC=1`, 1 error, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.HelfferSjostrandZeroVarianceBEL4DForged4

open MeasureTheory
open Aperanton.HelfferSjostrandZeroVarianceBEL4D

theorem forged4_nonneg_weight_oneLoop_rejected
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W0 f₂ : Ω → ℝ) (hW0_bad : ∀ ω, 0 ≤ W0 ω) (hW0_int : Integrable W0 μ)
    (hfW_int : Integrable (fun ω ↦ f₂ ω * W0 ω) μ) (κ_1L : ℝ) :
    0 < ∫ ω, W0 ω ∂μ :=
  (helfferSjostrand_oneLoop_zeroVariance_and_exactAttainment μ W0 f₂
    hW0_bad hW0_int hfW_int κ_1L).1

end Aperanton.HelfferSjostrandZeroVarianceBEL4DForged4
