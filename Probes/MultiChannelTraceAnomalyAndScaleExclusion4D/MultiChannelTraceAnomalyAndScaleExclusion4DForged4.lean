/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

/-!
# Control `Forged4` for `Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D`

Bends the non-zero CFT amplitude hypothesis `A ≠ 0` in
`af_log_twoPoint_refutes_all_powerLaws_and_cft_scaling` (`MCTA1a`) to `hA_bad : 0 ≤ A`. This is
mathematically sharp: at `A = 0` and `Δ_φ = 4`, `twoPointRadialAF c_AF` DOES satisfy
`r ^ (2 * 4) * twoPointRadialAF c_AF r → 0` as `r → 0⁺`. Lean must refuse `hA_bad` with a single
type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4DForged4

open Filter Topology
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

theorem forged4_nonneg_cft_amplitude_in_mcta1a
    (F : ℝ → ℝ) (c_AF Δ_φ A : ℝ) (hc_AF : 0 < c_AF)
    (hAF : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * F r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF))
    (hA_bad : 0 ≤ A) :
    ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * F r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A) :=
  (@af_log_twoPoint_refutes_all_powerLaws_and_cft_scaling F c_AF hc_AF hAF).1 Δ_φ A hA_bad

end Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4DForged4
