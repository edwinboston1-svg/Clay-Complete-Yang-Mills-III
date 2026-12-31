/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

/-!
# Control `Forged3` for `Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D`

Bends the non-zero trace-anomaly hypothesis `hc_ne : c_anom ≠ 0` in
`trace_anomaly_obstruction_and_spectral_positivity` (`MCTA1b`) on `ℂ` to `hc_bad : 0 ≤ c_anom`.
This is mathematically sharp: at `c_anom = 0` exact conformal tracelessness `T^μ_μ = 0` holds
identically. Lean must refuse `hc_bad` with a single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4DForged3

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

theorem forged3_nonneg_trace_anomaly_in_mcta1b
    (c_anom : ℝ) (hc_bad : 0 ≤ c_anom)
    (ch_st : Fin 4 → Fin 4 → SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ)
    (ch_0pp : SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ)
    (hTrace : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f) =
        (c_anom : ℂ) • ch_0pp f)
    (h0pp_nz : ∃ f : SchwartzMap Spacetime4 ℂ, ch_0pp f ≠ 0) :
    ¬ (∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f) = 0) :=
  (@trace_anomaly_obstruction_and_spectral_positivity ℂ inferInstance inferInstance
    c_anom hc_bad ch_st ch_0pp hTrace h0pp_nz).2.2.2

end Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4DForged3
