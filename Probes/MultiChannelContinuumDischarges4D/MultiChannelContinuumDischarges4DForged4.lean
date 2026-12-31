/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelContinuumDischarges4D

/-!
# Negative Control G4 for `Aperanton.MultiChannelContinuumDischarges4D`

Drops `c_trace_anom ≠ 0` (`0 = 0` supplied where `0 ≠ 0` is required) when applying
`stress00_nonzero_of_trace_anomaly` (must fail with application type mismatch).
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelContinuumDischarges4DForged4

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelContinuumDischarges4D

theorem forged_mcd_g4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hTrace : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        ((0 : ℝ) : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f) :
    ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
  stress00_nonzero_of_trace_anomaly jw1 (rfl : (0 : ℝ) = 0) hTrace

end Aperanton.MultiChannelContinuumDischarges4DForged4
