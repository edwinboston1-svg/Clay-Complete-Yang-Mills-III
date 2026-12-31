/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RadialTwoPointAndStressWard4D

/-!
# Negative Control G3 for `Aperanton.RadialTwoPointAndStressWard4D`

Mismatches the stress-channel Lorentz index `(0, 1)` against `(0, 2)` in `stressBorchersOp_vacuum`
(must be refused with one fast `Type mismatch` on `Fin 4` indices).
-/

set_option autoImplicit false

namespace Aperanton.RadialTwoPointAndStressWard4DForged3

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.RadialTwoPointAndStressWard4D

theorem forged_rw_g3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (h : SchwartzMap Spacetime4 ℂ) :
    stressBorchersOp jw1 0 1 h ⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩ =
      jw1.channelState (jw1.embedTag (.stress2pp 0 2)) h :=
  stressBorchersOp_vacuum jw1 0 1 h

end Aperanton.RadialTwoPointAndStressWard4DForged3
