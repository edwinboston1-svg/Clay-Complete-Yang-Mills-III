/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVOctaveScales4D

/-!
# Control `Forged3` for `Aperanton.UVOctaveScales4D`

The probe's `K1` with one bent piece: the ratio is inverted, the Killing ratio of the group over
the carrier's quadratic constant. The claim is offered as an unfolding, by `rfl`, so that Lean
compares the definition's body with the bent value. Lean must refuse the `rfl` with a type
mismatch.
-/

set_option autoImplicit false

namespace Aperanton.UVOctaveScales4DForged3

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D

example {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) :
    UVOctaveScales4D.killingCouplingRatio F_sc L = killingRatio L / F_sc.c_R :=
  rfl

end Aperanton.UVOctaveScales4DForged3
