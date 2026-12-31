/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVEntranceTwoLoopMatch4D

/-!
# Control `Forged4` for `Aperanton.UVEntranceTwoLoopMatch4D`

The probe's `K3` with one bent piece: `T.s_plaq = T.s_plaq` is supplied where
`dressedRecord_sideTheory_mem_uvTargetDressedBall` asks that the plaquette function of the record
be the carrier's, `T.s_plaq = L.carrier.wilsonPlaq`. Lean must refuse the argument `hsT_bad` with
a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.UVEntranceTwoLoopMatch4DForged4

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.DressedBlockedTheory4D Aperanton.UVEntranceTwoLoopMatch4D

theorem forged4_every_record_of_any_plaquette_function
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target) {M₀ : ℕ} [NeZero M₀]
    (T : DressedUVTheory G M₀) (hsT_bad : T.s_plaq = T.s_plaq) :
    T.sideTheory ∈ UVTargetDressedBall G L β_target M₀ :=
  dressedRecord_sideTheory_mem_uvTargetDressedBall L hβt T hsT_bad

end Aperanton.UVEntranceTwoLoopMatch4DForged4
