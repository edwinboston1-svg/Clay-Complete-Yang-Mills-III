/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantDischarge4D

/-!
# Forged1: the Free Cumulant on the Tetrahedron Claimed Equal to One (`LEAN_RC=1`)

`tetraConfig4D_vanishing_vs_squareConfig4D_pos` gives the free fourth cumulant on the regular
tetrahedron the value `0`. This file claims the value `1` from it (must fail with a type mismatch
at the forged term: `= 0` where `= 1` is claimed).

The first form of this file claimed `0 < ymFreeUrsell4 … (tetraConfig4D r)` from the positivity on
the SQUARE; Lean then tried to identify the two configurations and ran out of heartbeats, which
refuses nothing. Rewritten 2026-11-21.
-/

set_option autoImplicit false

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.PerturbativeUVDriftCone4D
open Aperanton.SuzukiEMTAndNonTrivial4D Aperanton.UVPlanarSquareCumulantDischarge4D

theorem forged1_tetra_value_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {r : ℝ} (hr : 0 < r) :
    ymFreeUrsell4 (lieDimOf G L) (tetraConfig4D r) = 1 :=
  (tetraConfig4D_vanishing_vs_squareConfig4D_pos L hr).1
