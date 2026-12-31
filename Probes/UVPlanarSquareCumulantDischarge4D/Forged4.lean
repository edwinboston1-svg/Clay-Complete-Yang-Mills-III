/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantDischarge4D

/-!
# Forged4: Over-Claimed Asymptotic-Freedom Floor (`LEAN_RC=1`)

Mutates `9 / Real.pi ^ 4 ≤ c_AF_ym G L` to `10 / Real.pi ^ 4 ≤ c_AF_ym G L` (fails on `SU(2)`).
-/

set_option autoImplicit false

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVPlanarSquareCumulantDischarge4D

theorem forged4_c_AF_ym_ge_ten
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    10 / Real.pi ^ 4 ≤ c_AF_ym G L :=
  (nonAbelian_lieDim_ge_three_and_c_AF_ym_sharp L).2.1
