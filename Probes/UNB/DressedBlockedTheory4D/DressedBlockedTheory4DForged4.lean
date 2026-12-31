/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DressedBlockedTheory4D

/-!
# Control `Forged4` for `Aperanton.DressedBlockedTheory4D`

The probe's `K6` with one bent piece: the floor is claimed to be at least five, where
`betaUVFloor_ge_four_and_pos` gives at least four. Lean must refuse the term with a type
mismatch.
-/

set_option autoImplicit false

namespace Aperanton.DressedBlockedTheory4DForged4

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.DressedBlockedTheory4D

theorem forged4_floor_at_least_five
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    5 ≤ betaUVFloor G L :=
  (betaUVFloor_ge_four_and_pos G L).1

end Aperanton.DressedBlockedTheory4DForged4
