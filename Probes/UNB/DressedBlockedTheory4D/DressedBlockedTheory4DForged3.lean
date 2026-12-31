/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DressedBlockedTheory4D

/-!
# Control `Forged3` for `Aperanton.DressedBlockedTheory4D`

The probe's `K5` with one bent piece: the step theorem is given the label above the floor alone,
`betaUVFloor G L ≤ T.β_orth`, where `blockTheory_step_dressedTube` asks for the floor plus two
one-loop shifts, `betaUVFloor G L + 2 * oneLoopBetaShift2 G L ≤ T.β_orth`. Lean must refuse the
argument `hβ_bad` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.DressedBlockedTheory4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.DressedBlockedTheory4D

/-- The module's own instance of this fact is local to it. -/
local instance instNeZeroTwoMulForged (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

theorem forged3_step_with_the_label_at_the_floor_alone
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] (hLc : 4 ≤ L_c)
    (T : DressedUVTheory G (2 * L_c)) (htube : InDressedUVTube G L T)
    (hβ_bad : betaUVFloor G L ≤ T.β_orth) :
    InDressedUVTube G L (blockTheory G L T) :=
  (blockTheory_step_dressedTube G L hLc T htube hβ_bad).1

end Aperanton.DressedBlockedTheory4DForged3
