/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVEntranceTwoLoopMatch4D

/-!
# Control `Forged1` for `Aperanton.UVEntranceTwoLoopMatch4D`

The probe's `K2` turned round: the ball is claimed to be COLD at the side `M` (a statement on the
defect of the lattice measure), from the guard that proves it is not. Lean must refuse the term
with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.UVEntranceTwoLoopMatch4DForged1

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.DressedBlockedTheory4D Aperanton.UVEntranceTwoLoopMatch4D

theorem forged1_the_ball_is_cold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target) (M₀ : ℕ) [NeZero M₀]
    (M : ℕ) [NeZero M] :
    GradedBridgeReduction4D.ColdAt G (UVTargetDressedBall G L β_target M₀) M :=
  not_coldAt_uvTargetDressedBall L hβt M₀ M

end Aperanton.UVEntranceTwoLoopMatch4DForged1
