/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

/-!
# Control `Forged2` (Dropping `x ∈ offDiagShell4D 4 δ` in `MOAF2a`) for
# `Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D`

Passes `hδ : 0 < δ` where `hx : x ∈ offDiagShell4D 4 δ` is required in
`treeVertexBallInt4D_and_latSum4D_upper_of_offDiagShell` (refuted in `Probe.P2` at coincident
points `x = fun _ ↦ 0` with `δ = 1, R = 1, a = 1 / 200`, where `treeVertexBallInt4D ≥ 6250000 >
1200000`). Lean must reject `hδ` with `LEAN_RC=1` and zero metavariables (`0 ?m.`).
-/

set_option autoImplicit false

namespace Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4DForged2

open Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

theorem forged2_drop_offDiagShell_in_treeVertex_upper
    (δ a R : ℝ) (hδ : 0 < δ) (ha : 0 < a) (hR : 0 < R)
    (x : SpacetimeN 4) (S : Finset (Fin 4 → ℤ)) :
    0 ≤ treeVertexBallInt4D a R x ∧
    treeVertexBallInt4D a R x ≤ 1200000 / δ ^ 4 ∧
    0 ≤ treeVertexLatSum4D a S x ∧
    treeVertexLatSum4D a S x ≤ 307200000 / δ ^ 4 :=
  @treeVertexBallInt4D_and_latSum4D_upper_of_offDiagShell δ a R hδ ha hR x hδ S

end Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4DForged2
