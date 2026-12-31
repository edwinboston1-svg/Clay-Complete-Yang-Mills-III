/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

/-!
# Forged Control 2 for `Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D`

Bends the deep-interior link hypothesis `ballLinkPred M (r - 1) z e₀` to `ballLinkPred M r z e₀`
in `deepInterior_staple_in_ball_and_vacuumSD_eq` (`PTVS2b`). Countermodel (`K5b` in `Probe`): on
`cube4 8` at `r = 1`, link `(![1, 0, 0, 0], 1)` lies in `ballLinkPred 8 1 0` while its forward
staple plaquette `(![1, 0, 0, 0], (0, 1))` exits `strictlyInsidePlaqs 8 1 0`. Must fail (`RC=1`).

## What this file does not prove
Intentionally forged negative test; does not compile.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4DForged2

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

theorem forged_boundary_link_staples_strictly_inside
    {s : SUNGroup 2 → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (hr1 : 1 ≤ r)
    (z : Site4D (cube4 M)) (e₀ : Link4D (cube4 M))
    (he₀_bad : ballLinkPred M r z e₀) :
    ∀ p ∈ linkStaplePlaquettes (cube4 M) e₀, p ∈ strictlyInsidePlaqs M r z :=
  (deepInterior_staple_in_ball_and_vacuumSD_eq
    (G := SUNGroup 2) (s := s) hs β (M := M) (r := r) hr1 z).1 (e₀ := e₀) he₀_bad

end Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4DForged2
