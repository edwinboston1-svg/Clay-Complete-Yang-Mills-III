/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

/-!
# Forged Control 1 for `Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D`

Bends the interior-ball support hypothesis `ballLinkPred M r z e₀` to `ballLinkPred M (r + 1) z e₀`
in `ballCondExpect_linkVar_schwingerDyson_eq_zero` (`PTVS2a-2`). Countermodel (`K5a` in `Probe`):
an exterior link at `torusInfDist = r + 1` is frozen to `W e₀ = 1` under `ballCondExpect`, so at
`β = 0` a faithful matrix observable shifts by `c_g > 0`. Must fail with `LEAN_RC=1`.

## What this file does not prove
Intentionally forged negative test; does not compile.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4DForged1

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D

theorem forged_exterior_link_ballCond_sd
    {s : SUNGroup 2 → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) (e₀ : Link4D (cube4 M))
    (he₀_bad : ballLinkPred M (r + 1) z e₀) (g : SUNGroup 2)
    {F : (Link4D (cube4 M) → SUNGroup 2) → ℝ} (hF : Continuous F) :
    ballCondExpect (SUNGroup 2) s β M r z
      (fun U ↦ F (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
        (F (linkMul e₀ g U) - F U)) 1 = 0 :=
  (ballCondExpect_linkVar_schwingerDyson_eq_zero
    (G := SUNGroup 2) (s := s) hs β (M := M) (r := r) z (e₀ := e₀) he₀_bad g (F := F) hF).2.1

end Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4DForged1
