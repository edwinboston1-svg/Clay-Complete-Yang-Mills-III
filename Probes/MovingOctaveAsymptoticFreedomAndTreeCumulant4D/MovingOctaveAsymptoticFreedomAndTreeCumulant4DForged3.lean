/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

/-!
# Control `Forged3` (Genuine `ymExpect4D (SUNGroup 2)` Disjoint-Half Support Control in `MOAF3b`)
# for `Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D`

Passes positive-half time `hk₂_bad : k₂ < (n : ℤ)` where strict negative-half time
`(n : ℤ) + 1 ≤ k₂` is required in `su2_zero_coupling_posNeg_cube_cumulant4_eq_zero` (refuted on
`ymExpect4D (SUNGroup 2)` at `β = 0` in `Probe.P3` / `MOAF3b-3` where overlapping link support
yields connected 4-cumulant `= 1 ≠ 0`). Lean must reject `hk₂_bad` with `LEAN_RC=1` and zero
metavariables (`0 ?m.`).
-/

set_option autoImplicit false

namespace Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4DForged3

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

theorem forged3_overlap_half_in_su2_zero_coupling_cumulant4
    (n : ℕ) [h2n : NeZero (2 * n)] (hn3 : 3 ≤ n)
    (σ : Fin 4 → Site4D (cube4 (2 * n)))
    (k₀ k₁ k₂ k₃ : ℤ)
    (hk₀_lo : 0 ≤ k₀) (hk₀_hi : k₀ < (n : ℤ))
    (hk₁_lo : 0 ≤ k₁) (hk₁_hi : k₁ < (n : ℤ))
    (hk₂_bad : k₂ < (n : ℤ)) (hk₂_hi : k₂ + 1 < 2 * (n : ℤ))
    (hk₃_lo : (n : ℤ) + 1 ≤ k₃) (hk₃_hi : k₃ + 1 < 2 * (n : ℤ))
    (hσ0 : σ 0 0 = ((k₀ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hσ1 : σ 1 0 = ((k₁ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hσ2 : σ 2 0 = ((k₂ : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hσ3 : σ 3 0 = ((k₃ : ℤ) : ZMod (cube4 (2 * n) 0))) :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    connSiteCumulant4 (SUNGroup 2) F₂.wilsonPlaq 0 (cube4 (2 * n))
      (plaqCubeCellField F₂.wilsonPlaq) σ = 0 :=
  @su2_zero_coupling_posNeg_cube_cumulant4_eq_zero n h2n hn3 σ k₀ k₁ k₂ k₃
    hk₀_lo hk₀_hi hk₁_lo hk₁_hi hk₂_bad hk₂_hi hk₃_lo hk₃_hi hσ0 hσ1 hσ2 hσ3

end Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4DForged3
