/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdCubeAllAxisCellCovAndTail4D

/-!
# Forged Control 2: Separation `3 ≤ torusInfDist` Bent to `0 ≤ torusInfDist` in `CCAC2d`

Countermodel: at `x = w` (`torusInfDist = 0 < 3`), the two cube cells share all 24 plaquettes and
violate the positive-half separation required for site reflection positivity.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.ColdCubeAllAxisCellCovAndTail4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ColdCubeAllAxisCellCovAndTail4D

theorem forged_zero_separation_cubeCubeCov_decay
    (R : ContUnitaryRep SU2Group 2) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D SU2Group (charPlaq SU2Group R) β N₀ ≤ 1 / 80)
    (k : ℕ) (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (x w : Site4D (cube4 (2 * M))) (hd_bent : 0 ≤ torusInfDist (2 * M) x w) :
    |cubeCubeCov SU2Group (N := cube4 (2 * M)) (charPlaq SU2Group R) β x w| ≤
      ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        ((17 / 20 : ℝ) ^ (((torusInfDist (2 * M) x w - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
  @cold_cube_cube_torusInfDist_abs_le SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β hβ N₀ hN₀ hcold k hk M inferInstance hM hM4 x w hd_bent

end Aperanton.ColdCubeAllAxisCellCovAndTail4DForged2
