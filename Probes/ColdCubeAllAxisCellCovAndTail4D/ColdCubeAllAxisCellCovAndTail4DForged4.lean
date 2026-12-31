/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdCubeAllAxisCellCovAndTail4D

/-!
# Forged Control 4: Coupling Radius `β ≤ 1 / (430 * d)` Dropped in `CCAC4b`

Countermodel: `CompactNonAbelianGaugeCarrier` includes adjoint `SO(3)` carriers where unconditional
coldness at fixed side `N₀ = 16` is proved only for `β ≤ 1 / (430 * d)`, not arbitrary `β > 0`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.ColdCubeAllAxisCellCovAndTail4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ColdCubeAllAxisCellCovAndTail4D

theorem forged_unconditional_decay_without_coupling_cap
    (C : CompactNonAbelianGaugeCarrier SU2Group 2) {β : ℝ} (hβ0 : 0 < β)
    (k : ℕ) (hk : 1 ≤ k)
    (x w : Site4D (cube4 (2 * (2 ^ k * 16))))
    (hd3 : 3 ≤ torusInfDist (2 * (2 ^ k * 16)) x w) :
    |cubeCubeCov SU2Group (N := cube4 (2 * (2 ^ k * 16))) C.wilsonPlaq β x w| ≤
      ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        ((17 / 20 : ℝ) ^ (((torusInfDist (2 * (2 ^ k * 16)) x w - 3 : ℕ) : ℝ) / 16) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) :=
  @unconditional_dyadic_allAxis_cubeCubeCov_decay SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 C β hβ0 hβ0 k hk x w hd3

end Aperanton.ColdCubeAllAxisCellCovAndTail4DForged4
