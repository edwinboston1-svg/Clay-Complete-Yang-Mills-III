/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdCubeAllAxisCellCovAndTail4D

/-!
# Forged Control 3: Tolerance `0 < ε` Bent to `ε ≤ 0` in `CCAC3b`

Countermodel: at `ε = -1 ≤ 0`, a finite sum of non-negative terms `|cubeCubeCov| ≥ 0` is always
`≥ 0` and can never be `≤ -1`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.ColdCubeAllAxisCellCovAndTail4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ColdCubeAllAxisCellCovAndTail4D

theorem forged_nonpos_eps_far_susceptibility
    (R : ContUnitaryRep SU2Group 2) {N₀ : ℕ} (hN₀ : 0 < N₀)
    {ε : ℝ} (hε_bent : ε ≤ 0) :
    ∃ ρ j₀ : ℕ, 3 ≤ ρ ∧ 2 ≤ j₀ ∧ ∀ (β : ℝ), 0 < β →
      swapDefect4D SU2Group (charPlaq SU2Group R) β N₀ ≤ 1 / 80 → ∀ (k : ℕ), j₀ ≤ k →
        ∀ (M : ℕ) [NeZero M], M = 2 ^ k * N₀ →
          ∀ (x : Site4D (cube4 (2 * M))),
            ∑ w : Site4D (cube4 (2 * M)),
              (if ρ < torusInfDist (2 * M) x w then
                |cubeCubeCov SU2Group (N := cube4 (2 * M))
                  (charPlaq SU2Group R) β x w| else 0) ≤ ε :=
  @exists_cold_cube_far_susceptibility_le SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R N₀ hN₀ ε hε_bent

end Aperanton.ColdCubeAllAxisCellCovAndTail4DForged3
