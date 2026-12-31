/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

/-!
# Forged Negative Control 2 (`PBHR2c`):
Weakening `2 ≤ n` (`N 0 = 2 * n`) to `1 ≤ n` in `abs_pinnedHolonomyZ4D_le_one_50_3_c` must be
refused. Countermodel: `n = 1` (`N 0 = 2`), where `x 0 = 1` lies at `(x 0).val = 1 = n` so
`reflSite0` maps `x 0 = 1` onto itself (`-1 = 1` in `ZMod 2`), collapsing positive/negative half
disjointness.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

theorem forged2_half_torus_width_one
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (n : ℕ) (hN0 : N 0 = 2 * n) (h2n_bad : 1 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) (x : SU2Group) :
    |pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N x| ≤
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 :=
  abs_pinnedHolonomyZ4D_le_one_50_3_c SU2Group (N := N) (n := n) hN0 h2n_bad hN1
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    (charPlaq_inv SU2Group su2FundRep) β β_pin x

end Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged2
