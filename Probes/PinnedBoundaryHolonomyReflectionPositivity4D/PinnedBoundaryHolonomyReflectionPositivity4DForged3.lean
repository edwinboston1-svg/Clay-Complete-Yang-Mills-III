/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

/-!
# Forged Negative Control 3 (`PBHR3b`):
Replacing unit-sphere normalization `n₁^2 + n₂^2 + n₃^2 = 1` with `n₁^2 + n₂^2 + n₃^2 = 0` in
`su2_pinned_mean_current_integral_bound_54_3` must be refused. Countermodel: `(n₁, n₂, n₃) = 0`,
where `su2AxisExp 0 0 0 t = (cos t) • I ∉ SU(2)` at `t = π / 2` (`det = cos^2(π/2) = 0 ≠ 1`).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

theorem forged3_zero_axis_vector_54_3
    (β β_pin n₁ n₂ n₃ : ℝ) (hunit_bad : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 0)
    (hunit_ref : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1) :
    1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin
          (fun _ : Fin 4 ↦ 4) su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin
          (fun _ : Fin 4 ↦ 4) 1 ≤
      ∫ t in (0 : ℝ)..Real.pi,
        |su2PinnedMeanCurrent4D β β_pin (fun _ : Fin 4 ↦ 4) hunit_ref t| :=
  su2_pinned_mean_current_integral_bound_54_3
    (N := fun _ : Fin 4 ↦ 4) (n := 2) rfl (le_rfl : 2 ≤ 2) (by decide : 2 ≤ (fun _ : Fin 4 ↦ 4) 1)
    β β_pin hunit_bad

end Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged3
