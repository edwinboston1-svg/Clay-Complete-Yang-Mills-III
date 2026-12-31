/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

/-!
# Forged Negative Control 1 (`PBHR1a`):
Weakening `2 ≤ N 1` to `1 ≤ N 1` in `twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv` must be
refused. Countermodel: `N = ![4, 1, 2, 2]`, where `shiftSite4D x 1 = x` wraps around `ZMod 1`,
so `sliceGauge1 h` conjugates `U (x, 1)` instead of shifting its pin by `h⁻¹`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

theorem forged1_pin_shift_on_width_one_torus
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (hN1_bad : 1 ≤ N 1)
    (β β_pin : ℝ) (g₁ g₂ : SU2Group) :
    twoPinPartition4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N g₁ g₂ =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (g₂⁻¹ * g₁) :=
  @twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    N inferInstance hN1_bad (charPlaq SU2Group su2FundRep)
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep) β β_pin g₁ g₂

end Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged1
