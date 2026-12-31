/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D

/-!
# Forged Negative Control 3 (`LFPM3a`):
Weakening `2 * a ≤ s 1 * θ * β` to `a ≤ 4 * (s 1 * θ * β)` in
`annulus_expMoment_le_four_mul_of_const_exp_bound` must be refused. Countermodel: `a * q = 4 > 1`,
where the factorial moment bound `2 * C_exp * 4^k * k!` diverges in `∑ ρ^k` and `exp(a |X|)` can
reach `exp(8 * s 1 * θ * β) ≫ 4 * C_exp`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D

theorem forged3_supercritical_tilt_radius
    (s : SU2Group → ℝ) (hs : Continuous s)
    (habs : ∀ u : SU2Group, |s u| ≤ s 1) (hs1 : 0 < s 1)
    (a : ℝ) (ha : 0 ≤ a) (hrange_bad : a ≤ 4 * (s 1 * 1 * 1))
    (hexp : ∀ p : Plaquette4D (cube4 4), ymExpect4D SU2Group s 1 (cube4 4)
      (fun U ↦ Real.exp ((1 : ℝ) * (1 : ℝ) * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ 1) :
    ymExpect4D SU2Group s 1 (cube4 4)
      (fun U ↦ Real.exp (a * |annulusCondCentred SU2Group s 1 4 1 (plaqCubeCellField s) 0 U|)) ≤
      4 * 1 :=
  @annulus_expMoment_le_four_mul_of_const_exp_bound SU2Group inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    4 inferInstance s hs habs hs1 1 1 1 zero_lt_one zero_lt_one le_rfl hexp 1 le_rfl ha hrange_bad

end Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DForged3
