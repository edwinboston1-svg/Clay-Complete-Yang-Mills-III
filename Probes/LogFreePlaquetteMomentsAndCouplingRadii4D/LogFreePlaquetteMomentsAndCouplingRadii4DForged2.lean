/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D

/-!
# Forged Negative Control 2 (`LFPM1b`):
Weakening `∀ u, s u ≤ s 1` to `∀ u, s u ≤ s 1 + 4` in `plaqDeficit_moments_of_const_exp_bound`
must be refused. Countermodel: `s := -charPlaq SU2Group su2FundRep`, where `s 1 - s u ≤ 0` so
`exp(θ β (s 1 - s u)) ≤ 1`, yet at `k = 2` `(s 1 - s u)^2` scales as `O(1)` rather than `O(β⁻²)`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D

theorem forged2_flipped_sign_action
    (s : SU2Group → ℝ) (hs : Continuous s) (hs_bad : ∀ u : SU2Group, s u ≤ s 1 + 4)
    (p : Plaquette4D (cube4 4))
    (hexp : ymExpect4D SU2Group s 1 (cube4 4)
      (fun U ↦ Real.exp ((1 : ℝ) * (1 : ℝ) * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ 1) :
    ymExpect4D SU2Group s 1 (cube4 4) (fun U ↦ (s 1 - s (plaquetteHolonomy4D U p)) ^ 2) ≤
      (1 : ℝ) * (1 / ((1 : ℝ) * (1 : ℝ))) ^ 2 * ((2 : ℕ).factorial : ℝ) :=
  @plaqDeficit_moments_of_const_exp_bound SU2Group inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (cube4 4) inferInstance s hs hs_bad 1 1 1 zero_lt_one zero_lt_one p hexp 2

end Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4DForged2
