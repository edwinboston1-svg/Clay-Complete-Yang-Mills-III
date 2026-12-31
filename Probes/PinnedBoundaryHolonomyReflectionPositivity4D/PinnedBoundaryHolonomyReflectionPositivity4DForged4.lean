/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

/-!
# Forged Negative Control 4 (`PBHR4b`):
Weakening exact center-blindness `∀ u, s (z⁻¹ * u) = s u` to `∀ u, s (z⁻¹ * u) ≤ s u + 4` in
`pinnedHolonomyZ4D_eq_of_blind` must be refused. Countermodel: `G = SU2Group`, `z = su2NegOne`,
`s = charPlaq SU2Group su2FundRep`, `β = 0`, `β_pin = 1`, where `s(-u) = -s(u) ≤ s(u) + 4`
everywhere, yet `Z_pin(-I) = Z_pin(I)` fails whenever the single-link Bessel integral is nonzero.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

theorem forged4_nonblind_fundamental_action
    (β β_pin : ℝ)
    (h_bad : ∀ u : SU2Group,
      charPlaq SU2Group su2FundRep (su2NegOne⁻¹ * u) ≤
        charPlaq SU2Group su2FundRep u + 4) :
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4) su2NegOne =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin (fun _ ↦ 4) 1 :=
  pinnedHolonomyZ4D_eq_of_blind SU2Group (N := fun _ : Fin 4 ↦ 4)
    (charPlaq SU2Group su2FundRep) β β_pin (z := su2NegOne) h_bad

end Aperanton.PinnedBoundaryHolonomyReflectionPositivity4DForged4
