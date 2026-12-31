/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MidpointLocalShiftUnwrapping4D

/-!
# Forged Control 3: Bottom Boundary Equality `bS x₁ 0 = bS x₂ 0` Dropped in `MLSU2`

Countermodel: `swapWeight` explicitly reads slice `0` via `tempW`, so changing `bS x 0` at `β > 0`
alters `swapInner`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.MidpointLocalShiftUnwrapping4D

example (β : ℝ) {x₁ x₂ : Block SU2Group (spaceSides 2) 2}
    (hb1_bad : bS x₁ 1 = bS x₂ 1)
    (hbm : bS x₁ (Fin.last 2) = bS x₂ (Fin.last 2))
    (hbC : bC x₁ = bC x₂) :
    swapInner (charPlaq SU2Group su2FundRep) β (spaceSides 2) 2
      (selfEquiv SU2Group (spaceSides 2) 2 x₁) =
    swapInner (charPlaq SU2Group su2FundRep) β (spaceSides 2) 2
      (selfEquiv SU2Group (spaceSides 2) 2 x₂) :=
  swapInner_congr_boundary SU2Group (charPlaq SU2Group su2FundRep) β
    (spaceSides 2) 2 (x₁ := x₁) (x₂ := x₂) hb1_bad hbm hbC
