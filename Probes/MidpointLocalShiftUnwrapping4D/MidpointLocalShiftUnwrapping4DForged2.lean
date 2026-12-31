/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MidpointLocalShiftUnwrapping4D

/-!
# Forged Control 2: Sublevel `swapDefect4D ≤ 1 / 75` Bent to `≤ 5` in `MLSU5a`

Countermodel: when `swapDefect4D = 5`, `16 * exp 5 > 2374 > 32`, violating `≤ 32 * L ^ 4 * δ`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Klitys
open Aperanton.MidpointLocalShiftUnwrapping4D

example {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hsub_bad : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (2 + 1) ≤ 5)
    (hcov : -ymCov4D SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 (2 + 1) (spaceSides 2))
        (midpointPlaqSum SU2Group (charPlaq SU2Group su2FundRep) 2 two_pos)
        (swapInner (charPlaq SU2Group su2FundRep) β (spaceSides 2) 2) ≤ δ) :
    defectSlope (G := SU2Group) (charPlaq SU2Group su2FundRep) β (2 + 1) ≤
      32 * ((2 + 1 : ℕ) : ℝ) ^ 4 * δ :=
  @defectSlope_le_of_sublevel_midpoint_cov SU2Group inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    β hβ 2 two_pos hsub_bad δ hδ hcov
