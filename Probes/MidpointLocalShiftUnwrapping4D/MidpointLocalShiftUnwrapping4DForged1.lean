/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MidpointLocalShiftUnwrapping4D

/-!
# Forged Control 1: Sign `-16` Bent to `+16` in `MLSU4`

Countermodel: at small `β > 0` on `SU2Group`, `defectSlope ≠ 0`, so flipping `-16` to `16` is
false.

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

example {β : ℝ} (hβ : 0 ≤ β) :
    defectSlope (G := SU2Group) (charPlaq SU2Group su2FundRep) β (2 + 1) =
      16 * ((2 + 1 : ℕ) : ℝ) ^ 4 *
        Real.exp (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (2 + 1)) *
        ymCov4D SU2Group (charPlaq SU2Group su2FundRep) β
          (cons4 (2 + 1) (spaceSides 2))
          (midpointPlaqSum SU2Group (charPlaq SU2Group su2FundRep) 2 two_pos)
          (swapInner (charPlaq SU2Group su2FundRep) β (spaceSides 2) 2) :=
  defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint SU2Group
    (s := charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    (β := β) hβ (m := 2) two_pos
