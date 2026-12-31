/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MidpointLocalShiftUnwrapping4D

/-!
# Positive Probe (`MLSU1`–`MLSU6`) for `Aperanton.MidpointLocalShiftUnwrapping4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.MidpointLocalShiftUnwrapping4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.LocalShiftUnwrapping4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Klitys
open Aperanton.MidpointLocalShiftUnwrapping4D

/-- `MLSU1`: Interior plaquette sum on `firstBlock` equals lower-half plaquette sum on
    `SU2Group`. -/
theorem mlsu1_su2_probe (V : Link4D (cons4 (2 * (2 + 1)) (spaceSides 2)) → SU2Group) :
    sitePlaqSum SU2Group (charPlaq SU2Group su2FundRep)
      (consSite4D (timeOf 2 (midpointFin 2 two_pos).castSucc) 0)
      (firstBlock SU2Group (spaceSides 2) 2 V) =
    sitePlaqSum SU2Group (charPlaq SU2Group su2FundRep)
      (consSite4D (timeLo 2 (midpointFin 2 two_pos).castSucc) 0) V :=
  sitePlaqSum_firstBlock_eq SU2Group (charPlaq SU2Group su2FundRep)
    (spaceSides 2) 2 (midpointFin 2 two_pos) 0 V

/-- `MLSU2`: Boundary locality of `swapInner` on `SU2Group`. -/
theorem mlsu2_su2_probe (β : ℝ) {x₁ x₂ : Block SU2Group (spaceSides 2) 2}
    (hb0 : bS x₁ 0 = bS x₂ 0) (hbm : bS x₁ (Fin.last 2) = bS x₂ (Fin.last 2))
    (hbC : bC x₁ = bC x₂) :
    swapInner (charPlaq SU2Group su2FundRep) β (spaceSides 2) 2
      (selfEquiv SU2Group (spaceSides 2) 2 x₁) =
    swapInner (charPlaq SU2Group su2FundRep) β (spaceSides 2) 2
      (selfEquiv SU2Group (spaceSides 2) 2 x₂) :=
  swapInner_congr_boundary SU2Group (charPlaq SU2Group su2FundRep) β
    (spaceSides 2) 2 hb0 hbm hbC

/-- `MLSU3`, `MLSU4` & `MLSU6`: Single-box `defectSlope` identity and `β = 0` sanity control. -/
theorem mlsu4_mlsu6_su2_probe {β : ℝ} (hβ : 0 ≤ β) :
    defectSlope (G := SU2Group) (charPlaq SU2Group su2FundRep) β (2 + 1) =
      -16 * ((2 + 1 : ℕ) : ℝ) ^ 4 *
        Real.exp (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (2 + 1)) *
        ymCov4D SU2Group (charPlaq SU2Group su2FundRep) β
          (cons4 (2 + 1) (spaceSides 2))
          (midpointPlaqSum SU2Group (charPlaq SU2Group su2FundRep) 2 two_pos)
          (swapInner (charPlaq SU2Group su2FundRep) β (spaceSides 2) 2) ∧
    ymCov4D SU2Group (charPlaq SU2Group su2FundRep) 0
      (cons4 (2 + 1) (spaceSides 2))
      (midpointPlaqSum SU2Group (charPlaq SU2Group su2FundRep) 2 two_pos)
      (swapInner (charPlaq SU2Group su2FundRep) 0 (spaceSides 2) 2) = 0 :=
  ⟨defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint SU2Group
      (continuous_charPlaq SU2Group su2FundRep) hβ two_pos,
   ymCov4D_midpoint_swapInner_beta_zero SU2Group
      (continuous_charPlaq SU2Group su2FundRep) two_pos⟩

/-- `MLSU5`: Direct checks of `MLSU5a` and `MLSU5b` `(UNB)` bridge on `SU2Group`. -/
abbrev mlsu5a_check := @defectSlope_le_of_sublevel_midpoint_cov SU2Group
abbrev mlsu5b_check := @unboundedCold_of_continuous_midpoint_swapInner_cov SU2Group

end Aperanton.MidpointLocalShiftUnwrapping4DProbe
