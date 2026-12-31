/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

-- Forged2: bends `30 ≤ β` to `0 < β` in `su2_postBulk_negTrace_exp_le_and_so3_blind_foil`
-- (at strong coupling `β → 0⁺`, `{charPlaq U_p ≤ 0}` has probability `1 / 2 > exp(-10)`).

set_option autoImplicit false

namespace Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
open Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

theorem forged2 {β : ℝ} (hβ_bad : 0 < β) :
    wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D 2)
      {U | charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (0, plane01_4D)) ≤ 0} ≤
      Real.exp (-10) :=
  (su2_postBulk_negTrace_exp_le_and_so3_blind_foil.2.2.2.2 (N := boxFull4D 2) (0, plane01_4D)
    (m₁ := 2) (m₂ := 2) rfl (le_refl 2) rfl (le_refl 2)
    2 (Fin.ne_of_val_ne (Nat.succ_ne_zero 1))
    (Fin.ne_of_val_ne (Nat.succ_ne_succ_iff.mpr (Nat.succ_ne_zero 0)))
    (Nat.le_add_left 2 2) hβ_bad).2

end Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4DForged2
