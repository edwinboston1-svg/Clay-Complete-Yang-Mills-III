/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-!
# Forged control 1 for `Aperanton.QuotientCurvedCollarAndDuhamelClosure4D`

Bends the trivial-kernel hypothesis `∀ z : π_G.ker, z = 1` in
`piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero` (`QCCD1a`) on `SU(2) → SO(3)` to the tautology
`(1 : sun2ToSO3Group.ker) = 1`; must be rejected by the Lean 4 kernel (`errors=1`, `warnings=0`).
-/

set_option autoImplicit false

namespace Aperanton.QuotientCurvedCollarAndDuhamelClosure4DForged1

open MeasureTheory
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-- Forged: replaces `∀ z : sun2ToSO3Group.ker, z = 1` by `(1 : sun2ToSO3Group.ker) = 1` in
    `piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero`. -/
theorem forged_nontrivial_kernel_bridgeI
    (hfin : Finite sun2ToSO3Group.ker)
    (hcont : Continuous sun2ToSO3Group)
    (hhaar : Measure.map sun2ToSO3Group (probHaar (SUNGroup 2)) = probHaar (SONGroup 3))
    (hker_bad : (1 : sun2ToSO3Group.ker) = 1) :
    True := by
  let _ : Fintype sun2ToSO3Group.ker := Fintype.ofFinite _
  have _h := piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
    sun2ToSO3Group hcont hhaar hker_bad
  trivial

end Aperanton.QuotientCurvedCollarAndDuhamelClosure4DForged1
