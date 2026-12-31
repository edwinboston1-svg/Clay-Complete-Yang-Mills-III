/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-!
# Forged control 2 for `Aperanton.QuotientCurvedCollarAndDuhamelClosure4D`

Bends the lattice-measure coupling hypothesis `1 ≤ β` in
`evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le` (`QCCD2b`) to `0 ≤ β` (where the `β⁻¹`
factor inside `s_tamed` and `1 / √β` Haar small-ball radius fail); must be rejected by the Lean 4
kernel (`errors=1`, `warnings=0`).
-/

set_option autoImplicit false

namespace Aperanton.QuotientCurvedCollarAndDuhamelClosure4DForged2

open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-- Forged: supplies `hβ_bad : 0 ≤ β` where `1 ≤ β` is required in
    `evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le`. -/
theorem forged_subthreshold_beta_tamed_chessboard
    (hfin : Finite sun2ToSO3Carrier.ker)
    (hcont : Continuous sun2ToSO3Carrier)
    (hsurj : Function.Surjective sun2ToSO3Carrier)
    (hcent : sun2ToSO3Carrier.ker ≤ Subgroup.center (SUNGroup 2))
    (β : ℝ) (hβ_bad : 0 ≤ β) :
    True := by
  let _ : Fintype sun2ToSO3Carrier.ker := Fintype.ofFinite _
  obtain ⟨_C_tamed, _, hmain⟩ :=
    evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le
      (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Carrier hcont hsurj hcent
  obtain ⟨_δ_eff, _, hbd, _⟩ := hmain (δ_sc := 1) (δ_lift := 1) one_pos one_pos
  have _h := hbd 3 2 0 (β := β) (α := 1) hβ_bad zero_le_one
  trivial

end Aperanton.QuotientCurvedCollarAndDuhamelClosure4DForged2
