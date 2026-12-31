/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

/-!
# Forged Control 1: `2 ≤ F.pi1Order` Weakened to `1 ≤ F.pi1Order` in `NTCB1`

Weakens `2 ≤ F.pi1Order` to `1 ≤ F.pi1Order` in `NTCB1`
(`card_quotientTag20_eq_ten_and_iff_pi1Order_ge_two`). Refuted by the compiled countermodel
`F = .suSC 1 le_rfl` (`SU(2)`) in `k3_compiled_countermodels_for_all_four_controls.1`.
Must fail with `errors=1` (application type mismatch at `hquot`).
-/

set_option autoImplicit false

namespace Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4DForged1

open Aperanton Aperanton.CompactSimpleGaugeData4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

theorem forged_pi1Order_ge_one_in_place_of_ge_two
    (F : CompactSimpleGaugeFamily) (hquot : 1 ≤ F.pi1Order) :
    isQuotientTag20 F.tag = true :=
  (card_quotientTag20_eq_ten_and_iff_pi1Order_ge_two.2.2 F).mpr hquot

end Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4DForged1
