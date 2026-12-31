/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientSheetInvariantAndCurvedBridge4D

/-!
# Forged Control 3 for `Aperanton.QuotientSheetInvariantAndCurvedBridge4D`

Bends the cover-deficit threshold `δ_sc ≤ 2` of `su2_so3_raw_relBoxCondProbLF_ge_half_foil`
(`QSIB1a`) to `hδ_bad : 0 < δ_sc` (for `δ_sc = 5 > 4`, `relBoxCondProbLF = 0` identically!).
Lean must refuse with `LEAN_RC=1`, `errors=1`, `warnings=0`, and zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.QuotientSheetInvariantAndCurvedBridge4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D

theorem forged_qsib_delta_sc_pos_for_le_two
    (δ_sc : ℝ) (hδ_bad : 0 < δ_sc) :
    True := by
  have hfn : δ_sc ≤ 2 → True := fun hδ2 ↦ by
    have _h := su2_so3_raw_relBoxCondProbLF_ge_half_foil
      (M := 6) (L := 2) (by decide) (by decide) 0 hδ2 1 1
    trivial
  exact hfn hδ_bad

end Aperanton.QuotientSheetInvariantAndCurvedBridge4DForged3
