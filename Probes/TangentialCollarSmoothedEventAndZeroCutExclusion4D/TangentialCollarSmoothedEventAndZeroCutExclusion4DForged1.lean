/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

/-!
# Forged Control 1: `δ_col ≤ 4` Bent to `4 < δ_col` in `TCSE4`

Countermodel: at `δ_col = 5 > 4`, `smoothedTangentialCollarDeficit4D = 4 < 5`, so
`su2LandauCollarFoil4D` belongs to `smoothedTangentialCollarGoodEvent4D` rather than being excluded.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

theorem forged_large_threshold_refuses_foil
    {M r : ℕ} [NeZero M] (hr : 1 ≤ r) (hfit : 4 * r + 3 ≤ M)
    {δ_col : ℝ} (hδ_bent : 4 < δ_col) :
    (∀ e : Link4D (cube4 M), 2 * r + 3 ≤ torusInfDist M 0 e.1 →
      collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M) e = 1) ∧
    smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) M r
      (su2LandauCollarFoil4D M) = 4 ∧
    smoothedTangentialCollarDeficit4D (charPlaq SU2Group su2FundRep) M r
      (collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M)) = 4 ∧
    su2LandauCollarFoil4D M ∉
      smoothedTangentialCollarGoodEvent4D (charPlaq SU2Group su2FundRep) δ_col M r ∧
    collarCutoffConfig4D M (2 * r) 0 (su2LandauCollarFoil4D M) ∉
      smoothedTangentialCollarGoodEvent4D (charPlaq SU2Group su2FundRep) δ_col M r :=
  @su2LandauCollarFoil_cutoff_refused_by_tangentialCollar M r inferInstance hr hfit δ_col hδ_bent

end Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DForged1
