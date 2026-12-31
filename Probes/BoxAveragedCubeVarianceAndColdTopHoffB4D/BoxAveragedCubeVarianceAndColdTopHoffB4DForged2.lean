/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

/-!
# Forged Control 2: `Q.Nonempty` Dropped in `BACV1b`

Countermodel: for `Q = ∅`, `boxAveragedCubeField s ∅ ≡ 0`, whereas `fieldMean` at `β = 1` on `SU(2)`
is strictly positive (`≠ 0`).

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged2

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

theorem forged_empty_box_mean_eq_fieldMean
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    (Q : Finset (Site4D (cube4 4))) (h_bent : Q.card ≤ 256) :
    ymExpect4D SU2Group s β (cube4 4) (boxAveragedCubeField s Q) =
      fieldMean s β (cube4 4) (plaqCubeCellField s) :=
  @ymExpect4D_boxAveragedCubeField_eq_fieldMean SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (cube4 4) inferInstance s hs β Q h_bent

end Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged2
