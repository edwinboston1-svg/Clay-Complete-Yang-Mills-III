/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

/-!
# Forged Control 4: `0 < δ_col` Bent to `δ_col ≤ 0` in `TCSE3a`

Countermodel: at `δ_col = -1 < 0`, `E = ∅`, so the left-hand side is `1` while the right-hand side
`ymExpect4D (deficit) / (-1) ≤ 0`, violating `1 ≤ 0`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

theorem forged_neg_delta_markov_compl
    {s : SU2Group → ℝ} (hs : Continuous s) (hs_le : ∀ g : SU2Group, s g ≤ s 1)
    (β : ℝ) {δ_col : ℝ} (hδ_bent : δ_col ≤ 0)
    {M r : ℕ} [NeZero M] (hfit : 4 * r + 3 ≤ M) :
    ymExpect4D SU2Group s β (cube4 M)
        ((smoothedTangentialCollarGoodEvent4D s δ_col M r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
      ymExpect4D SU2Group s β (cube4 M) (smoothedTangentialCollarDeficit4D s M r) / δ_col :=
  @smoothedTangentialCollar_markov_compl_le SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    s hs hs_le β δ_col hδ_bent M r inferInstance hfit

end Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DForged4
