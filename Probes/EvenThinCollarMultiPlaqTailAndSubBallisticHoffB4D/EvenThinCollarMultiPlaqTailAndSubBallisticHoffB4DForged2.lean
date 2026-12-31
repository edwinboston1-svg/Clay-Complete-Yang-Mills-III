/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

/-!
# Forged Control 2: Threshold `δ_col ≤ 4` Bent to `4 < δ_col` in `ETCM4b`

Countermodel: at `δ_col = 5 > 4`, every plaquette deficit `= 4 < 5`, so `su2EvenCollarCutoffFoil4D`
belongs to `evenThinCollarGoodEvent4D su2FaithfulCarrierETCM 5 M r`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DForged2

open Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

theorem forged_large_threshold_refusal
    {M r : ℕ} [NeZero M] (hr1 : 1 ≤ r) (hM : 4 * r + 5 ≤ M)
    {δ_col : ℝ} (hδ_bent : 4 < δ_col) :
    su2EvenCollarCutoffFoil4D M r ∉
      evenThinCollarGoodEvent4D su2FaithfulCarrierETCM δ_col M r :=
  (su2EvenCollarCutoffFoil_refused_by_evenThinCollar hr1 hM).2.2 hδ_bent

end Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DForged2
