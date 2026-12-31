/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

/-!
# Forged Control 1: Torus Fit `4 * r + 5 ≤ M` Bent to `2 * r ≤ M` in `ETCM1a`

Countermodel: on `M = 4, r = 2` (`2 * r = 4 ≤ M < 13 = 4 * r + 5`), `2 * v_i` wraps modulo `4` so
`evenThinCollarPlaq4D` is non-injective.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DForged1

open Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

theorem forged_wrapped_evenThinCollar_card {M r : ℕ} [NeZero M] (h_bent : 2 * r ≤ M) :
    (evenThinCollarPlaqSet4D M r).card = r ^ 3 :=
  card_evenThinCollarPlaqSet4D h_bent

end Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DForged1
