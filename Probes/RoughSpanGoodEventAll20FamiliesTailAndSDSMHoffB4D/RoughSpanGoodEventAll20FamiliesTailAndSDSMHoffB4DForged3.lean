/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

/-!
# Forged Control 3: `1 ≤ R` Bent to `R = 0` in `RSGT1d`

Countermodel: at `R = 0`, `R < torusInfDist` is `0 < 0` (`False`), whereas `2 * R = 0` allows a
single rough site at `z`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

theorem forged_zero_radius_span_subset
    (s : SU2Group → ℝ) (δ₀ : ℝ) {M R : ℕ} [NeZero M] (hR_bent : R = 0)
    (z : Site4D (cube4 M)) :
    (roughSpanGoodEvent s δ₀ M z R)ᶜ ⊆ (cubeSpanGoodEvent4D s δ₀ M z R)ᶜ :=
  @roughSpanGoodEvent_compl_subset_cubeSpanGoodEvent4D_compl SU2Group inferInstance
    s δ₀ M R inferInstance hR_bent z

end Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DForged3
