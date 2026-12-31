/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientTwoBridgeCorrelator4D

/-!
# Control `Forged4` for `Aperanton.QuotientTwoBridgeCorrelator4D`

Bends the non-wrapping box-containment hypothesis `L + 2 ≤ M` in
`plaq_touches_relBoxLink_iff_relBoxPlaq` to `hM_bad : L ≤ M` (false at `L = M`, where `x + 1`
wraps from `M - 1` back into `0 < · < L`). Lean must refuse `hM_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientTwoBridgeCorrelator4DForged4

open Aperanton Aperanton.ClayMillenniumSpec4D Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe
open Aperanton.QuotientTwoBridgeCorrelator4D

theorem forged4_plaq_touches_relBox_without_margin
    (M L : ℕ) (hL : 2 ≤ L) (hM_bad : L ≤ M)
    (z₀ : Site4D (cube4 M)) (p : Plaquette4D (cube4 M)) :
    (∃ i : Fin 4, relBoxLinkPred M L z₀ (plaqEdgeLink p i)) ↔
      relBoxPlaqPred M L z₀ p :=
  @plaq_touches_relBoxLink_iff_relBoxPlaq M L hL hM_bad z₀ p

end Aperanton.QuotientTwoBridgeCorrelator4DForged4
