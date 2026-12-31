/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

/-!
# Control 1 of `KlineBlockStepToGradedKPDressedEntrance4D`

Weakens `0 < ε` to `0 ≤ ε` in `klineSmallFieldEvent4D_meas_pos_and_neg_empty` (`Ω_sf(0)` is the
null single-orbit flat connection manifold on non-discrete `SUNGroup 2`).
-/

set_option autoImplicit false

namespace Aperanton.KlineBlockStepToGradedKPDressedEntrance4DForged1

open Aperanton.LatticeGaugeModel4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

theorem forged1 {ε : ℝ} (hε_bad : 0 ≤ ε) :
    0 < ((linkHaar4D (SUNGroup 2) (boxFull4D 1))
      (klineSmallFieldEvent4D (SUNGroup 2) (sunFundRep 2) ε)).toReal :=
  ((klineSmallFieldEvent4D_meas_pos_and_neg_empty (SUNGroup 2) (sunFundRep 2)
    (boxFull4D 1)).1 hε_bad).2.1

end Aperanton.KlineBlockStepToGradedKPDressedEntrance4DForged1
