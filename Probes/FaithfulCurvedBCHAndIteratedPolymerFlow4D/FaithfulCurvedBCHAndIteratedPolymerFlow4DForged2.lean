/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

/-!
# Negative Forgery 2 for `Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D`

Refuses `SimplyConnectedSpace (faithfulRange F)` on `SONGroup 3` (`SO(3)`).
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4DForged2

open Aperanton Aperanton.AllCompactSimpleLieGroups
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

theorem forged2_so3_faithfulRange_simplyConnected
    {d : ℕ} (F : FaithfulGaugeCarrier (SONGroup 3) d) :
    SimplyConnectedSpace (faithfulRange F) :=
  (faithfulRange_haar_and_swapDefect_eq F).2.2.1 inferInstance

end Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4DForged2
