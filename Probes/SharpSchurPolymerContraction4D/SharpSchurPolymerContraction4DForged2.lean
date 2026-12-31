/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpSchurPolymerContraction4D

/-!
# Negative Forgery 2 for `Aperanton.SharpSchurPolymerContraction4D`

Refuses passing `SONGroup 3` (`SO(3)`) where `[SimplyConnectedSpace G]` is required.
-/

set_option autoImplicit false

namespace Aperanton.SharpSchurPolymerContraction4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.SharpSchurPolymerContraction4D

theorem forged2_so3_not_simplyConnected
    {d : ℕ} (F : FaithfulGaugeCarrier (SONGroup 3) d)
    {β_target : ℝ} (hβt : betaUVFloor (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hbar : swapDefect4D (SONGroup 3) F.wilsonPlaq β N ≤ 1 / 80) :
    cubicDefect (SONGroup 3) F.rep β (8 * N) ≤ 1 / 120 :=
  (simplyConnected_faithful_cubic_and_schurBall_weld (SONGroup 3)
    so3IsCompactConnectedSimpleLieGroup F hβt M₀ hβ hN hbar).2.1

end Aperanton.SharpSchurPolymerContraction4DForged2
