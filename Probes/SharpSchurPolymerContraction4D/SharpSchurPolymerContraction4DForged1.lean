/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpSchurPolymerContraction4D

/-!
# Negative Forgery 1 for `Aperanton.SharpSchurPolymerContraction4D`

Refuses weakened lattice defect hypothesis `swapDefect4D ≤ 1` where `≤ 1 / 80` is required.
-/

set_option autoImplicit false

namespace Aperanton.SharpSchurPolymerContraction4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.SharpSchurPolymerContraction4D

theorem forged1_weakened_cold_bar_su3
    (h3 : 2 ≤ 3)
    {β_target : ℝ}
    (hβt : betaUVFloor (SUNGroup 3) (sunIsCompactConnectedSimpleLieGroup 3 h3) ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hbar_bad :
      swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).wilsonPlaq β N ≤ 1) :
    cubicDefect (SUNGroup 3) (sunFaithfulGaugeCarrier 3 h3).rep β (8 * N) ≤ 1 / 120 :=
  (simplyConnected_faithful_cubic_and_schurBall_weld (SUNGroup 3)
    (sunIsCompactConnectedSimpleLieGroup 3 h3)
    (sunFaithfulGaugeCarrier 3 h3) hβt M₀ hβ hN hbar_bad).2.1

end Aperanton.SharpSchurPolymerContraction4DForged1
