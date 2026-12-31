/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

/-!
# Forged Control 1 for `Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D`

Staked in `STAKE_WAVE9_CWMP.md`: relaxes the small-field chart radius bound
`‖x‖ ≤ r_jac` to `‖x‖ ≤ 7` in `CWMP1a` (`negLog_haarExpJacobian_midpoint_convex`) and
passes `hx` directly. Must fail with `errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4DForged1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

theorem forged1_haarExpJacobian_midpoint_with_relaxed_chart_radius
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_jac : ℝ, 0 < r_jac ∧
      r_jac ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      ∀ x y : EuclideanSpace ℝ
          (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
        ‖x‖ ≤ 7 → ‖y‖ ≤ r_jac →
        -Real.log (haarExpJacobian
            (chartToLie (carrierRange L) (isClosed_carrierRange L)
              ((1 / 2 : ℝ) • (x + y)))) ≤
          (-Real.log (haarExpJacobian
              (chartToLie (carrierRange L) (isClosed_carrierRange L) x)) +
            -Real.log (haarExpJacobian
              (chartToLie (carrierRange L) (isClosed_carrierRange L) y))) / 2 -
            (killingRatio L / 384) * ‖x - y‖ ^ 2 := by
  obtain ⟨r_jac, hr_pos, hr_le, hconv⟩ := negLog_haarExpJacobian_midpoint_convex L
  refine ⟨r_jac, hr_pos, hr_le, ?_⟩
  intro x y hx hy
  exact hconv x y hx hy

end Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4DForged1
