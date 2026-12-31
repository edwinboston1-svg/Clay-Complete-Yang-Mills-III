/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSmallFieldTwoLoopSubgridMatchDischarge4D

/-!
# Forged Control for Small-Field Two-Loop Subgrid Match Discharge

Tests `forged_unalignedCoarseRounding_claims_tendsto_zero`, which claims the unaligned
single-logarithmic-depth coarse-rounding residual converges to zero under the two-loop matching
weight; the forged claim is rejected by the kernel.
-/

set_option autoImplicit false

namespace Aperanton.UVSmallFieldTwoLoopSubgridMatchForged1

open Filter Set Topology
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.UVSmallFieldTwoLoopSubgridMatchDischarge4D

/-- FORGED CONTROL: Claims the unaligned single-`logSubgridDepth` coarse-rounding residual tends to
    `0` as `r → 0+`, contradicting `unalignedCoarseRounding_singleLogDepth_pos_floor_foil`. -/
theorem forged_unalignedCoarseRounding_claims_tendsto_zero :
    Tendsto
      (fun r : ℝ ↦
        let s₁ := movingOctaveSel 1 1 (logSubgridDepth r) r
        let a₁ := twoLoopSpacing 1 1 s₁
        twoLoopMatchWeight (51 / 121) 1 r *
          |twoLoopModelRadial 1 (51 / 121) 1 (r + a₁ / 2) -
            twoLoopModelRadial 1 (51 / 121) 1 r|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
  (unalignedCoarseRounding_singleLogDepth_pos_floor_foil one_pos Nat.one_pos one_pos
    (by norm_num : (0 : ℝ) ≤ 51 / 121) one_pos).2.2

end Aperanton.UVSmallFieldTwoLoopSubgridMatchForged1
