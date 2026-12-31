/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# Forged control 1: `J1` with a schedule that tends to a finite point

`J1` asks `Tendsto β_sc atTop atTop` (the large-field bound `SCHF3b` needs a divergent schedule).
Here the schedule is given a limit at `1`.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4DForged1

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

noncomputable section

theorem forged_j1_schedule_limit_finite (N : ℕ) (hN : 2 ≤ N)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier (SUNGroup N) d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hβ_bad : Tendsto β_sc atTop (𝓝 1))
    (h : CoverSpanningCutSetLayer2AHyp (sunIsCompactConnectedSimpleLieGroup N hN) F_sc
      ℓ_conf M₁ K β_sc) :
    CoverSubExpMGFLayer2AHyp (sunIsCompactConnectedSimpleLieGroup N hN) F_sc ℓ_conf M₁ K β_sc :=
  coverSubExpMGFLayer2AHyp_of_spanningCutSet _ F_sc hβ_bad h

end

end Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4DForged1
