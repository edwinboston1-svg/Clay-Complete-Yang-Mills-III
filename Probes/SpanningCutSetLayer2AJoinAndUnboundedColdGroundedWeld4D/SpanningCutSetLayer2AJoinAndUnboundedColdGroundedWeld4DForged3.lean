/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# Forged control 3: `U1` with cold boxes at `1 / 40` in the place of `(UNB)`

`U1` asks `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`: above every bound a coupling and
a side at which the swap defect is at most `1 / 80`. Here the same shape is given at `1 / 40`: a
hypothesis on the lattice measure, bent.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

noncomputable section

theorem forged_u1_unb_bar_weakened (N : ℕ) (hN : 2 ≤ N)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hU_bad : ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ L_side : ℕ, 0 < L_side ∧
      swapDefect4D (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq
        β L_side ≤ 1 / 40)
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp (sunIsCompactConnectedSimpleLieGroup N hN)
        (FaithfulGaugeCarrier.ofSimpleLieGroup (sunIsCompactConnectedSimpleLieGroup N hN)
          (sunFaithfulGaugeCarrier N hN).faithful)
        ℓ_conf M₀ K
        (dyadicLastColdSchedule (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN) M₀)) :
    Nonempty (GroundedYangMills4D (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN)) :=
  groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A
    (sunIsCompactConnectedSimpleLieGroup N hN) (sunFaithfulGaugeCarrier N hN).faithful hℓ hU_bad
    hlayer2A

end

end Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4DForged3
