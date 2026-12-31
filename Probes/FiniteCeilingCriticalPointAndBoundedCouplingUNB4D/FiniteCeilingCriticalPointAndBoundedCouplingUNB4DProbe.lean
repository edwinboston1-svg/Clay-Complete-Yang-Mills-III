/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-!
# Positive Probe for `Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`

Exercises every exported theorem (`FCCP1a`–`FCCP4b`).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4DProbe

open Filter Set Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

noncomputable section

theorem p1_strict_double_and_step_witness
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    (1 / 75 : ℝ) ≤ swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 * N)) N ∧
    lastColdOf G L N < lastColdOf G L (2 * N) ∧
    (∃ c : ℝ,
      lastColdOf G L N ≤ c ∧
      c ≤ lastColdOf G L (2 * N) ∧
      swapDefect4D G L.carrier.wilsonPlaq c N ≤ 1 / 75 ∧
      0 < defectSlope L.carrier.wilsonPlaq c N ∧
      1 / (2400 * defectSlope L.carrier.wilsonPlaq c N) <
        lastColdOf G L (2 * N) - lastColdOf G L N) :=
  ⟨one_div_seventy_five_le_at_lastColdOf_double G L hN,
    lastColdOf_lt_double G L hN,
    exists_sublevel_slope_gt_inv_step G L hN⟩

theorem p2_compact_ceiling_iff_and_exp_envelope
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ Real.exp β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_continuous_envelope_linear_slopes G L hM Real.continuous_exp hslope

end

end Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4DProbe
