/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LogSlopeCouplingWindowUnboundedCold4D

/-!
# Forged control 3: `L1` with the slope bound asked only where the box is HOT

`unboundedCold_of_log_slope` asks the slope bound where the swap defect is at most `a'`. Here it
is asked only where the defect is at least `a'`: a bent hypothesis on `swapDefect4D`.
-/
set_option autoImplicit false

namespace Aperanton.LogSlopeCouplingWindowUnboundedCold4DForged3

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.LogSlopeCouplingWindowUnboundedCold4D

noncomputable section

theorem forged3_unb_from_a_slope_bound_on_hot_boxes
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {a a' c : ℝ}
    (ha : 0 < a) (haa : a < a') (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a) (hc : 0 < c)
    (hslope_bad : ∀ (k : ℕ) (β : ℝ), lastColdAt G L a (2 ^ k * M) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) →
      a' ≤ swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        c * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_log_slope G L (M := M) (a := a) (a' := a') (c := c) hM ha haa ha' h68 hc
    hslope_bad

end

end Aperanton.LogSlopeCouplingWindowUnboundedCold4DForged3
