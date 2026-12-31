/-
Control 2 of the module SublevelSlopeOnFrequentSides4D
(the Clay-synthesis page, section 9AP). 2026-11-30.
The slope bound is handed at ONE side (there is a k) in the place of infinitely many sides.
Expected: exactly one error.
-/
import Aperanton.SublevelSlopeOnFrequentSides4D

set_option autoImplicit false

namespace Aperanton.SublevelSlopeOnFrequentSides4DForged2

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

theorem forged2 {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hone : ∃ k : ℕ, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ c) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_slope_frequently G L hM hc hone

end Aperanton.SublevelSlopeOnFrequentSides4DForged2
