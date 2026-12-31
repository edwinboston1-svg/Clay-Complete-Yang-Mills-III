/-
Control 1 of the module SublevelSlopeOnFrequentSides4D
(the Clay-synthesis page, section 9AP). 2026-11-30.
The bar of the swap defect is bent: the slope hypothesis handed to FS5 asks only where the defect is
at most 1/80; the sublevel of the kernel is 1/75.
Expected: exactly one error.
-/
import Aperanton.SublevelSlopeOnFrequentSides4D

set_option autoImplicit false

namespace Aperanton.SublevelSlopeOnFrequentSides4DForged1

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

theorem forged1 {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hfreq : ∃ᶠ k : ℕ in atTop, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 80 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ c) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_slope_frequently G L hM hc hfreq

end Aperanton.SublevelSlopeOnFrequentSides4DForged1
