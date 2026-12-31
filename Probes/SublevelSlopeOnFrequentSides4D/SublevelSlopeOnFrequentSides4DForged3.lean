/-
Control 3 of the module SublevelSlopeOnFrequentSides4D
(the Clay-synthesis page, section 9AP). 2026-11-30.
The divergence is handed for the sum over ALL doublings, while the slope is bounded on the set J only.
Expected: exactly one error.
-/
import Aperanton.SublevelSlopeOnFrequentSides4D

set_option autoImplicit false

namespace Aperanton.SublevelSlopeOnFrequentSides4DForged3

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys Aperanton.SublevelSlopeOnFrequentSides4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

theorem forged3 {M : ℕ} (hM : 0 < M) (J : Set ℕ) (K : ℕ → ℝ) (hK : ∀ k ∈ J, 0 < K k)
    (hslope : ∀ k ∈ J, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ K k)
    (hall : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, 1 / (1200 * K j)) atTop atTop) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_slopes_on G L hM J K hK hslope hall

end Aperanton.SublevelSlopeOnFrequentSides4DForged3
