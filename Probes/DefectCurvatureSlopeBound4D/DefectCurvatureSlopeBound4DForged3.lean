/-
Control 3 of the module DefectCurvatureSlopeBound4D
(the Clay-synthesis page, section 9AC). 2026-11-29.
The ratio is bent: the hypothesis handed to CV2 has K ^ 2 in the place of K ^ 2 / 2.
Expected: exactly one error.
-/
import Aperanton.DefectCurvatureSlopeBound4D

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSlopeBound4DForged3

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys Aperanton.DefectCurvatureSlopeBound4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

theorem forged3 {N : ℕ} (hN : 0 < N) {β K : ℝ} (hK : 0 < K) (hKβ : 2 / K < β)
    (hcurv : ∀ b ∈ Icc (β - 2 / K) β, defectCurvature L.carrier.wilsonPlaq b N ≤
      K ^ 2 * swapDefect4D G L.carrier.wilsonPlaq β N) :
    defectSlope L.carrier.wilsonPlaq β N ≤ K * swapDefect4D G L.carrier.wilsonPlaq β N :=
  defectSlope_le_ratio_of_curvature G L hN hK hKβ hcurv

end Aperanton.DefectCurvatureSlopeBound4DForged3
