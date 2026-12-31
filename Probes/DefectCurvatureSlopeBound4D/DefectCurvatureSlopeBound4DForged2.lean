/-
Control 2 of the module DefectCurvatureSlopeBound4D
(the Clay-synthesis page, section 9AC). 2026-11-29.
The window is bent: the bound of the curvature handed to CV1 is known at the one coupling β only.
Expected: exactly one error.
-/
import Aperanton.DefectCurvatureSlopeBound4D

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSlopeBound4DForged2

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys Aperanton.DefectCurvatureSlopeBound4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

theorem forged2 {N : ℕ} (hN : 0 < N) {β h M : ℝ} (hh : 0 < h) (hhβ : h < β)
    (hcurv : defectCurvature L.carrier.wilsonPlaq β N ≤ M) :
    defectSlope L.carrier.wilsonPlaq β N ≤
      swapDefect4D G L.carrier.wilsonPlaq β N / h + M * h / 2 :=
  defectSlope_le_of_curvature_window G L hN hh hhβ hcurv

end Aperanton.DefectCurvatureSlopeBound4DForged2
