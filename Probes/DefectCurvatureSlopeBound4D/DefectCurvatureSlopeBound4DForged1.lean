/-
Control 1 of the module DefectCurvatureSlopeBound4D
(the Clay-synthesis page, section 9AC). 2026-11-29.
The bar of the swap defect is bent: the hypothesis handed to CV3 asks the curvature ratio only where
the defect is at most 1/80; the sublevel of the kernel is 1/75.
Expected: exactly one error.
-/
import Aperanton.DefectCurvatureSlopeBound4D

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSlopeBound4DForged1

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys Aperanton.DefectCurvatureSlopeBound4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

theorem forged1 {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hc₀ : 2 / (75 * c) < lastColdOf G L M)
    (hcurv : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 80 →
      ∀ b ∈ Icc (β - 2 / (75 * c * ((k : ℝ) + 1))) β,
        defectCurvature L.carrier.wilsonPlaq b (2 ^ k * M) ≤
          (75 * c * ((k : ℝ) + 1)) ^ 2 / 2 *
            swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_curvature_ratio G L hM hc hc₀ hcurv

end Aperanton.DefectCurvatureSlopeBound4DForged1
