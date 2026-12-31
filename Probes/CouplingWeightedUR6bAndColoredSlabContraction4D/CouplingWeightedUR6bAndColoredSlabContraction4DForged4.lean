import Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

set_option autoImplicit false

namespace Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4DForged4

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

-- Forged4: Weakens `0 < M` to `0 ≤ M` in `unboundedCold_of_continuous_linear_slopes` (`M = 0`).
theorem forged4 (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) (hM_bad : 0 ≤ (0 : ℕ))
    (hslope : ∀ (k : ℕ) (β : ℝ),
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L₀ (2 ^ k * 0) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * 0) ≤ 1 / 75 →
      Aperanton.Klitys.defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * 0) ≤
        Real.exp β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
  @unboundedCold_of_continuous_linear_slopes G _ _ _ _ _ _ _ _ L₀ 0 hM_bad
    Real.exp Real.continuous_exp hslope

end Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4DForged4
