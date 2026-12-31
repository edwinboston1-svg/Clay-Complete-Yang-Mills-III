import Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

set_option autoImplicit false

namespace Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4DForged1

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Klitys
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

-- Forged1: the slope bound is given on the `1 / 80` sublevel only, where
-- `unboundedCold_of_continuous_linear_slopes` asks it on the `1 / 75` sublevel.
theorem forged1 (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    (hslope_bad : ∀ (k : ℕ) (β : ℝ), lastColdOf G L₀ (2 ^ k * 1) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * 1) ≤ 1 / 80 →
      defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * 1) ≤ Real.exp β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
  @unboundedCold_of_continuous_linear_slopes G _ _ _ _ _ _ _ _ L₀ 1 Nat.one_pos
    Real.exp Real.continuous_exp hslope_bad

end Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4DForged1
