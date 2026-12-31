/-
  OptionsForged139.lean -- G139 (the Clay spec page's section 90): row UR6b handed the slope
  bound of ANOTHER base side.  `unboundedCold_of_linear_slopes` at the base side `M` asks the
  slope of the sides `2^k M`; here the bound is known on the sides `2^k M'`.
  Expected: REFUSED, one error, an application type mismatch at `hslope'`.
-/
import Aperanton.RungOrbitUnboundedCold4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.RungOrbitUnboundedCold4D

theorem forged139 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {M M' : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hslope' : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M') ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M') ≤ 1 / 75 →
      Aperanton.Klitys.defectSlope L.carrier.wilsonPlaq β (2 ^ k * M') ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_linear_slopes G L hM hc hslope'
