import Aperanton.CorrelatorAsymptoticFreedomTarget4D

/-! Control 3 of `CorrelatorAsymptoticFreedomTarget4D`:
the one-loop slope offered the leading law at the power seven. -/

set_option autoImplicit false

noncomputable section

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {c : ℝ} (hc : 0 < c) {tp : ℝ → ℝ}
    (hbad : Tendsto (fun r : ℝ ↦ r ^ 7 * (Real.log (1 / r)) ^ 2 * tp r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c)) :
    Tendsto (fun r : ℝ ↦ corrBeta4D G L c tp r / Real.log (1 / r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (oneLoopBetaSlope4D G L)) :=
  corrBeta_div_log_tendsto_slope G L hc hbad

end
