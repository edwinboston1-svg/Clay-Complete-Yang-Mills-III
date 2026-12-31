import Aperanton.CorrelatorAsymptoticFreedomTarget4D

/-! Control 5 of `CorrelatorAsymptoticFreedomTarget4D`:
the false unfolding of the correlator coupling (the power seven). -/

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
    (L : IsCompactConnectedSimpleLieGroup G) (c : ℝ) (tp : ℝ → ℝ) (r : ℝ) :
    corrBeta4D G L c tp r = oneLoopBetaSlope4D G L * Real.sqrt (c / (r ^ 7 * tp r)) :=
  rfl

end
