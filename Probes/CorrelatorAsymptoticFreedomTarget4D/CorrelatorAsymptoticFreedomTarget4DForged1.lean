import Aperanton.CorrelatorAsymptoticFreedomTarget4D

/-! Control 1 of `CorrelatorAsymptoticFreedomTarget4D`:
the uniqueness of the scale offered a law at twice the constant. -/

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
    (L : IsCompactConnectedSimpleLieGroup G) {c Λ Λ' : ℝ} {tp : ℝ → ℝ}
    (hΛ : 0 < Λ) (hΛ' : 0 < Λ') (h : CorrTwoLoopAsymptotic4D G L c Λ tp)
    (hbad : CorrTwoLoopAsymptotic4D G L (2 * c) Λ' tp) : Λ' = Λ :=
  corrTwoLoop_scale_unique G L hΛ hΛ' h hbad

end
