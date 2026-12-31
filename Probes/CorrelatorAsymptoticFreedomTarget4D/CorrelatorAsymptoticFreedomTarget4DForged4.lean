import Aperanton.CorrelatorAsymptoticFreedomTarget4D

/-! Control 4 of `CorrelatorAsymptoticFreedomTarget4D`:
the bridge offered a scale that is only non-negative. -/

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
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L) {Λ : ℝ} (hbad : 0 ≤ Λ)
    (hcorr : CorrTwoLoopAsymptotic4D G L Q.jw2_asymptotic_freedom.c_AF Λ
      Q.jw2_asymptotic_freedom.twoPointRadial) :
    ClayCompleteCorrelatorYangMills4D G L :=
  clayCompleteCorrelator_of_latticeTyped Q hbad hcorr

end
