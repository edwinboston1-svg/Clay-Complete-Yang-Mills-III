import Aperanton.CorrelatorAsymptoticFreedomTarget4D

/-! Control 2 of `CorrelatorAsymptoticFreedomTarget4D`:
the bridge offered the law of twice the two-point function. -/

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
    (Q : ClayCompleteYangMills4D G L) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbad : CorrTwoLoopAsymptotic4D G L Q.jw2_asymptotic_freedom.c_AF Λ
      (fun r ↦ 2 * Q.jw2_asymptotic_freedom.twoPointRadial r)) :
    ClayCompleteCorrelatorYangMills4D G L :=
  clayCompleteCorrelator_of_latticeTyped Q hΛ hbad

end
