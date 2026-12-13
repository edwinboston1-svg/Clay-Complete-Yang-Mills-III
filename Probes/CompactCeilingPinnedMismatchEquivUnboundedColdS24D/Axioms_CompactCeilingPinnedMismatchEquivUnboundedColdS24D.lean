import Aperanton.CompactCeilingPinnedMismatchEquivUnboundedColdS24D

set_option autoImplicit false

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.UnboundedCold
open Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D
open Aperanton.CompactCeilingPinnedMismatchEquivUnboundedColdS24D

/- KNOWN ANSWERS: the module's statements taken at SU(2) and SU(3). -/

theorem probe_su2_iff :
    UnboundedCold (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ↔
      CompactCeilingSoftTailPinnedMismatchHyp SU2Group su2IsCompactConnectedSimpleLieGroup :=
  unboundedCold_iff_compactCeiling_softTailTopWindow_pinnedMismatch SU2Group
    su2IsCompactConnectedSimpleLieGroup

theorem probe_su3_iff :
    UnboundedCold (swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ↔
      CompactCeilingSoftTailPinnedMismatchHyp SU3Group su3IsCompactConnectedSimpleLieGroup :=
  unboundedCold_iff_compactCeiling_softTailTopWindow_pinnedMismatch SU3Group
    su3IsCompactConnectedSimpleLieGroup

theorem probe_su2_uniform_gives_ceiling
    (h : SoftTailTopWindowPinnedMismatchHyp SU2Group su2IsCompactConnectedSimpleLieGroup) :
    CompactCeilingSoftTailPinnedMismatchHyp SU2Group su2IsCompactConnectedSimpleLieGroup :=
  compactCeiling_of_softTailTopWindow_pinnedMismatch SU2Group
    su2IsCompactConnectedSimpleLieGroup h

/- AXIOMS: each set must be inside `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms compactCeiling_of_softTailTopWindow_pinnedMismatch
#print axioms unboundedCold_of_compactCeiling_softTailTopWindow_pinnedMismatch
#print axioms compactCeiling_softTailTopWindow_pinnedMismatch_of_unboundedCold
#print axioms unboundedCold_iff_compactCeiling_softTailTopWindow_pinnedMismatch
#print axioms oneColdBox_S2_of_unboundedCold
#print axioms oneColdBox_S2_of_compactCeiling_softTailTopWindow_pinnedMismatch
#print axioms probe_su2_iff
#print axioms probe_su3_iff
#print axioms probe_su2_uniform_gives_ceiling
