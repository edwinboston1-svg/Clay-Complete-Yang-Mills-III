/-
  SlopeContractProbe.lean -- known answer K65 for row UR6 (module RungOrbitUnboundedCold4D; the
  Clay spec page's section 90, staked `7b172e3084`).

    K65  SU(2) at the side `1`: the last cold coupling of the side is in the sublevel of the
         side (it is at or above itself, and the defect there is at most `1/75`).  So the
         hypothesis `hslope` of UR6b asks something there: the contract is not met by an empty
         set.
  Expected: accepted; the `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.RungOrbitUnboundedCold4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.RungOrbitUnboundedCold4D

namespace Aperanton.Probes.SlopeContract

/-- K65. -/
theorem k65_su2 :
    lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 1 ≤
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 1 ∧
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 1) 1 ≤ 1 / 75 :=
  sublevel_nonempty SU2Group su2IsCompactConnectedSimpleLieGroup Nat.one_pos

end Aperanton.Probes.SlopeContract

#print axioms Aperanton.Probes.SlopeContract.k65_su2
