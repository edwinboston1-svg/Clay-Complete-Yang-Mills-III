/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

/-!
Control 4 of ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D:
Weakens the sharp `1 / 281` thick+thin twist equilibration bound (matching the `1 / 70` contracting
bar) to `1 / 240` (exceeding `1 / 69` where `F_4d_sharp` fails to contract).
Expected: `LEAN_RC=1`, `errors=1` (application type mismatch at `hy_bad`).
-/

set_option autoImplicit false

namespace Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.SectorPurity
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4D

theorem forged4 {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (R_thick : SU2Twists → ℝ) {ε_thick ε_thin : ℝ}
    (hε_tk : 0 ≤ ε_thick) (hε_tn : 0 ≤ ε_thin)
    (hy_bad : ε_thick + ε_thin ≤ 1 / 240)
    (hB : SectorCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) 0 (1 / 140))
    (hthick : ∀ a : SU2Twists, |R_thick a - 1| ≤ ε_thick)
    (hthin : ∀ a : SU2Twists,
      |Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) (su2Twist a) /
          wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) -
        R_thick a| ≤ ε_thin) :
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (16 * L) ≤
      1 / 80 :=
  (su2_cold80_at_sixteen_of_thickTwistEquilibration hβ L R_thick hε_tk hε_tn hy_bad
    hB hthick hthin).2.2

end Aperanton.ThickVortexSaddleActionDimensionAndSelfDualParamagnetic4DForged4
