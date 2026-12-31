/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

/-!
# Forged control 1: `PTWV5` with `y ≤ 1` in the place of `y < 1`

At `y = 1` the bound `ε - 2 * log (1 - y)` says nothing; the theorem asks `y < 1`.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicTwistWalshAndThickVortexStiffness4DForged1

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

noncomputable section

theorem forged_ptwv5_y_le_one
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {ε y : ℝ} (hy0 : 0 ≤ y) (hy1_bad : y ≤ 1)
    (hB : SectorCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) 0 ε)
    (hrat : ∀ a : SU2Twists,
      (1 - y) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) ≤
        Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) (su2Twist a)) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ ε - 2 * Real.log (1 - y) :=
  su2_swapDefect4D_le_of_neutralCold_of_twistRatio_ge hβ L hy0 hy1_bad hB hrat

end

end Aperanton.PeriodicTwistWalshAndThickVortexStiffness4DForged1
