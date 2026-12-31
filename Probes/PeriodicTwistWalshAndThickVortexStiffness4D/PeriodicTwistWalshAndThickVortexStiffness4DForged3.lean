/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

/-!
# Forged control 3: the form of `(UNB)` with the bar at `1 / 40`

`su2_unboundedCold_of_neutralCold_and_twistRatio` asks `ε - 2 * log (1 - y) ≤ 1 / 80`. Here the
bar is `1 / 40`: a hypothesis on the lattice measure, weakened.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicTwistWalshAndThickVortexStiffness4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

noncomputable section

theorem forged_ptwv5_unb_bar_weakened
    (h_bad : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧ ∃ (L : ℕ) (ε y : ℝ), 0 ≤ y ∧ y < 1 ∧
      ε - 2 * Real.log (1 - y) ≤ 1 / 40 ∧
      SectorCold (secH SU2Group su2FundRep β (L + 1) su2Twist)
        (secF SU2Group su2FundRep β (L + 1) su2Twist) 0 ε ∧
      ∀ a : SU2Twists,
        (1 - y) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β
            (boxHalf4D (L + 1)) ≤
          Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (L + 1)) (su2Twist a)) :
    Aperanton.UnboundedCold.UnboundedCold
      (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  su2_unboundedCold_of_neutralCold_and_twistRatio h_bad

end

end Aperanton.PeriodicTwistWalshAndThickVortexStiffness4DForged3
