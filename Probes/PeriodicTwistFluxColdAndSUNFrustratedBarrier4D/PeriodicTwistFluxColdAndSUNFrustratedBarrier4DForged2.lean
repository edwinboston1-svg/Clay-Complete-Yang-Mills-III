/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

/-! # Forged control 2 of `PeriodicTwistFluxColdAndSUNFrustratedBarrier4D`: the coldness of the
neutral sector is weakened from 1/160 to 1/159; the application must be refused at `hB`. -/

set_option autoImplicit false

namespace Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4DForged2

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

theorem forged_neutral_159
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hB : SectorCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) 0 (1 / 159))
    (hD : fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist ≤ 1 / 325) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ 1 / 80
    :=
  su2_cold80_of_neutralCold160_and_fluxSum325 hβ L hB hD

end Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4DForged2
