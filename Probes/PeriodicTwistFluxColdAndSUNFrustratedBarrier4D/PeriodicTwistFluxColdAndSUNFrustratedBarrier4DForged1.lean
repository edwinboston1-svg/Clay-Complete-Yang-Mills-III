/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

/-! # Forged control 1 of `PeriodicTwistFluxColdAndSUNFrustratedBarrier4D`: the bound of the flux
sum of the lattice measure is weakened from 1/325 to 1/324; the application must be refused at
`hD`. -/

set_option autoImplicit false

namespace Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4DForged1

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

theorem forged_flux_sum_324
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hB : SectorCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) 0 (1 / 160))
    (hD : fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist ≤ 1 / 324) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ 1 / 80
    :=
  su2_cold80_of_neutralCold160_and_fluxSum325 hβ L hB hD

end Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4DForged1
