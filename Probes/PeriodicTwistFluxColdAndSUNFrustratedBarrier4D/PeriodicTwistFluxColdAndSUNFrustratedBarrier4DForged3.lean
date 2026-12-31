/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

/-! # Forged control 3 of `PeriodicTwistFluxColdAndSUNFrustratedBarrier4D`: the angle is allowed
up to π in place of 2π/3; the application must be refused at `hψ`. -/

set_option autoImplicit false

namespace Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4DForged3

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

theorem forged_angle_pi
    {ψ : ℝ} (hψ : |ψ| ≤ Real.pi) :
    |ψ - Real.sin ψ| ≤ 1 - Real.cos ψ
    :=
  abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three hψ

end Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4DForged3
