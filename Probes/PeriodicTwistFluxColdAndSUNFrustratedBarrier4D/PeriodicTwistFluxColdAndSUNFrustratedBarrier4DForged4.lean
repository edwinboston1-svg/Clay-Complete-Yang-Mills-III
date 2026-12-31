/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

/-! # Forged control 4 of `PeriodicTwistFluxColdAndSUNFrustratedBarrier4D`: `4 ≤ N` is weakened to
`3 ≤ N`; the application must be refused at `hN`. -/

set_option autoImplicit false

namespace Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4DForged4

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

theorem forged_N_three
    {N : ℕ} (hN : 3 ≤ N) (θ : Fin N → ℝ) (m : ℤ)
    (hbound : ∀ i : Fin N, |θ i| ≤ Real.pi)
    (hdet : (∑ i : Fin N, θ i) = (2 * (m : ℝ) + 1) * Real.pi)
    (hforce : |∑ i : Fin N, Real.sin (θ i)| ≤ 1) :
    (21 / 64 : ℝ) ≤
      (N : ℝ) * Real.cos (Real.pi / (N : ℝ)) - ∑ i : Fin N, Real.cos (θ i)
    :=
  sun_frustrated_staple_barrier_ge_four hN θ m hbound hdet hforce

end Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4DForged4
