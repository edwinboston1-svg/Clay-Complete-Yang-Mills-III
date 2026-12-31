/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

/-! # Probe of `PeriodicTwistFluxColdAndSUNFrustratedBarrier4D`: five of its theorems restated,
each proved by one application -/

set_option autoImplicit false

namespace Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

theorem probe_su2_cold80_of_neutralCold160_and_fluxSum325
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hB : SectorCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) 0 (1 / 160))
    (hD : fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist ≤ 1 / 325) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ 1 / 80
    :=
  su2_cold80_of_neutralCold160_and_fluxSum325 hβ L hB hD

theorem probe_unboundedCold_of_neutralCold_and_fluxSum_tendsto_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) (T : SignTwists G R A)
    (hseq : ∀ B : ℝ, ∃ (β : ℝ) (L_seq : ℕ → ℕ)
      (hL_nz : ∀ k : ℕ, NeZero (L_seq k)),
      B ≤ β ∧ 0 ≤ β ∧
      (∀ k : ℕ,
        letI := hL_nz k
        SectorCold (secH G R β (L_seq k) T.τ) (secF G R β (L_seq k) T.τ) 0 (1 / 160)) ∧
      Tendsto (fun k : ℕ ↦
        letI := hL_nz k
        fluxSum G (charPlaq G R) β (boxHalf4D (L_seq k)) T.τ) atTop (𝓝 0)) :
    UnboundedCold (swapDefect4D G (charPlaq G R))
    :=
  unboundedCold_of_neutralCold_and_fluxSum_tendsto_zero G R T hseq

theorem probe_abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three
    {ψ : ℝ} (hψ : |ψ| ≤ 2 * Real.pi / 3) :
    |ψ - Real.sin ψ| ≤ 1 - Real.cos ψ
    :=
  abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three hψ

theorem probe_sun_frustrated_staple_barrier_ge_four
    {N : ℕ} (hN : 4 ≤ N) (θ : Fin N → ℝ) (m : ℤ)
    (hbound : ∀ i : Fin N, |θ i| ≤ Real.pi)
    (hdet : (∑ i : Fin N, θ i) = (2 * (m : ℝ) + 1) * Real.pi)
    (hforce : |∑ i : Fin N, Real.sin (θ i)| ≤ 1) :
    (21 / 64 : ℝ) ≤
      (N : ℝ) * Real.cos (Real.pi / (N : ℝ)) - ∑ i : Fin N, Real.cos (θ i)
    :=
  sun_frustrated_staple_barrier_ge_four hN θ m hbound hdet hforce

theorem probe_su3_frustrated_staple_barrier
    (θ : Fin 3 → ℝ) (m : ℤ)
    (hbound : ∀ i : Fin 3, |θ i| ≤ Real.pi)
    (hdet : (∑ i : Fin 3, θ i) = (2 * (m : ℝ) + 1) * Real.pi)
    (hforce : |∑ i : Fin 3, Real.sin (θ i)| ≤ 1) :
    (1 / 4 : ℝ) ≤ (3 : ℝ) * Real.cos (Real.pi / 3) - ∑ i : Fin 3, Real.cos (θ i)
    :=
  su3_frustrated_staple_barrier θ m hbound hdet hforce

end Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4DProbe
