/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CollarSurfaceDQDZZeroBlowup4D

/-! # Forged control 4 of `CollarSurfaceDQDZZeroBlowup4D`: `K` is asked to tend to zero in place
of infinity; the application must be refused at `hK_top`. -/

set_option autoImplicit false

namespace Aperanton.CollarSurfaceDQDZZeroBlowup4DForged4

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PeterWeylSU2
open Aperanton.CarrierSmallBallRate4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.CollarSurfaceDQDZZeroBlowup4D

theorem forged_K_to_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf δ_s r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hδ : 0 < δ_s) (hr_UV : 0 ≤ r_UV)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop (𝓝 0))
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (n : ℕ) (C₁ C₂ C_span : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let M_lat := twoLoopTorusSide M₁ K
    let R_lat := uvCollarRadius ℓ_conf M₁ δ_s
    let β_lat := twoLoopBetaSchedule G L β_cross δβ
    (∀ᶠ m : ℕ in atTop,
      1 ≤ R_lat m ∧
      δ_s / (16 * a_lat m) ≤ (R_lat m : ℝ) ∧
      (R_lat m : ℝ) ≤ δ_s / (8 * a_lat m) ∧
      4 * R_lat m < M_lat m) ∧
    (∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ_s,
      (∀ i : Fin n, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
      ∀ i j : Fin n, i ≠ j →
        2 * R_lat m + 2 ≤ torusInfDist (M_lat m)
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y i))
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y j))) ∧
    Tendsto (fun m : ℕ ↦ (R_lat m : ℝ)) atTop atTop ∧
    Tendsto (fun m : ℕ ↦
      C₁ / ((R_lat m : ℝ) * β_lat m) +
        C₂ / ((R_lat m : ℝ) ^ 5 * (β_lat m) ^ 2) +
        C_span * Real.exp (-(κ * (R_lat m : ℝ)))) atTop (𝓝 0)
    :=
  uvCollarRadius_tendsto_and_rate_zero L hℓ hδ hr_UV hK_top hβc hδ_lo n C₁ C₂ C_span hκ

end Aperanton.CollarSurfaceDQDZZeroBlowup4DForged4
