/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVShortDistanceAFAndAnnulus4D

/-!
# Forged Probe 4: Non-Strict `0 ≤ c_AF` Where `0 < c_AF` Is Required in `hv_floor` (`LEAN_RC=1`)

Hands `hc_AF_bad : 0 ≤ c_AF` to `rescaled_hv_floor_of_offDiag_hLat_af` where `0 < c_AF` is required
(`c_AF = 0` gives `twoPointRadialAF 0 = 0`, allowing `latVar = 0`; must fail at `hc_AF_bad`).
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D

theorem forged4_nonpos_c_AF_hv_floor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf c_AF : ℝ} (hℓ : 0 < ℓ_conf) (hc_AF_bad : 0 ≤ c_AF)
    {M₀ : ℕ} [NeZero M₀] (K : ℕ → ℕ) (β_lat : ℕ → ℝ)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
              (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    ∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (twoLoopSpacing ℓ_conf M₀ m)
            (centred L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (twoLoopSpacing ℓ_conf M₀ m)
            (plaqCubeCellField L.carrier.wilsonPlaq) B.R B.hR B.t₀ B.ht₀
            B.f B.hf_bdd B.hf_pos) :=
  rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF_bad K β_lat hLat_af
