/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

/-!
# Forged Control 4 for `Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D`

Relaxes `2 * faithfulOneLoopSlope F_sc <= β_cross` to `0 <= β_cross` in
`fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace` (`FOSC3b`) on `SUNGroup 2` (refuted at
`β_cross = 0, δβ = -c₁` where `β_sc 0 < 0`). Must fail with `LEAN_RC=1, errors=1, warnings=0,
mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4DForged4

open Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

noncomputable section

private def su2L : IsCompactConnectedSimpleLieGroup (SUNGroup 2) :=
  sunIsCompactConnectedSimpleLieGroup 2 (by decide)

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 (by decide)

theorem forged4_relax_two_c1_le_beta_cross_to_nonneg
    {β_cross : ℝ} (hβc_nonneg : 0 ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope su2F ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (hsmallField_laplace : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r_sf : ℝ), 0 < r_sf ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_sf → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |smallFieldCondSiteCorr (SUNGroup 2) su2F
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule su2F β_cross δβ
                    (movingOctaveSel 1 2 q_uv r)))
                (faithfulTwoLoopBetaSchedule su2F β_cross δβ
                  (movingOctaveSel 1 2 q_uv r))
                (fixedOctaveSide 2 q_uv)
                (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r))
                (faithfulRescaledCubeField su2F
                  (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2)
                    (movingOctaveSel 1 2 q_uv r))
                  (faithfulTwoLoopBetaSchedule su2F β_cross δβ
                    (movingOctaveSel 1 2 q_uv r))
                  (cube4 (fixedOctaveSide 2 q_uv)))
                2 x -
              (faithfulOneLoopSlope su2F /
                faithfulTwoLoopBetaSchedule su2F β_cross δβ
                  (movingOctaveSel 1 2 q_uv r)) ^ 2 *
                cAFCube 2 su2F.c_R (simpleLieDim su2L) /
                (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε)
    (hrg_ir : ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_rg : ℝ, 0 < r_rg ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_rg → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel 1 2 q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |iterCoarseSiteCorr (SUNGroup 2) su2F.wilsonPlaq 1
                  (faithfulTwoLoopBetaSchedule su2F β_cross δβ m)
                  (cube4 (uvCoarseSide 2 id (movingOctaveSel 1 2 q_uv r) m))
                  (m - movingOctaveSel 1 2 q_uv r)
                  (twoLoopSpacing 1 2 m)
                  (faithfulRescaledCubeField su2F
                    (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2) m)
                    (faithfulTwoLoopBetaSchedule su2F β_cross δβ m)
                    (scaleBox4D (m - movingOctaveSel 1 2 q_uv r)
                      (cube4 (uvCoarseSide 2 id (movingOctaveSel 1 2 q_uv r) m))))
                  2 x -
                siteCorr su2F.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule su2F β_cross δβ
                    (movingOctaveSel 1 2 q_uv r))
                  (cube4 (fixedOctaveSide 2 q_uv))
                  (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r))
                  (faithfulRescaledCubeField su2F
                    (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2)
                      (movingOctaveSel 1 2 q_uv r))
                    (faithfulTwoLoopBetaSchedule su2F β_cross δβ
                      (movingOctaveSel 1 2 q_uv r))
                    (cube4 (fixedOctaveSide 2 q_uv)))
                  2 x| ≤ ε) :
    ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule su2F β_cross δβ m :=
  (@fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace
    (SUNGroup 2) (SUNGroup 2)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su2L 2 su2F su2L rfl 1 one_pos 2 inferInstance id (fun _ _ ↦ 1)
    β_cross hβc_nonneg δβ B_δ hB_nn hδ_lo hδ_abs
    hsmallField_laplace hrg_ir).1

end

end Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4DForged4
