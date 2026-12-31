/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

/-!
# Forged Control 4 for `Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D`

Relaxes `∀ m, -faithfulOneLoopSlope su2F <= δβ m` to
`∀ m, -3 * faithfulOneLoopSlope su2F <= δβ m`
in `sflc_master_hLat_af_sc_and_hv_floor_weld` (`SFLC3d`) on `SUNGroup 2` (refuted at
`β_cross = 2 * c₁, δβ = -3 * c₁` where `β_sc 0 = -c₁ < 0`). Must fail with
`LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DForged4

open Filter Set Topology Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

noncomputable section

private def su2L : IsCompactConnectedSimpleLieGroup (SUNGroup 2) :=
  sunIsCompactConnectedSimpleLieGroup 2 le_rfl

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 le_rfl

theorem forged4_relax_delta_beta_lower_bound
    (hK_top : Tendsto (id : ℕ → ℕ) atTop atTop)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope su2F ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo_weak : ∀ m : ℕ, -3 * faithfulOneLoopSlope su2F ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (M_lat : ℕ → ℝ → SpacetimeN 2 → Matrix (Fin 6) (Fin 6) ℝ)
    {η_uv : ℕ → ℝ} (hη_uv_nn : ∀ q_uv : ℕ, 0 ≤ η_uv q_uv)
    (hη_uv_zero : Tendsto η_uv atTop (𝓝 0))
    (hprop_uv : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap 1 2 →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        ∀ α γ : Fin 6, |(M_lat q_uv r x - cbpbContCurvCovMat (x 0 - x 1)) α γ| ≤
          η_uv q_uv / r ^ 4)
    (hquartic_pinch : ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_q : ℝ, 0 < r_q ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_q → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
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
              gaussianCurvWickSiteCorr4D 2 su2F.c_R (simpleLieDim su2L)
                (faithfulTwoLoopBetaSchedule su2F β_cross δβ
                  (movingOctaveSel 1 2 q_uv r))
                (M_lat q_uv r x)| ≤ ε)
    (C_oct : ℕ → ℝ → ℕ → ℕ → SpacetimeN 2 → ℝ)
    {γ_ir : ℝ} (hγ : 1 < γ_ir)
    {η_ir : ℕ → ℝ → ℝ}
    (hη_ir_nn : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap 1 2 →
      0 ≤ η_ir q_uv r)
    (hη_ir_zero : ∀ q_uv : ℕ, Tendsto (η_ir q_uv) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (hstep_ir : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap 1 2 →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel 1 2 q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            C_oct q_uv r m 0 x =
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
                2 x ∧
            C_oct q_uv r m (irOctaveSteps id (movingOctaveSel 1 2 q_uv r) q_uv m) x =
              iterCoarseSiteCorr (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 1)
                (faithfulTwoLoopBetaSchedule su2F β_cross δβ m)
                (cube4 (uvCoarseSide 2 id (movingOctaveSel 1 2 q_uv r) m))
                (m - movingOctaveSel 1 2 q_uv r)
                (twoLoopSpacing 1 2 m)
                (faithfulRescaledCubeField su2F
                  (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2) m)
                  (faithfulTwoLoopBetaSchedule su2F β_cross δβ m)
                  (scaleBox4D (m - movingOctaveSel 1 2 q_uv r)
                    (cube4 (uvCoarseSide 2 id (movingOctaveSel 1 2 q_uv r) m))))
                2 x ∧
            ∀ k : ℕ,
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |C_oct q_uv r m (k + 1) x - C_oct q_uv r m k x| ≤
                η_ir q_uv r / γ_ir ^ k) :
    ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule su2F β_cross δβ m :=
  (@sflc_master_hLat_af_sc_and_hv_floor_weld
    (SUNGroup 2) (SUNGroup 2)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su2L 2 su2F su2L rfl 1 one_pos 2 inferInstance (id : ℕ → ℕ) hK_top
    (fun (_ _ : ℕ) ↦ (1 : ℝ))
    β_cross hβc δβ B_δ hB_nn hδ_lo_weak hδ_abs
    M_lat η_uv hη_uv_nn hη_uv_zero hprop_uv hquartic_pinch
    C_oct γ_ir hγ η_ir hη_ir_nn hη_ir_zero hstep_ir).1

end

end Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DForged4
