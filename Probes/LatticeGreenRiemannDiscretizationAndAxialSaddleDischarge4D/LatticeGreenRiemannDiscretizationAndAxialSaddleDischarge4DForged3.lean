/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D

/-!
# Forged Control 3 for `Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D`

Bends `hsaddle_joint` on the master weld `lgas_paddedOctave_master_hLat_af_sc_and_hv_floor_weld`
(`LGAS3b`, unbent copy in `Probe 6`, `§9CA.4`) by replacing `r ^ 8 * (Real.log (1 / r)) ^ 2` with
`r ^ 8` alone while claiming `hLat_af` on `SUNGroup 2` (refuted in `LGAS4b.2.2.2.2.1` on
`Δ(r) = 1 / (r ^ 8 * Real.log (1 / r))`, where `r ^ 8 * |Δ r| → 0` yet
`r ^ 8 * (Real.log (1 / r)) ^ 2 * |Δ r| → +∞`).
Must fail with `LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4DForged3

open Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D

noncomputable section

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 le_rfl

private def su2L : IsCompactConnectedSimpleLieGroup (SUNGroup 2) :=
  sunIsCompactConnectedSimpleLieGroup 2 le_rfl

theorem forged3_drop_logSq_weight_in_hsaddle_joint_master_weld
    (hK_top : Tendsto (id : ℕ → ℕ) atTop atTop)
    (hlo : ∀ _m : ℕ, -faithfulOneLoopSlope su2F ≤ (0 : ℝ))
    (habs : ∀ _m : ℕ, |(0 : ℝ)| ≤ 0)
    (hosc_cutoff : ∀ (L_pad : ℕ) [NeZero L_pad] {a_oct : ℝ}, 0 < a_oct →
      ∀ (n : Fin 4 → ℤ),
        0 < euclidNormSq4 (fun μ ↦ a_oct * (n μ : ℝ)) →
        2 * euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ)) ≤ (L_pad : ℝ) * a_oct →
        ∀ (K_uv : ℝ), 1 ≤ K_uv → ∀ α γ : Fin 6,
          |(lgasTransverseCurvCovMat4D L_pad a_oct (fun μ ↦ a_oct * (n μ : ℝ)) -
              cbpbContCurvCovMat (fun μ ↦ a_oct * (n μ : ℝ))) α γ| ≤
            ((1 : ℝ) / K_uv ^ 4 +
              (1 : ℝ) * K_uv ^ 6 * (a_oct / euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 2 +
              (1 : ℝ) * K_uv ^ 5 *
                (euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ)) / ((L_pad : ℝ) * a_oct)) +
              (1 : ℝ) / K_uv ^ 2) /
              (euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 4)
    (hsaddle_r8_only : ∀ (ε : ℝ), 0 < ε →
      ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
      ∃ r_q : ℝ, 0 < r_q ∧
        ∀ (r : ℝ), 0 < r → r ≤ r_q → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 *
              |smallFieldCondSiteCorr (SUNGroup 2) su2F
                  (1 / Real.sqrt
                    (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r)))
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                    (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r))
                  (lgasPaddedOctaveSide 2 q_uv)
                  (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r))
                  (faithfulRescaledCubeField su2F
                    (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2)
                      (movingOctaveSel 1 2 q_uv r))
                    (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r))
                    (cube4 (lgasPaddedOctaveSide 2 q_uv)))
                  2 x -
                gaussianCurvWickSiteCorr4D 2 su2F.c_R (simpleLieDim su2L)
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                    (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r))
                  (lgasTransverseCurvCovMat4D (lgasPaddedOctaveSide 2 q_uv)
                    (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r))
                    (lgasCellDisp4D
                      (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r)) x))| ≤ ε)
    {γ_ir : ℝ} (hγ : 1 < γ_ir)
    (hir_rg_step : ∀ (ε_step : ℝ), 0 < ε_step →
      ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
      ∃ r_ir : ℝ, 0 < r_ir ∧
        ∀ (r : ℝ), 0 < r → r ≤ r_ir → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop,
            ∀ (_hsm : movingOctaveSel 1 2 q_uv r ≤ m) (x : SpacetimeN 2),
              euclidNormSq4 (x 0) ≤ δ ^ 2 →
              euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
              (∀ k : ℕ,
                r ^ 8 * (Real.log (1 / r)) ^ 2 *
                  |lgasIrVolumeOctaveCorr su2F 1 2 (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r) q_uv (k + 1) x -
                    lgasIrVolumeOctaveCorr su2F 1 2 (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r) q_uv k x| ≤
                  ε_step / γ_ir ^ k) ∧
              (∀ j : ℕ,
                r ^ 8 * (Real.log (1 / r)) ^ 2 *
                  |lgasRgStepOctaveCorr su2F 1 2 id (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r) m (j + 1) x -
                    lgasRgStepOctaveCorr su2F 1 2 id (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r) m j x| ≤
                  ε_step / γ_ir ^ j)) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr su2F.wilsonPlaq
              (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                (fun _ ↦ 0) m)
              (cube4 (twoLoopTorusSide 2 id m))
              (twoLoopSpacing 1 2 m)
              (faithfulRescaledCubeField su2F
                (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2) m)
                (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                  (fun _ ↦ 0) m)
                (cube4 (twoLoopTorusSide 2 id m))) 2 x -
            twoPointRadialAF (cAFCube 2 su2F.c_R (simpleLieDim su2L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
  have hw0 := lgas_paddedOctave_master_hLat_af_sc_and_hv_floor_weld
    su2L su2F su2L rfl (ℓ_conf := 1) one_pos (M₁ := 2) id hK_top
    (β_cross := 2 * faithfulOneLoopSlope su2F) le_rfl
    (δβ := fun _ ↦ 0) (B_δ := 0) le_rfl hlo habs
    (C_ir := 1) (C_sym := 1) (C_cell := 1) (C_osc := 1)
    zero_le_one zero_le_one zero_le_one zero_le_one
    hosc_cutoff
  exact (hw0 hsaddle_r8_only (γ_ir := γ_ir) hγ hir_rg_step).2.2.1

end

end Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4DForged3
