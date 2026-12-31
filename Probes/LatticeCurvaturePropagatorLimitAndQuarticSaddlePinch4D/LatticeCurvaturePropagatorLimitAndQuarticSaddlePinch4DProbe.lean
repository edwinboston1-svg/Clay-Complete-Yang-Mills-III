/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D

/-!
# Positive Probe, Unbent Control Copies, & Countermodel Suite for
# `Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D`

Exercises `LCPQ1`–`LCPQ4` across `SUNGroup 2` (`SU(2)`) and `SUNGroup 3` (`SU(3)`), including
`LCPQ1c`, non-constant `plaqCubeCellField` in `LCPQ2a`, `R_B = 1` in `LCPQ2c`, `LCPQ2d.2–3`, and
exact unbent copies of all four `Forged1`–`Forged4` controls plus the whole `SU(2)` master weld
`LCPQ3b` (`§9BY.3`, `§9CJ.1–9`), zero trivial-True theorems, and zero `decide`.
-/

set_option autoImplicit false

namespace Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4D

noncomputable section

private def su2L : IsCompactConnectedSimpleLieGroup (SUNGroup 2) :=
  sunIsCompactConnectedSimpleLieGroup 2 le_rfl

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 le_rfl

private def su3L : IsCompactConnectedSimpleLieGroup (SUNGroup 3) :=
  sunIsCompactConnectedSimpleLieGroup 3 (by omega)

private def su3F : FaithfulGaugeCarrier (SUNGroup 3) 3 :=
  sunFaithfulGaugeCarrier 3 (by omega)

/-- Positive Probe 1 (`LCPQ1a`–`LCPQ1c` on `(ℤ / 4 ℤ)^4` and `lcpqCellDisp4D`): -/
theorem probe_lcpq1_torus_propagator_bochner_psd_and_convergence
    (hprop_disc : ∀ (L_pad : ℕ) [NeZero L_pad] {a_oct : ℝ}, 0 < a_oct →
      ∀ (n : Fin 4 → ℤ),
        0 < euclidNormSq4 (fun μ ↦ a_oct * (n μ : ℝ)) →
        2 * euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ)) ≤ (L_pad : ℝ) * a_oct →
        ∀ α γ : Fin 6,
          |(latticeTransverseCurvCovMat4D L_pad a_oct (fun μ ↦ a_oct * (n μ : ℝ)) -
              cbpbContCurvCovMat (fun μ ↦ a_oct * (n μ : ℝ))) α γ| ≤
            (1 : ℝ) * (a_oct / euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 2 /
                (euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 4 +
              (1 : ℝ) / ((L_pad : ℝ) * a_oct) ^ 4) :
    latticeCurvModeMat4D 1 (torusWavevec4D 4 1 0) = 0 ∧
    (∀ (k_vec : Spacetime4) (a : Fin 6),
      ∑ τ : Fin 4, curvPlanePolAmp4D k_vec τ a * k_vec τ = 0) ∧
    (∀ (pts : Fin 2 → Spacetime4) (weights : Fin 2 → Fin 6 → ℝ),
      0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ a : Fin 6, ∑ b : Fin 6,
        weights i a *
          latticeTransverseCurvCovMat4D 4 1 (pts i - pts j) a b *
          weights j b) ∧
    (∀ x : SpacetimeN 2, euclidNorm4 (lcpqCellDisp4D 1 x - (x 0 - x 1)) ≤ 2 * 1) ∧
    Tendsto
      (fun q_uv : ℕ ↦
        4096 * (1 : ℝ) / (4 : ℝ) ^ q_uv +
          (1 : ℝ) / (256 * (2 : ℝ) ^ 4 * (16 : ℝ) ^ (id q_uv)))
      atTop (𝓝 0) := by
  have hc := lcpqCellDisp4D_lattice_halfPeriod_and_invEighth_diff
  have hd := discrete_to_continuum_curvCovMat_convergence.{0}
    (M₁ := 2) one_pos (k_ir := id) tendsto_id zero_le_one zero_le_one hprop_disc
  exact ⟨(torusWavevec_brillouin_and_transverse_mode_identities.1 (L_pad := 4) one_pos).1,
    torusWavevec_brillouin_and_transverse_mode_identities.2.1,
    (latticeTransverseCurvCovMat4D_symm_even_and_psd 4 1).2.2 2,
    fun x ↦ (hc.2.1 one_pos x).2,
    by simpa using hd.2.1⟩

/-- Positive Probe 2 (`LCPQ2a`–`LCPQ2d` on `SUNGroup 2` & `SUNGroup 3`, exercising non-constant
    `plaqCubeCellField`, `R_B = 1` curved-Haar pinch, and `LCPQ2d.1–3`): -/
theorem probe_lcpq2_su2_nonconst_ymExpect4D_haar_R1_and_saddle
    (hlo : ∀ _m : ℕ, -faithfulOneLoopSlope su2F ≤ (0 : ℝ))
    (habs : ∀ _m : ℕ, |(0 : ℝ)| ≤ 0) :
    |(1 / 2 : ℝ) * (Real.exp (1 / 2) + Real.exp (-(1 / 2 : ℝ))) - 1| ≤
      |((1 / 2 : ℝ) + -(1 / 2 : ℝ)) / 2| + (1 / 2 : ℝ) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 ∧
    (∀ {β : ℝ},
      ymExpect4D (SUNGroup 2) su2F.wilsonPlaq β (cube4 4)
          (Set.indicator (globalPlaqSmallFieldEvent su2F (1 / 2) 4)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        1 / 2 →
        |smallFieldCondExpect (SUNGroup 2) su2F (1 / 2) β 4
            (plaqCubeCellField su2F.wilsonPlaq 0) -
          ymExpect4D (SUNGroup 2) su2F.wilsonPlaq β (cube4 4)
            (plaqCubeCellField su2F.wilsonPlaq 0)| ≤
          2 * 1 *
            ymExpect4D (SUNGroup 2) su2F.wilsonPlaq β (cube4 4)
              (Set.indicator (globalPlaqSmallFieldEvent su2F (1 / 2) 4)ᶜ
                (fun _ ↦ (1 : ℝ)))) ∧
    (∃ r_haar : ℝ, 0 < r_haar ∧
      ∀ {M : ℕ} [NeZero M]
        (B : Link4D (cube4 M) → lieTangent (carrierRange su2L) (isClosed_carrierRange su2L))
        {β : ℝ}, 0 < β → (1 / r_haar) ^ 2 ≤ β →
        (∀ e : Link4D (cube4 M), frobNorm (B e).1 ≤ 1) →
        1 - (∏ e : Link4D (cube4 M), haarExpJacobian ((1 / Real.sqrt β) • B e)) ≤
          (killingRatio su2L / 4) * (M : ℝ) ^ 4 * (1 : ℝ) ^ 2 / β) ∧
    Tendsto (fun s : ℕ ↦ (5 : ℝ) / ((s : ℝ) + 1) ^ 2) atTop (𝓝 0) ∧
    ((∃ r_haar : ℝ, 0 < r_haar) ∧
      ((∀ (q_uv : ℕ) {r : ℝ},
          0 < r → r ≤ movingOctaveRadiusCap 1 2 →
          1 ≤ faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
            (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r) →
          ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 *
              (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r)) ^ 2 *
              |smallFieldCondSiteCorr (SUNGroup 2) su2F
                  (1 / Real.sqrt
                    (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r)))
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                    (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r))
                  (paddedOctaveSide 2 q_uv)
                  (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r))
                  (faithfulRescaledCubeField su2F
                    (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2)
                      (movingOctaveSel 1 2 q_uv r))
                    (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r))
                    (cube4 (paddedOctaveSide 2 q_uv)))
                  2 x -
                gaussianCurvWickSiteCorr4D 2 su2F.c_R (simpleLieDim su2L)
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                    (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r)) 0| ≤
              (0 : ℝ) / Real.sqrt
                (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                  (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r)) + (0 : ℝ)) →
        ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
          ∃ r_q : ℝ, 0 < r_q ∧
            ∀ (r : ℝ), 0 < r → r ≤ r_q → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
              ∀ x : SpacetimeN 2,
                euclidNormSq4 (x 0) ≤ δ ^ 2 →
                euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
                r ^ 8 * (Real.log (1 / r)) ^ 2 *
                  |smallFieldCondSiteCorr (SUNGroup 2) su2F
                      (1 / Real.sqrt
                        (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                          (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r)))
                      (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                        (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r))
                      (paddedOctaveSide 2 q_uv)
                      (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r))
                      (faithfulRescaledCubeField su2F
                        (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2)
                          (movingOctaveSel 1 2 q_uv r))
                        (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                          (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r))
                        (cube4 (paddedOctaveSide 2 q_uv)))
                      2 x -
                    gaussianCurvWickSiteCorr4D 2 su2F.c_R (simpleLieDim su2L)
                      (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                        (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r)) 0| ≤ 1)) := by
  have hcosh := even_cosh_tilt_and_prob_ratio_perturb_le.{0}.1
    (u_pos := 1 / 2) (u_neg := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hc := lcpq_su2_propagator_and_saddle_checks
  have htop : Tendsto (fun s : ℕ ↦ (s : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend := quarticSaddlePinch_of_invPowBeta_and_sqrtBeta_rate.{0, 0, 0, 0}.1
    (by omega : 1 ≤ 2) htop 5
  obtain ⟨r_h2, hr_h2_pos, _⟩ :=
    quarticSaddlePinch_of_invPowBeta_and_sqrtBeta_rate.{0, 0, 0, 0}.2.1
      (α := Unit) su2F su2L
  have hsad_red := fun hs ↦
    quarticSaddlePinch_of_invPowBeta_and_sqrtBeta_rate.{0, 0, 0, 0}.2.2
      su2F su2L one_pos (M₁ := 2)
      (β_cross := 2 * faithfulOneLoopSlope su2F) le_rfl
      (δβ := fun _ ↦ 0) (B_δ := 0) le_rfl hlo habs
      (paddedOctaveSide 2) (fun _ _ _ ↦ 0)
      (C_sad := fun _ ↦ 0) (η_wrap_sad := fun _ ↦ 0)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) tendsto_const_nhds hs 1 one_pos
  dsimp only [su2F, su2L]
  exact ⟨hcosh, hc.2.2.2.2.1, hc.2.2.2.2.2.1, htend, ⟨⟨r_h2, hr_h2_pos⟩, hsad_red⟩⟩

/-- Positive Probe 3 (`LCPQ3a` on `SUNGroup 2`): -/
theorem probe_lcpq3_su2_paddedOctave_bridges_and_even_truncation :
    scaleBox4D (paddedIrOctaveSteps id 2 1 4) (cube4 (paddedOctaveSide 2 1)) =
      cube4 (uvCoarseSide 2 id 2 4) ∧
    (∀ x : SpacetimeN 2,
      lcpqIrVolumeOctaveCorr su2F 1 2 (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) 2 1
          (paddedIrOctaveSteps id 2 1 4) x =
        lcpqRgStepOctaveCorr su2F 1 2 id (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) 2 4 0 x ∧
      lcpqRgStepOctaveCorr su2F 1 2 id (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) 2 4 2 x =
        iterCoarseSiteCorr (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 0)
          (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) 4)
          (cube4 (uvCoarseSide 2 id 2 4)) 2
          (twoLoopSpacing 1 2 4)
          (faithfulRescaledCubeField su2F
            (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2) 4)
            (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) 4)
            (scaleBox4D 2 (cube4 (uvCoarseSide 2 id 2 4)))) 2 x) ∧
    (∃ r_trunc : ℝ, 0 < r_trunc ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_trunc →
        (1 / 2 : ℝ) ≤
          ymExpect4D (SUNGroup 2) su2F.wilsonPlaq
            (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
              (fun _ ↦ 0) (movingOctaveSel 1 2 1 r))
            (cube4 4)
            (Set.indicator
              (globalPlaqSmallFieldEvent su2F
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                    (fun _ ↦ 0) (movingOctaveSel 1 2 1 r)))
                4)
              (fun _ ↦ (1 : ℝ))) ∧
        ∀ x : SpacetimeN 2,
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |siteCorr su2F.wilsonPlaq
                (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                  (fun _ ↦ 0) (movingOctaveSel 1 2 1 r))
                (cube4 4)
                (twoLoopSpacing 1 2 (movingOctaveSel 1 2 1 r))
                (faithfulRescaledCubeField su2F
                  (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2)
                    (movingOctaveSel 1 2 1 r))
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                    (fun _ ↦ 0) (movingOctaveSel 1 2 1 r))
                  (cube4 4))
                2 x -
              smallFieldCondSiteCorr (SUNGroup 2) su2F
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                    (fun _ ↦ 0) (movingOctaveSel 1 2 1 r)))
                (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                  (fun _ ↦ 0) (movingOctaveSel 1 2 1 r))
                4
                (twoLoopSpacing 1 2 (movingOctaveSel 1 2 1 r))
                (faithfulRescaledCubeField su2F
                  (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2)
                    (movingOctaveSel 1 2 1 r))
                  (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                    (fun _ ↦ 0) (movingOctaveSel 1 2 1 r))
                  (cube4 4))
                2 x| ≤ 1) ∧
    (∀ T : ℕ, |(fun _ : ℕ ↦ (0 : ℝ)) T - (fun _ : ℕ ↦ (0 : ℝ)) 0| ≤
      (1 : ℝ) * 2 / (2 - 1)) := by
  have hpad := paddedOctave_dyadic_factorization_and_truncation
    su2F one_pos (M₁ := 2) id
    (β_cross := 2 * faithfulOneLoopSlope su2F) le_rfl
    (δβ := fun _ ↦ 0) (B_δ := 0) le_rfl
    (fun _ ↦ neg_nonpos.mpr (by
      have hcR := su2F.hc_R_pos
      unfold faithfulOneLoopSlope; positivity))
    (fun _ ↦ by simp)
  have hbr := hpad.1 (s₁ := 2) (q_uv := 1) (m := 4) (by norm_num [id])
  exact ⟨hbr.1,
    fun x ↦ ⟨(hbr.2 x).2.1, (hbr.2 x).2.2 (by omega)⟩,
    hpad.2.1 (M_even := 4) (n_even := 2) (by omega) 1 1 one_pos,
    hpad.2.2.2 (fun _ ↦ 0) zero_le_one one_lt_two (fun _ ↦ by simp)⟩

/-- Positive Probe 4 (`LCPQ4a`–`LCPQ4b` — `§9CJ.1` Torus Periodicity & All 4 Countermodels): -/
theorem probe_lcpq4_periodicity_and_forged_countermodels :
    latticeTransverseCurvCovMat4D 4 1 ![(4 : ℝ) * 1, 0, 0, 0] =
      latticeTransverseCurvCovMat4D 4 1 0 ∧
    0 < cAFCube 3 su3F.c_R (simpleLieDim su3L) ∧
    ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4)ᶜ (fun _ ↦ (1 : ℝ))) = 1 ∧
    ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4) (fun _ ↦ (1 : ℝ))) = 0 ∧
    ¬ Tendsto (fun _q : ℕ ↦ (1 : ℝ) / (euclidNorm4 (![1, 0, 0, 0] : Spacetime4)) ^ 4)
        atTop (𝓝 0) ∧
    ¬ (∃ r_q : ℝ, 0 < r_q ∧ ∀ (r : ℝ), 0 < r → r ≤ r_q →
        r ^ 8 * (Real.log (1 / r)) ^ 2 * |1 / (r ^ 8 * (Real.log (1 / r)) ^ 2)| ≤ 1 / 2) ∧
    (∀ B : ℝ, ∃ T : ℕ, B < |(T : ℝ) - ((0 : ℕ) : ℝ)|) := by
  have hc := lcpq_forged_countermodels
  have hs := lcpq_su2_propagator_and_saddle_checks
  dsimp only [su2F, su3F, su3L]
  exact ⟨hc.1 4 one_pos, hs.2.2.2.2.2.2, hc.2.1.1, hc.2.1.2, hc.2.2.1.2,
    hc.2.2.2.1.2, hc.2.2.2.2.2⟩

/-- Positive Probe 5 (`§9BY.3` — Exact Unbent Copy of `Forged1`): -/
theorem probe_lcpq5_unbent_forged1_control
    (hp_bad_half : ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
      (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4)ᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
      (Set.indicator (globalPlaqSmallFieldEvent su2F 0 4) (fun _ ↦ (1 : ℝ))) :=
  (ymExpect4D_smallField_condExpect_pinch su2F 0 2 (M := 4) hp_bad_half).1

/-- Positive Probe 6 (`§9BY.3` & `§9CJ.9` — Whole `SU(2)` Master Weld `LCPQ3b`, serving as the
    Exact Unbent Copy of `Forged2`, `Forged3`, and `Forged4`): -/
theorem probe_lcpq6_unbent_forged2_forged3_forged4_su2_master_weld
    (hK_top : Tendsto (id : ℕ → ℕ) atTop atTop)
    (hlo : ∀ _m : ℕ, -faithfulOneLoopSlope su2F ≤ (0 : ℝ))
    (habs : ∀ _m : ℕ, |(0 : ℝ)| ≤ 0)
    (hprop_disc : ∀ (L_pad : ℕ) [NeZero L_pad] {a_oct : ℝ}, 0 < a_oct →
      ∀ (n : Fin 4 → ℤ),
        0 < euclidNormSq4 (fun μ ↦ a_oct * (n μ : ℝ)) →
        2 * euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ)) ≤ (L_pad : ℝ) * a_oct →
        ∀ α γ : Fin 6,
          |(latticeTransverseCurvCovMat4D L_pad a_oct (fun μ ↦ a_oct * (n μ : ℝ)) -
              cbpbContCurvCovMat (fun μ ↦ a_oct * (n μ : ℝ))) α γ| ≤
            (1 : ℝ) * (a_oct / euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 2 /
                (euclidNorm4 (fun μ ↦ a_oct * (n μ : ℝ))) ^ 4 +
              (1 : ℝ) / ((L_pad : ℝ) * a_oct) ^ 4)
    (hsaddle_sqrt : ∀ (q_uv : ℕ) {r : ℝ},
      0 < r → r ≤ movingOctaveRadiusCap 1 2 →
      1 ≤ faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
        (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r) →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 *
          (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
            (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r)) ^ 2 *
          |smallFieldCondSiteCorr (SUNGroup 2) su2F
              (1 / Real.sqrt
                (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                  (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r)))
              (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r))
              (paddedOctaveSide 2 q_uv)
              (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r))
              (faithfulRescaledCubeField su2F
                (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2)
                  (movingOctaveSel 1 2 q_uv r))
                (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                  (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r))
                (cube4 (paddedOctaveSide 2 q_uv)))
              2 x -
            gaussianCurvWickSiteCorr4D 2 su2F.c_R (simpleLieDim su2L)
              (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r))
              (latticeTransverseCurvCovMat4D (paddedOctaveSide 2 q_uv)
                (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r))
                (lcpqCellDisp4D
                  (twoLoopSpacing 1 2 (movingOctaveSel 1 2 q_uv r)) x))| ≤
          (1 : ℝ) / Real.sqrt
            (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
              (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r)) + (0 : ℝ))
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
                  |lcpqIrVolumeOctaveCorr su2F 1 2 (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r) q_uv (k + 1) x -
                    lcpqIrVolumeOctaveCorr su2F 1 2 (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r) q_uv k x| ≤
                  ε_step / γ_ir ^ k) ∧
              (∀ j : ℕ,
                r ^ 8 * (Real.log (1 / r)) ^ 2 *
                  |lcpqRgStepOctaveCorr su2F 1 2 id (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r) m (j + 1) x -
                    lcpqRgStepOctaveCorr su2F 1 2 id (2 * faithfulOneLoopSlope su2F)
                      (fun _ ↦ 0) (movingOctaveSel 1 2 q_uv r) m j x| ≤
                  ε_step / γ_ir ^ j)) :
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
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
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (deepUVReflPairTest4D 1 one_pos s₀).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2) m) ^ 2 *
          siteCorr su2F.wilsonPlaq
            (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
              (fun _ ↦ 0) m)
            (cube4 (twoLoopTorusSide 2 id m))
            (twoLoopSpacing 1 2 m)
            (centred su2F.wilsonPlaq
              (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
                (fun _ ↦ 0) m)
              (cube4 (twoLoopTorusSide 2 id m))
              (plaqCubeCellField su2F.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2) m) ^ 2 *
          deepUVBumpLatVar4D su2F
            (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F)
              (fun _ ↦ 0) m)
            (twoLoopTorusSide 2 id m)
            (twoLoopSpacing 1 2 m)
            1 one_pos s₀)) := by
  have hw := lcpq_paddedOctave_master_hLat_af_sc_and_hv_floor_weld
    su2L su2F su2L rfl (ℓ_conf := 1) one_pos (M₁ := 2) id hK_top
    (β_cross := 2 * faithfulOneLoopSlope su2F) le_rfl
    (δβ := fun _ ↦ 0) (B_δ := 0) le_rfl hlo habs
    (C_prop := 1) (C_wrap := 1) zero_le_one zero_le_one hprop_disc
    (C_sad := fun _ ↦ 1) (η_wrap_sad := fun _ ↦ 0)
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) tendsto_const_nhds hsaddle_sqrt
    (γ_ir := γ_ir) hγ hir_rg_step
  exact ⟨hw.2.2.1, hw.2.2.2.2⟩

end

end Aperanton.LatticeCurvaturePropagatorLimitAndQuarticSaddlePinch4DProbe
