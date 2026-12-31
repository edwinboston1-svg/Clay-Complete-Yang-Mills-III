/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D

/-!
# Positive Probe, Unbent Control Copies, & Countermodel Suite for
# `Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D`

Exercises `LGAS1`–`LGAS4` across `SUNGroup 2` (`SU(2)`) and `SUNGroup 3` (`SU(3)`), including
exact unbent copies of all four `Forged1`–`Forged4` controls and the whole `SU(2)` master weld
(`§9BY.3`, `§9CA.4`, `§9CJ.1–9`), `0` `: True` theorems, and `0` `decide`.
-/

set_option autoImplicit false

namespace Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4DProbe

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
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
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

private def su3F : FaithfulGaugeCarrier (SUNGroup 3) 3 :=
  sunFaithfulGaugeCarrier 3 (by omega)

private def su3L : IsCompactConnectedSimpleLieGroup (SUNGroup 3) :=
  sunIsCompactConnectedSimpleLieGroup 3 (by omega)

/-- Positive Probe 1 (`LGAS1a` & `LGAS1b-0`):
    verifies 4D `ℓ^∞`-shell count, 4D inverse-square lattice bound, 4-torus IR-ball
    Riemann bound, annulus Lipschitz regularity, and `lgasCellDisp4D` lattice/error bounds. -/
theorem probe_lgas1_punctured_brillouin_and_cellDisp :
    (intCube4D 2 \ intCube4D 1).card = (2 * 1 + 3) ^ 4 - (2 * 1 + 1) ^ 4 ∧
    (∑ n ∈ intCube4D 2 \ {0}, (1 / ∑ τ : Fin 4, (n τ : ℝ) ^ 2)) ≤ 40 * 2 * (2 + 1) ∧
    ((1 / ((4 : ℝ) * 1)) ^ 4) *
        (∑ m : Site4D (cube4 4),
          if m ≠ 0 ∧ euclidNorm4 (lgasTorusWavevec4D 4 1 m) ≤ 1 then
            1 / cbpbLatMomSq4D 1 (lgasTorusWavevec4D 4 1 m)
          else 0) ≤
      (5 / (4 * Real.pi ^ 2)) * (1 + 2 * Real.pi / ((4 : ℝ) * 1)) ^ 2 ∧
    (∀ x : SpacetimeN 2,
      euclidNorm4 (lgasCellDisp4D 1 x - (x 0 - x 1)) ≤ 2 * 1) ∧
    (∀ {p q : Spacetime4},
      1 ≤ euclidNorm4 p → 1 ≤ euclidNorm4 q →
        |Real.cos (∑ μ : Fin 4, p μ * (0 : Spacetime4) μ) * lgasContCurvModeMat4D p 0 0 -
            Real.cos (∑ μ : Fin 4, q μ * (0 : Spacetime4) μ) * lgasContCurvModeMat4D q 0 0| ≤
          (4 * euclidNorm4 (0 : Spacetime4) + 16 / (1 : ℝ)) * euclidNorm4 (p - q)) := by
  have hb := punctured_brillouin_fourDim_ir_ball_and_lipschitz_bounds
  have hc := lgasCellDisp4D_lattice_halfPeriod_and_invEighth_diff
  exact ⟨hb.1.1 1, by simpa using hb.1.2 2,
    (hb.2.1 4 one_pos zero_le_one).1,
    fun x ↦ (hc.2.1 one_pos x).2,
    fun {p q} hp hq ↦ hb.2.2 one_pos 0 hp hq 0 0⟩

/-- Positive Probe 2 (`LGAS2a`–`LGAS2c` & `LGAS4a` on `SUNGroup 2` & `SUNGroup 3`,
    binding `ymExpect4D` and composed comb-tree enclosure + curl coercivity): -/
theorem probe_lgas2_su2_and_su3_ymExpect4D_axialGauge_and_hessian :
    ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (fun U ↦ su2F.wilsonPlaq
          (plaquetteHolonomy4D (boxAxialGauge4D U 0) (0, ⟨(0, 1), zero_lt_one⟩))) =
      ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (fun U ↦ su2F.wilsonPlaq (plaquetteHolonomy4D U (0, ⟨(0, 1), zero_lt_one⟩))) ∧
    ymExpect4D (SUNGroup 3) su3F.wilsonPlaq 2 (cube4 4)
        (fun U ↦ su3F.wilsonPlaq
          (plaquetteHolonomy4D (boxAxialGauge4D U 0) (0, ⟨(0, 1), zero_lt_one⟩))) =
      ymExpect4D (SUNGroup 3) su3F.wilsonPlaq 2 (cube4 4)
        (fun U ↦ su3F.wilsonPlaq (plaquetteHolonomy4D U (0, ⟨(0, 1), zero_lt_one⟩))) ∧
    (∀ U ∈ globalPlaqSmallFieldEvent su3F 1 4,
      (∑ x ∈ Finset.univ.filter (fun y : Site4D (cube4 4) ↦
            ∀ α : Fin 4, relBoxCoord4D 0 y α ≤ 1),
          ∑ μ : Fin 4,
            frobNorm (su3F.rep.ρ (boxAxialGauge4D U 0 (x, μ)) - 1) ^ 2) ≤
        12 * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ 4 *
          ∑ p ∈ boxPlaqs4D 4 1 0,
            frobNorm (linPlaqCurl (fun e ↦ su3F.rep.ρ (boxAxialGauge4D U 0 e) - 1) p) ^ 2) ∧
    0 < cAFCube 3 su3F.c_R (simpleLieDim su3L) ∧
    |(1 / 2 : ℝ) * (Real.exp (1 / 2) + Real.exp (-(1 / 2 : ℝ))) - 1| ≤
      |((1 / 2 : ℝ) + -(1 / 2 : ℝ)) / 2| + (1 / 2 : ℝ) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 := by
  have hc := lgas_su2_and_su3_axialGauge_hessian_checks
  have hcomp := fun U (hU : U ∈ globalPlaqSmallFieldEvent su3F 1 4) ↦
    (axialGauge_even_saddle_ratio_to_hquartic_pinch.{0, 0, 0, 0}.2.2.1
      su3F (M := 4) (R_B := 1) (by omega) 0 zero_le_one U hU).2.2
  have hcosh := axialGauge_even_saddle_ratio_to_hquartic_pinch.{0, 0, 0, 0}.1
    (u_pos := 1 / 2) (u_neg := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)
  dsimp only [su2F, su3F, su3L] at hcomp ⊢
  exact ⟨(hc.1 1 2).1, (hc.2.1 1 2).1, hcomp, hc.2.2.2.2, hcosh⟩

/-- Positive Probe 3 (`LGAS3a` on `SUNGroup 2`):
    verifies `scaleBox4D` factorization, concrete `lgasIrVolumeOctaveCorr` /
    `lgasRgStepOctaveCorr` / `iterCoarseSiteCorr` endpoint bridges, general even-side truncation
    at `M_even = 4`, and `γ_ir = 2 > 1` telescoping. -/
theorem probe_lgas3_paddedOctave_truncation_and_ir_telescoping :
    scaleBox4D (lgasPaddedIrSteps id 2 1 4) (cube4 (lgasPaddedOctaveSide 2 1)) =
      cube4 (uvCoarseSide 2 id 2 4) ∧
    (∀ x : SpacetimeN 2,
      lgasIrVolumeOctaveCorr su2F 1 2 (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) 2 1
          (lgasPaddedIrSteps id 2 1 4) x =
        lgasRgStepOctaveCorr su2F 1 2 id (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) 2 4 0 x ∧
      lgasRgStepOctaveCorr su2F 1 2 id (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) 2 4 2 x =
        iterCoarseSiteCorr (SUNGroup 2) su2F.wilsonPlaq (fun _ ↦ 0)
          (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) 4)
          (cube4 (uvCoarseSide 2 id 2 4)) 2
          (twoLoopSpacing 1 2 4)
          (faithfulRescaledCubeField su2F
            (canonicalCubeScale su2F.c_R (twoLoopSpacing 1 2) 4)
            (faithfulTwoLoopBetaSchedule su2F (2 * faithfulOneLoopSlope su2F) (fun _ ↦ 0) 4)
            (scaleBox4D 2 (cube4 (uvCoarseSide 2 id 2 4)))) 2 x) ∧
    (∃ r_trunc : ℝ, 0 < r_trunc ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_trunc → ∀ x : SpacetimeN 2,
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
  have hpad := lgasPaddedOctave_truncation_and_ir_telescoping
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

/-- Positive Probe 4 (`LGAS4b` — 2D IR Foil, `§9CJ.1` Torus Periodicity, and Countermodels): -/
theorem probe_lgas4_foils_periodicity_and_countermodels :
    Tendsto
        (fun q : ℕ ↦ ∑ n ∈ intCube2D (2 ^ q) \ {0}, (1 / ∑ τ : Fin 2, (n τ : ℝ) ^ 2))
        atTop atTop ∧
    lgasTransverseCurvCovMat4D 4 1 ![(4 : ℝ) * 1, 0, 0, 0] =
      lgasTransverseCurvCovMat4D 4 1 0 ∧
    (∀ (g₀ : SUNGroup 2) (U : Link4D (cube4 4) → SUNGroup 2),
      su2F.wilsonPlaq (gaugeTransform4D (fun _ ↦ g₀) U (0, 3)) =
        su2F.wilsonPlaq (U (0, 3))) ∧
    ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (fun U ↦ su2F.wilsonPlaq (U (0, 3))) = 0 ∧
    ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
        (fun U ↦ su2F.wilsonPlaq (boxAxialGauge4D U 0 (0, 3))) = 2 ∧
    (∑ p ∈ boxPlaqs4D 2 1 0, frobNorm (linPlaqCurl lgasToronZeroMode p) ^ 2 = 0) ∧
    frobNorm (lgasToronZeroMode (shiftSite4D 0 3, 3)) ^ 2 = 2 ∧
    (∀ B : ℝ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      B < r ^ 8 * (Real.log (1 / r)) ^ 2 * |1 / (r ^ 8 * Real.log (1 / r))|) ∧
    (∀ B : ℝ, ∃ T : ℕ, B < |(T : ℝ) - ((0 : ℕ) : ℝ)|) := by
  have hf := fourDim_vs_twoDim_ir_foil_and_forged_countermodels
  dsimp only [su2F]
  exact ⟨hf.1.2.2, hf.2.1 4 one_pos, hf.2.2.1.1, (hf.2.2.1.2 2).1, (hf.2.2.1.2 2).2,
    hf.2.2.2.1.2.2.1, hf.2.2.2.1.2.2.2.2, hf.2.2.2.2.1.2, hf.2.2.2.2.2.2⟩

/-- Positive Probe 5 (`§9BY.3` — Exact Unbent Copies of `Forged1` and `Forged2`): -/
theorem probe_lgas5_unbent_forged1_and_forged2_controls :
    ((∀ (g : Site4D (cube4 4) → SUNGroup 2) (U : Link4D (cube4 4) → SUNGroup 2),
        su2F.wilsonPlaq (gaugeTransform4D g U (0, 3)) = su2F.wilsonPlaq (U (0, 3))) →
      ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
          (fun U ↦ su2F.wilsonPlaq (boxAxialGauge4D U 0 (0, 3))) =
        ymExpect4D (SUNGroup 2) su2F.wilsonPlaq 2 (cube4 4)
          (fun U ↦ su2F.wilsonPlaq (U (0, 3)))) ∧
    (∀ (M R_B : ℕ) [NeZero M], R_B + 1 < M →
      ∀ (z₀ : Site4D (cube4 M)) (B : Link4D (cube4 M) → Matrix (Fin 2) (Fin 2) ℂ),
        IsBoxCombTreeZero z₀ R_B B →
        ∀ (x : Site4D (cube4 M)), (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R_B) →
          ∀ μ : Fin 4,
            frobNorm (B (x, μ)) ^ 2 ≤
              3 * (R_B : ℝ) * ∑ p ∈ boxPlaqs4D M R_B z₀, frobNorm (linPlaqCurl B p) ^ 2) :=
  ⟨fun hlocal ↦
      ((ymExpect4D_and_smallField_axialGauge_ball_enclosure su2F (M := 4) 0).1 1 2
        (Φ := fun U ↦ su2F.wilsonPlaq (U (0, 3))) hlocal).1,
    fun _M _R_B _ hRM z₀ B htree x hx μ ↦
      (treeFixed_linPlaqCurl_coercive_and_zero_kernel hRM z₀ B htree).1 x hx μ⟩

/-- Positive Probe 6 (`§9BY.3` & `§9CA.4` — Master Weld `LGAS3b` Kept Whole on `SUNGroup 2`,
    serving as the Exact Unbent Copy of both `Forged3` and `Forged4`): -/
theorem probe_lgas6_unbent_forged3_and_forged4_su2_master_weld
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
    (hsaddle_joint : ∀ (ε : ℝ), 0 < ε → ∃ q₀ : ℕ, ∀ {q_uv : ℕ}, q₀ ≤ q_uv →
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
  have hw := lgas_paddedOctave_master_hLat_af_sc_and_hv_floor_weld
    su2L su2F su2L rfl (ℓ_conf := 1) one_pos (M₁ := 2) id hK_top
    (β_cross := 2 * faithfulOneLoopSlope su2F) le_rfl
    (δβ := fun _ ↦ 0) (B_δ := 0) le_rfl hlo habs
    (C_ir := 1) (C_sym := 1) (C_cell := 1) (C_osc := 1)
    zero_le_one zero_le_one zero_le_one zero_le_one
    hosc_cutoff hsaddle_joint (γ_ir := γ_ir) hγ hir_rg_step
  exact ⟨hw.2.2.1, hw.2.2.2.2⟩

end

end Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4DProbe
