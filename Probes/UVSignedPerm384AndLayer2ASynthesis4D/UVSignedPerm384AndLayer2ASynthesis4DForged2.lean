/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

set_option autoImplicit false

namespace Aperanton.UVSignedPerm384AndLayer2ASynthesis4DForged2

open Filter Set Topology Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecFieldChecks4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.AnisotropyDim6Suppression4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

/-- Forged2 (lattice-measure control): weakens good-event dipole covariance decay
    `(((R + j.1 : ℕ) : ℝ) + 2) ^ 7` to `(((R + j.1 : ℕ) : ℝ) + 2) ^ 6` (`hcov_bad`) on
    `duhamelSinglePlaqCollarCov SU2Group` in
    `faithful_layer2A_of_goodEvent_collarCov_midpointSymanzik_and_coarseAF`. Must fail with
    `LEAN_RC=1` and `0` `?m`. -/
theorem forged_layer2A_synthesis_sixth_power_collar_cov
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide 1 id m)) → SU2Group))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hcov_bad : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide 1 id m
      ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing 1 1 m ≤ (1 : ℝ) / 16 →
        ∀ (W₀ W₁ : Link4D (cube4 M_m) → SU2Group),
          W₀ ∈ G_good m R → W₁ ∈ G_good m R →
          ∀ (j : Fin R) (p : Plaquette4D (cube4 M_m)),
            p ∈ collarBoundaryPlaqs M_m (R + j.1) 0 →
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |duhamelSinglePlaqCollarCov SU2Group F_sc.wilsonPlaq 1 M_m (R + j.1) 0
                (plaqCubeCellField F_sc.wilsonPlaq 0) W₀ W₁ p t| ≤
                (1 : ℝ) * F_sc.c_R / (((R + j.1 : ℕ) : ℝ) + 2) ^ 6)
    (hlf_good : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing 1 1 m ≤ (1 : ℝ) / 16 →
      ymExpect4D SU2Group F_sc.wilsonPlaq 1 (cube4 (twoLoopTorusSide 1 id m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        (1 : ℝ) * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (hmid_sym : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (C_sym C_reg : ℝ) (p_k : ℕ),
        0 ≤ C_sym ∧ 0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing 1 1 m
          let N_m := twoLoopTorusSide 1 id m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m) 1 (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq 1 (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              C_sym * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k))
    (hcoarse_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : 0 ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide 1 id 0 m)
        let φ_coarse : Site4D (scaleBox4D (m - 0) Nc_m) →
            (Link4D (scaleBox4D (m - 0) Nc_m) → SU2Group) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m) 1
            (scaleBox4D (m - 0) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr SU2Group F_sc.wilsonPlaq (fun _ ↦ 1) 1 Nc_m (m - 0)
              (twoLoopSpacing 1 1 m) φ_coarse 2 x -
            twoPointRadialAF
              (cAFCube 2 F_sc.c_R (simpleLieDim su2IsCompactConnectedSimpleLieGroup))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    (0 : ℝ) < cAFCube 2 F_sc.c_R (simpleLieDim su2IsCompactConnectedSimpleLieGroup) := by
  have hf := faithful_layer2A_of_goodEvent_collarCov_midpointSymanzik_and_coarseAF
    su2IsCompactConnectedSimpleLieGroup F_sc (ℓ_conf := 1) (C_dip := 1) (C_lf := 1) (δ_uv := 1)
    one_pos zero_le_one zero_le_one one_pos le_rfl (M₁ := 1) (K := id) tendsto_id
    (fun _ ↦ 1) (fun _ _ ↦ 1) 0 G_good hG_meas
  have hf1 := fun h ↦ (hf h hlf_good hmid_sym hcoarse_af).2.2.1
  exact hf1 hcov_bad

end Aperanton.UVSignedPerm384AndLayer2ASynthesis4DForged2
