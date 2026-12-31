/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedCollarAndLatticeAF4D

set_option autoImplicit false

namespace Aperanton.UVCurvedCollarAndLatticeAF4DForged2

open Filter Topology Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCurvedCollarAndLatticeAF4D

/-- Forged2 (lattice-measure control): weakens quadratic `C_sym * a_m ^ 2` to linear
    `C_sym * a_m` (`hmid_bad`) on `siteCorrSites` of `SU2Group` in
    `midpoint_siteCorrSites_symanzik_implies_hsym_and_hrot`. Must fail with `LEAN_RC=1` and
    `0` `?m`. -/
theorem forged_siteCorrSites_linear_symanzik_rate
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide 1 id m : ℝ) * twoLoopSpacing 1 1 m / 4) →
          |siteCorr F_sc.wilsonPlaq 1
            (cube4 (twoLoopTorusSide 1 id m)) (twoLoopSpacing 1 1 m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m) 1
              (cube4 (twoLoopTorusSide 1 id m))) k x| ≤ B_shell)
    (hmid_bad : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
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
              C_sym * a_m * (1 + |Real.log a_m|) ^ p_k))
    (F_s : OffDiagSchwartzSubmodule 2) :
    Tendsto (fun m : ℕ ↦
      latticeSchwinger F_sc.wilsonPlaq 1
          (cube4 (twoLoopTorusSide 1 id m)) (twoLoopSpacing 1 1 m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m) 1
            (cube4 (twoLoopTorusSide 1 id m))) 2
          (schwartzO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
        latticeSchwinger F_sc.wilsonPlaq 1
          (cube4 (twoLoopTorusSide 1 id m)) (twoLoopSpacing 1 1 m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m) 1
            (cube4 (twoLoopTorusSide 1 id m))) 2 F_s.1)
      atTop (𝓝 0) :=
  (midpoint_siteCorrSites_symanzik_implies_hsym_and_hrot F_sc (ℓ_conf := 1) one_pos (M₀ := 1)
    (fun _ ↦ 1) id tendsto_id hoff_shell hmid_bad).2 2 F_s

end Aperanton.UVCurvedCollarAndLatticeAF4DForged2
