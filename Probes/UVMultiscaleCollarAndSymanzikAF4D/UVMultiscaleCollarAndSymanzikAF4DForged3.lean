/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D

set_option autoImplicit false

namespace Aperanton.UVMultiscaleCollarAndSymanzikAF4DForged3

open Filter Topology Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D

/-- Forged3 (lattice-measure control): weakens quadratic Symanzik `C_F * a_m ^ 2` to linear
    `C_F * a_m` (`hiso_bad`) on `latticeSchwinger` of `SU2Group` in
    `o4HaarIsoSchwinger_symanzik_of_midpoint_kernel`. Must fail with a single type mismatch at
    `hiso_bad` and `0` `?m`. -/
theorem forged_latticeSchwinger_linear_symanzik_rate
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hiso_bad : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (I_iso : ℕ → SchwartzMap (SpacetimeN k) ℂ → ℂ) (C_F : ℝ) (p_k : ℕ),
        0 ≤ C_F ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          I_iso m (schwartzO4N k Q⁻¹ F_s.1) = I_iso m F_s.1) ∧
        (∀ (m : ℕ), Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
          latticeSchwinger F_sc.wilsonPlaq 1
            (cube4 (twoLoopTorusSide 1 (fun j ↦ j) m)) (twoLoopSpacing 1 1 m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m) 1
              (cube4 (twoLoopTorusSide 1 (fun j ↦ j) m))) k (schwartzO4N k Q⁻¹ F_s.1))) ∧
        ∀ᶠ m : ℕ in atTop, ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
          let a_m := twoLoopSpacing 1 1 m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m) 1
            (cube4 (twoLoopTorusSide 1 (fun j ↦ j) m))
          ‖latticeSchwinger F_sc.wilsonPlaq 1
              (cube4 (twoLoopTorusSide 1 (fun j ↦ j) m)) a_m φ_m k (schwartzO4N k Q⁻¹ F_s.1) -
            I_iso m (schwartzO4N k Q⁻¹ F_s.1)‖ ≤
            C_F * a_m * (1 + |Real.log a_m|) ^ p_k)
    (F_s : OffDiagSchwartzSubmodule 2) :
    Tendsto (fun m : ℕ ↦
      latticeSchwinger F_sc.wilsonPlaq 1
          (cube4 (twoLoopTorusSide 1 (fun j ↦ j) m)) (twoLoopSpacing 1 1 m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m) 1
            (cube4 (twoLoopTorusSide 1 (fun j ↦ j) m))) 2
          (schwartzO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
        latticeSchwinger F_sc.wilsonPlaq 1
          (cube4 (twoLoopTorusSide 1 (fun j ↦ j) m)) (twoLoopSpacing 1 1 m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m) 1
            (cube4 (twoLoopTorusSide 1 (fun j ↦ j) m))) 2 F_s.1)
      atTop (𝓝 0) :=
  (o4HaarIsoSchwinger_symanzik_of_midpoint_kernel F_sc (ℓ_conf := 1) one_pos (M₀ := 1)
    (fun _ ↦ 1) (fun j ↦ j) hiso_bad).2 2 F_s

end Aperanton.UVMultiscaleCollarAndSymanzikAF4DForged3
