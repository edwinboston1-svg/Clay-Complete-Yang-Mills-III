/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Forged Control 2: Logarithmic Rate `0 < α` Bent to `0 ≤ α` in `faithful_rescaled_hrot_of_log_rate`
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

example
    (α : ℝ) (hα_bad : 0 ≤ α)
    (hiso_ev : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∀ᶠ m : ℕ in atTop,
        let F2 := sunFaithfulGaugeCarrier 2 (by norm_num)
        let a_m := twoLoopSpacing 1 4 m
        let φ_m := faithfulRescaledCubeField F2
          (canonicalCubeScale F2.c_R (twoLoopSpacing 1 4) m) 2
          (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))
        ‖latticeSchwinger F2.wilsonPlaq 2 (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))
            a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F2.wilsonPlaq 2 (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))
            a_m φ_m k F_s.1‖ ≤ (1 : ℝ) * (1 + |Real.log a_m|) ^ (-α)) :
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      let F2 := sunFaithfulGaugeCarrier 2 (by norm_num)
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F2.wilsonPlaq 2 (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))
            (twoLoopSpacing 1 4 m)
            (faithfulRescaledCubeField F2
              (canonicalCubeScale F2.c_R (twoLoopSpacing 1 4) m) 2
              (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F2.wilsonPlaq 2 (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))
            (twoLoopSpacing 1 4 m)
            (faithfulRescaledCubeField F2
              (canonicalCubeScale F2.c_R (twoLoopSpacing 1 4) m) 2
              (cube4 (twoLoopTorusSide 4 (fun j ↦ j + 1) m))) k F_s.1)
        atTop (𝓝 0) :=
  faithful_rescaled_hrot_of_log_rate (sunFaithfulGaugeCarrier 2 (by norm_num))
    one_pos (M₀ := 4) (fun _ ↦ 2) (fun j ↦ j + 1)
    (fun {_k} hk F_s ↦ ⟨1, α, hα_bad, hiso_ev hk F_s⟩)
