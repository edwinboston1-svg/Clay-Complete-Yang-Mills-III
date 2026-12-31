/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPropagatorAndAnisotropySymanzik4D

/-!
# Forged Probe 3: Unrestricted Coincident-Diagonal Schwartz Support Refusal (`LEAN_RC=1`)
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D

-- Forged3: Drops `OffDiagSchwartzSubmodule` support condition in `rescaled_hrot_of_simplyConnected`
-- (must fail typecheck with `LEAN_RC=1`).
theorem forged3_unrestricted_schwartz_hrot
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let L := su2IsCompactConnectedSimpleLieGroup
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let β_m := twoLoopBetaSchedule SU2Group L β_cross δβ m
        let φ_m := rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
          β_m (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1 -
          o4HaarIsoSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k)
    (F : SchwartzMap (SpacetimeN 2) ℂ) :
    Tendsto (fun m : ℕ ↦
      let L := su2IsCompactConnectedSimpleLieGroup
      latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule SU2Group L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule SU2Group L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) 2
          (schwartzO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) -
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule SU2Group L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule SU2Group L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) 2 F)
      atTop (𝓝 0) :=
  (rescaled_hrot_of_simplyConnected su2IsCompactConnectedSimpleLieGroup rfl
    hℓ β_cross δβ K hsym_ge2).2 2 F
